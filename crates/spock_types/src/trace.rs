//! Reading a trace of a system's run into a [`Trace`], which the engine checks against the
//! model (RFD0008). A trace says what the system saw of each state, and the action that
//! reached it if it knows; what it leaves out is unknown.
//!
//! A trace is in one of two formats, told apart by its first line that isn't blank or a
//! comment: one that starts with `{` makes JSON lines.
//!
//! - **As spock writes it.** A behavior `spock check` prints reads back as is. A line is `N`, an
//!   action, or both, which start a state, or changes of the state:
//!
//!   ```text
//!     1  State::init
//!          x = 0
//!          pc = {a -> Read, b -> Read}
//!     2  State::read(a)
//!          pc[a] = Write
//!   ```
//!
//!   An action is its name, `State::read`, or the name's last part if no other action has
//!   it, with its arguments after `self`. `_` is a value the trace doesn't know: an argument,
//!   a field of a struct literal, which may leave fields out, or a change's value. `//` starts
//!   a comment, and `(no change)` says nothing.
//! - **JSON lines.** One object per line, as `spock check --json` writes the steps of a trace:
//!   `{"action": "State::write", "args": ["a"], "state": {"x": 1}}`. Each key may be left out.
//!   A key of `state` is a field or a path, `"pc[a]"`. Values are as `--json` writes them, or
//!   as serde writes the Rust types that mirror them: a map is `[[k, v], ..]` or an object
//!   whose keys are written as spock writes them, an `Option` may be `null` or its payload,
//!   and a struct may leave fields out. `null` is a value the trace doesn't know, but in an
//!   `Option`.

use std::fmt::Write as _;

use spock_ir::{
    ActionId, Event, Program, Seen, Trace, Ty, Type, TypeDefKind, TypeId, Value, bitvec::BitVec,
};
use spock_syntax::{
    Diagnostic, Span,
    ast::{Expr, ExprKind, PathStep, UnaryOp},
    lexer::{Punct, Tok, lex},
    parse_changes, parse_expr, parse_path,
};

/// A parsed trace together with framing metadata (such as whether it ended with `{"end": true}`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedTrace {
    pub trace: Trace,
    /// `true` when the trace ended with an explicit `{"end": true}` marker line (issue #60).
    pub ended: bool,
}

/// The trace `text`, of the file at `path`, read against `program`'s model.
pub fn trace(program: &Program, path: &str, text: &str) -> Result<Trace, Vec<Diagnostic>> {
    trace_with_meta(program, path, text).map(|parsed| parsed.trace)
}

/// Like [`trace`], also reporting whether the trace ended with an explicit `{"end": true}` marker.
pub fn trace_with_meta(
    program: &Program,
    path: &str,
    text: &str,
) -> Result<ParsedTrace, Vec<Diagnostic>> {
    let reader = TraceReader::new(program);
    let lines = lines(text);
    let json = lines.iter().find(|l| !l.ignored()).is_some_and(|l| l.text.starts_with('{'));
    let read =
        if json { reader.json(&lines) } else { reader.spock(&lines).map(|events| (events, false)) };
    let errors = match read {
        Ok((events, _)) if events.is_empty() => {
            vec![Diagnostic::new(Span::new(0, text.len()), "the trace has no states")]
        }
        Ok((events, ended)) => return Ok(ParsedTrace { trace: Trace { events }, ended }),
        Err(errors) => errors,
    };
    Err(errors.into_iter().map(|d| d.in_file(path)).collect())
}

/// Reads a single JSON trace event line in explicit initial (`initial == true`) or step
/// (`initial == false`) context for live/streaming sessions (e.g. `spockd` `session.push`).
pub fn trace_json_event(
    program: &Program,
    path: &str,
    text: &str,
    line_number: u32,
    initial: bool,
) -> Result<Event, Diagnostic> {
    TraceReader::new(program).json_event(path, text, line_number, initial)
}

/// A line of a trace, trimmed, and where it is.
struct Line<'t> {
    text: &'t str,
    /// The byte offset of `text` in the trace.
    at: usize,
    /// 1-based.
    number: u32,
}

impl Line<'_> {
    fn ignored(&self) -> bool {
        self.text.is_empty() || self.text.starts_with("//")
    }

    fn span(&self) -> Span {
        Span::new(self.at, self.at + self.text.len())
    }
}

fn lines(text: &str) -> Vec<Line<'_>> {
    let mut at = 0;
    let mut out = Vec::new();
    for (i, raw) in text.split_inclusive('\n').enumerate() {
        let body = raw.trim_end_matches(['\n', '\r']);
        let trimmed = body.trim_start();
        out.push(Line {
            text: trimmed.trim_end(),
            at: at + (body.len() - trimmed.len()),
            number: i as u32 + 1,
        });
        at += raw.len();
    }
    out
}

/// Where a piece of a line was parsed from: its spans are `delta` bytes off the trace's.
#[derive(Clone, Copy)]
struct At {
    delta: i64,
}

impl At {
    fn span(self, s: Span) -> Span {
        let shift = |x: u32| (i64::from(x) + self.delta).max(0) as usize;
        Span::new(shift(s.lo), shift(s.hi))
    }

    fn error(self, s: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new(self.span(s), message)
    }

    /// A parse error of the piece, at its place in the trace.
    fn moved(self, d: Diagnostic) -> Diagnostic {
        let mut d2 = Diagnostic::new(self.span(d.span), d.message);
        d2.notes = d.notes.into_iter().map(|(s, n)| (self.span(s), n)).collect();
        d2
    }
}

type R<T> = Result<T, Diagnostic>;

/// Why a value can't leave a part unknown.
const WHOLE: &str =
    "this must be a whole value: only a struct's fields, a tuple's parts and arguments may be `_`";

/// Where a leaf of what a trace saw comes from: a spock expression or a JSON value.
enum Given<'g> {
    Expr(&'g Expr, At),
    Json(&'g RawJson, Span, String),
}

/// Reads successive trace events against one model, caching parsed field paths.
/// Use one reader per trace to release the cache at the end of the run.
pub struct TraceReader<'p> {
    program: &'p Program,
    /// Memoized parsed JSON state field paths (`"x"`, `"pc[a]"`) reused across every event in a trace.
    json_paths: std::cell::RefCell<std::collections::HashMap<String, std::rc::Rc<[PathStep]>>>,
}

impl<'p> TraceReader<'p> {
    /// Starts a reader with an empty field path cache.
    pub fn new(program: &'p Program) -> Self {
        Self { program, json_paths: std::cell::RefCell::new(std::collections::HashMap::new()) }
    }

    /// Like [`trace_json_event`], reusing parsed paths across events. The caller
    /// supplies the line number and initial/step context, even after a rewind.
    pub fn json_event(
        &self,
        path: &str,
        text: &str,
        line_number: u32,
        initial: bool,
    ) -> Result<Event, Diagnostic> {
        let line = Line { text: text.trim(), at: 0, number: line_number };
        self.json_line(&line, initial).map_err(|d| d.in_file(path))
    }

    /// A trace as spock writes it.
    fn spock(&self, lines: &[Line]) -> Result<Vec<Event>, Vec<Diagnostic>> {
        let mut events: Vec<Event> = Vec::new();
        let mut errors = Vec::new();
        for line in lines.iter().filter(|l| !l.ignored()) {
            if let Err(e) = self.spock_line(line, &mut events) {
                errors.push(e);
            }
        }
        if errors.is_empty() { Ok(events) } else { Err(errors) }
    }

    fn spock_line(&self, line: &Line, events: &mut Vec<Event>) -> R<()> {
        let mut rest = line.text;
        let mut at = line.at;
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        let numbered = digits > 0 && rest[digits..].chars().next().is_none_or(char::is_whitespace);
        if numbered {
            let after = rest[digits..].trim_start();
            at += rest.len() - after.len();
            rest = after;
            events.push(self.event(None, line.number));
        }
        if rest.is_empty() || rest == "(no change)" {
            return Ok(());
        }
        if rest.starts_with("back to ") {
            let span = Span::new(at, at + rest.len());
            let message = "a trace is a finite run: `back to` ends a behavior that loops forever";
            return Err(Diagnostic::new(span, message));
        }
        let tokens = lex(rest).map_err(|d| At { delta: at as i64 }.moved(d))?;
        if tokens.iter().any(|t| t.tok == Tok::Punct(Punct::Eq)) {
            if events.is_empty() {
                events.push(self.event(None, line.number));
            }
            return self.changes(rest, at, events);
        }
        // An action starts a state, unless the line's number did.
        if !numbered {
            events.push(self.event(None, line.number));
        }
        let piece = At { delta: at as i64 };
        let expr = parse_expr(rest).map_err(|d| piece.moved(d))?;
        let first = events.len() == 1;
        let event = events.last_mut().expect("a state was started");
        event.action = self.action(&expr, piece, first)?;
        Ok(())
    }

    /// An event that saw nothing yet.
    fn event(&self, action: Option<(ActionId, Vec<Seen>)>, line: u32) -> Event {
        Event { action, state: self.nothing_of_state(), line }
    }

    fn nothing_of_state(&self) -> Seen {
        Seen::Fields(vec![Seen::Unknown; self.program.state_fields().len()])
    }

    /// The changes of the line `rest`, at `at` in the trace, into the last event.
    fn changes(&self, rest: &str, at: usize, events: &mut [Event]) -> R<()> {
        let piece = At { delta: at as i64 };
        let changes = parse_changes(rest).map_err(|d| piece.moved(d))?;
        let event = events.last_mut().expect("a state was started");
        for change in &changes {
            let state = self.state_ty();
            let given = Given::Expr(&change.value, piece);
            self.put(&mut event.state, state, &change.path, &given, piece, change.span)?;
        }
        Ok(())
    }

    /// The state struct's type.
    fn state_ty(&self) -> Ty {
        let state = Type::Def(self.program.state);
        let found = self.program.tys.iter().position(|t| *t == state);
        Ty(found.expect("the program has its state's type") as u32)
    }

    /// The action an action line names, and what it saw of the arguments; None for `_`.
    fn action(&self, e: &Expr, at: At, first: bool) -> R<Option<(ActionId, Vec<Seen>)>> {
        let (path, args) = match &e.kind {
            ExprKind::Hole => return Ok(None),
            ExprKind::Path(p) => (p, &[][..]),
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Path(p) => (p, args.as_slice()),
                _ => return Err(at.error(callee.span, "expected an action's name")),
            },
            _ => {
                return Err(at.error(
                    e.span,
                    "expected an action, as `State::read(a)`, or changes, as `x = 1`",
                ));
            }
        };
        let name = path.segments.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join("::");
        let id = self.find_action(&name).map_err(|m| at.error(path.span, m))?;
        self.check_place(id, first).map_err(|m| at.error(path.span, m))?;
        let params = self.params(id);
        if args.len() != params.len() {
            let action = &self.program.actions[id.index()].name;
            let message = format!(
                "{action} takes {} after `self`, but the trace gives {}",
                count(params.len(), "argument"),
                args.len()
            );
            return Err(at.error(e.span, message));
        }
        let mut seen = Vec::new();
        for (arg, ty) in args.iter().zip(params) {
            if let Some(name) = &arg.name {
                return Err(at.error(name.span, "an action's arguments have no names"));
            }
            seen.push(self.seen_expr(&arg.value, ty, at)?);
        }
        Ok(Some((id, seen)))
    }

    /// The action called `name`, or whose name's last part is `name`, if only one is.
    fn find_action(&self, name: &str) -> Result<ActionId, String> {
        let actions = &self.program.actions;
        if let Some(i) = actions.iter().position(|a| a.name == name && self.of_state(a)) {
            return Ok(ActionId(i as u32));
        }
        let ends = |a: &&spock_ir::Action| a.name.rsplit("::").next() == Some(name);
        let found: Vec<usize> = (0..actions.len())
            .filter(|i| ends(&&actions[*i]) && self.of_state(&actions[*i]))
            .collect();
        match found.as_slice() {
            [i] => Ok(ActionId(*i as u32)),
            [] => {
                let names: Vec<&str> =
                    actions.iter().filter(|a| self.of_state(a)).map(|a| a.name.as_str()).collect();
                Err(format!("the model has no action {name}; its actions are {}", list(&names)))
            }
            several => {
                let names: Vec<&str> = several.iter().map(|i| actions[*i].name.as_str()).collect();
                Err(format!("{name} could be {}; write the whole name", list_or(&names)))
            }
        }
    }

    /// Whether `a` is the model's init, or an action of the state.
    fn of_state(&self, a: &spock_ir::Action) -> bool {
        let init = &self.program.actions[self.program.model.init.index()];
        std::ptr::eq(a, init)
            || a.locals.first().is_some_and(|l| {
                l.name == "self" && *self.program.ty(l.ty) == Type::Def(self.program.state)
            })
    }

    /// That the init names only the first state, and the first state names only the init.
    fn check_place(&self, id: ActionId, first: bool) -> Result<(), String> {
        let init = self.program.model.init;
        let name = |id: ActionId| self.program.actions[id.index()].name.clone();
        match (first, id == init) {
            (true, false) => Err(format!(
                "the first state is an initial state, which {} makes, not a step of {}",
                name(init),
                name(id)
            )),
            (false, true) => {
                Err(format!("{} makes initial states, so it names only the first one", name(id)))
            }
            _ => Ok(()),
        }
    }

    /// The types of an action's parameters after `self`.
    fn params(&self, id: ActionId) -> Vec<Ty> {
        let action = &self.program.actions[id.index()];
        let skip = usize::from(action.locals.first().is_some_and(|l| l.name == "self"));
        action.locals[skip..action.params as usize].iter().map(|l| l.ty).collect()
    }

    /// Records what `given` says of the part of `node`, of type `ty`, at `steps`.
    fn put(
        &self,
        node: &mut Seen,
        ty: Ty,
        steps: &[PathStep],
        given: &Given,
        at: At,
        span: Span,
    ) -> R<()> {
        let Some((step, rest)) = steps.split_first() else {
            let seen = self.seen(given, ty)?;
            return match node {
                Seen::Unknown => {
                    *node = seen;
                    Ok(())
                }
                _ if *node == seen => Ok(()),
                _ => Err(at.error(span, "the trace says this twice in one state, differently")),
            };
        };
        let program = self.program;
        if let Seen::Is(_) = node {
            let message = "the trace gives this whole in the same state, so it can't give a part";
            return Err(at.error(span, message));
        }
        match (step, program.ty(ty)) {
            (PathStep::Field(name), Type::Def(id)) => {
                let TypeDefKind::Struct(fields) = &program.def(*id).kind else {
                    return Err(at.error(name.span, format!("{} has no fields", program.show(ty))));
                };
                let Some(i) = fields.iter().position(|f| f.name == name.text) else {
                    let names: Vec<&str> = fields.iter().map(|f| f.name.as_str()).collect();
                    let message = format!(
                        "{} has no field `{}`; its fields are {}",
                        program.def(*id).name,
                        name.text,
                        list(&names)
                    );
                    return Err(at.error(name.span, message));
                };
                let parts = fields_of(node, fields.len());
                self.put(&mut parts[i], fields[i].ty, rest, given, at, span)
            }
            (PathStep::Component(i, s), Type::Tuple(tys)) => {
                let Some(&part) = tys.get(*i as usize) else {
                    let message = format!("{} has no component {i}", program.show(ty));
                    return Err(at.error(*s, message));
                };
                let parts = fields_of(node, tys.len());
                self.put(&mut parts[*i as usize], part, rest, given, at, span)
            }
            (PathStep::Index(key), Type::Map(k, v)) => {
                let key = self.value(&Given::Expr(key, at), *k)?;
                if let Seen::Unknown = node {
                    *node = Seen::Keys(Vec::new());
                }
                let Seen::Keys(keys) = node else { unreachable!("a map's node is its keys") };
                let i = match keys.iter().position(|(k, _)| *k == key) {
                    Some(i) => i,
                    None => {
                        keys.push((key, Seen::Unknown));
                        keys.len() - 1
                    }
                };
                self.put(&mut keys[i].1, *v, rest, given, at, span)
            }
            (PathStep::Index(index), Type::Seq(item)) => {
                let i = match &index.kind {
                    ExprKind::Int(i) if (0..=i64::from(u32::MAX)).contains(i) => *i as u32,
                    _ => return Err(at.error(index.span, "a sequence's position is a number")),
                };
                if let Seen::Unknown = node {
                    *node = Seen::Items(Vec::new());
                }
                let Seen::Items(items) = node else {
                    unreachable!("a sequence's node is its items")
                };
                let at_i = match items.iter().position(|(j, _)| *j == i) {
                    Some(at_i) => at_i,
                    None => {
                        items.push((i, Seen::Unknown));
                        items.len() - 1
                    }
                };
                self.put(&mut items[at_i].1, *item, rest, given, at, span)
            }
            (PathStep::Field(name), _) => {
                let message = format!("{} has no fields, so no `{}`", program.show(ty), name.text);
                Err(at.error(name.span, message))
            }
            (PathStep::Component(_, s), _) => {
                Err(at.error(*s, format!("{} isn't a tuple", program.show(ty))))
            }
            (PathStep::Index(index), _) => {
                let message = format!("{} isn't a map or a sequence", program.show(ty));
                Err(at.error(index.span, message))
            }
        }
    }

    fn seen(&self, given: &Given, ty: Ty) -> R<Seen> {
        match given {
            Given::Expr(e, at) => self.seen_expr(e, ty, *at),
            Given::Json(j, span, path) => {
                self.seen_json(j, ty, path, false).map_err(|m| Diagnostic::new(*span, m))
            }
        }
    }

    /// A whole value: what the trace says must leave nothing unknown.
    fn value(&self, given: &Given, ty: Ty) -> R<Value> {
        match self.seen(given, ty)? {
            Seen::Is(v) => Ok(v),
            _ => {
                let span = match given {
                    Given::Expr(e, at) => at.span(e.span),
                    Given::Json(_, span, _) => *span,
                };
                Err(Diagnostic::new(span, WHOLE))
            }
        }
    }

    /// What the spock expression `e` says of a value of type `ty`.
    fn seen_expr(&self, e: &Expr, ty: Ty, at: At) -> R<Seen> {
        let program = self.program;
        let expected =
            |what: &str| at.error(e.span, format!("expected {}, found {what}", self.describe(ty)));
        let whole = |v: Value| Ok(Seen::Is(v));
        match (&e.kind, program.ty(ty)) {
            (ExprKind::Hole, _) => Ok(Seen::Unknown),
            (ExprKind::Bool(b), Type::Bool) => whole(Value::Bool(*b)),
            (ExprKind::Int(n), Type::Int | Type::Range { .. }) => whole(Value::Int(*n)),
            (ExprKind::Int(n), Type::Nat) if *n >= 0 => whole(Value::Int(*n)),
            (ExprKind::Unary { op: UnaryOp::Neg, operand }, Type::Nat) => {
                if matches!(operand.kind, ExprKind::Int(0)) {
                    whole(Value::Int(0))
                } else {
                    Err(expected("a negative number, and a Nat is never negative"))
                }
            }
            (ExprKind::BitVec(raw), Type::BitVec(width)) => {
                let bits =
                    raw.parse::<BitVec>().map_err(|err| at.error(e.span, err.to_string()))?;
                if bits.ty() != *width {
                    return Err(expected(&format!("`{raw}` of type {}", bits.ty())));
                }
                whole(Value::BitVec(bits))
            }
            (ExprKind::Char(c), Type::Char) => whole(Value::Char(*c)),
            (ExprKind::Str(s), Type::String) => whole(Value::String(s.clone())),
            (_, Type::Rational) => {
                let r = parse_text_rational(e).ok_or_else(|| expected("a Rational"))?;
                whole(Value::Rational(r))
            }
            (ExprKind::Float(raw), Type::Float(ft)) => {
                let v = spock_ir::float::parse_literal(raw, *ft)
                    .map_err(|err| at.error(e.span, err))?;
                if v.ty != *ft {
                    return Err(expected(&format!("`{raw}` of type {}", v.ty)));
                }
                whole(Value::Float(v))
            }
            (ExprKind::Path(p), Type::Float(ft)) if p.segments.len() == 1 => {
                let name = &p.last().text;
                match parse_text_special_float(name, *ft, false) {
                    Some(v) => whole(Value::Float(v)),
                    None => Err(expected(&format!("`{name}`"))),
                }
            }
            (ExprKind::Unary { op: UnaryOp::Neg, operand }, Type::Float(ft)) => {
                match &operand.kind {
                    ExprKind::Float(raw) => {
                        let v = spock_ir::float::parse_literal(raw, *ft)
                            .map_err(|err| at.error(operand.span, err))?;
                        if v.ty != *ft {
                            return Err(expected(&format!("`{raw}` of type {}", v.ty)));
                        }
                        whole(Value::Float(v.negate()))
                    }
                    ExprKind::Path(p) if p.segments.len() == 1 => {
                        let name = &p.last().text;
                        match parse_text_special_float(name, *ft, true) {
                            Some(v) => whole(Value::Float(v)),
                            None => Err(expected(&format!("`-{name}`"))),
                        }
                    }
                    _ => Err(expected("an expression")),
                }
            }
            (ExprKind::Unary { op: UnaryOp::Neg, operand }, Type::Int | Type::Range { .. }) => {
                match operand.kind {
                    ExprKind::Int(n) => whole(Value::Int(-n)),
                    _ => Err(expected("an expression")),
                }
            }
            (ExprKind::Path(p), Type::Def(id)) if p.segments.len() <= 2 => {
                let name = &p.last().text;
                match &program.def(*id).kind {
                    TypeDefKind::Atoms(atoms) => match atoms.iter().position(|a| a == name) {
                        Some(i) => whole(Value::Atom(*id, i as u32)),
                        None => Err(expected(&format!("`{name}`"))),
                    },
                    TypeDefKind::Variant(_) => {
                        let ctor =
                            self.ctor(*id, name).ok_or_else(|| expected(&format!("`{name}`")))?;
                        self.payload(*id, ctor, &[], e, at)
                    }
                    TypeDefKind::Struct(_) | TypeDefKind::Abstract => {
                        Err(expected(&format!("`{name}`")))
                    }
                }
            }
            (ExprKind::Call { callee, args }, Type::Def(id)) => {
                let ExprKind::Path(p) = &callee.kind else { return Err(expected("a call")) };
                let name = &p.last().text;
                let ctor =
                    self.ctor(*id, name).ok_or_else(|| expected(&format!("`{name}(..)`")))?;
                let values: Vec<&Expr> = args.iter().map(|a| &a.value).collect();
                self.payload(*id, ctor, &values, e, at)
            }
            (ExprKind::Struct { path, fields, base, .. }, Type::Def(id)) => {
                if let Some(base) = base {
                    return Err(at.error(base.span, "a trace's struct has no `..base`"));
                }
                let name = &path.last().text;
                let def = program.def(*id);
                let decl = match &def.kind {
                    TypeDefKind::Struct(decl) if *name == def.name => decl,
                    TypeDefKind::Variant(ctors) => match self.ctor(*id, name) {
                        Some(c) if !spock_ir::positional(&ctors[c as usize].fields) => {
                            &ctors[c as usize].fields
                        }
                        _ => return Err(expected(&format!("`{name} {{ .. }}`"))),
                    },
                    _ => return Err(expected(&format!("`{name} {{ .. }}`"))),
                };
                let mut parts = vec![Seen::Unknown; decl.len()];
                for (field, value) in fields {
                    let Some(i) = decl.iter().position(|f| f.name == field.text) else {
                        let message = format!("{name} has no field `{}`", field.text);
                        return Err(at.error(field.span, message));
                    };
                    let Some(value) = value else {
                        let message = format!("`{}` needs a value, or `_`", field.text);
                        return Err(at.error(field.span, message));
                    };
                    parts[i] = self.seen_expr(value, decl[i].ty, at)?;
                }
                match &def.kind {
                    TypeDefKind::Struct(_) => Ok(settle_struct(*id, parts)),
                    _ => {
                        let ctor = self.ctor(*id, name).expect("found above");
                        let values = whole_values(parts).ok_or_else(|| {
                            at.error(e.span, "a constructor's fields can't be unknown")
                        })?;
                        whole(Value::Ctor(*id, ctor, values))
                    }
                }
            }
            (ExprKind::Tuple(items), Type::Tuple(tys)) if items.len() == tys.len() => {
                let mut parts = Vec::new();
                for (item, t) in items.iter().zip(tys) {
                    parts.push(self.seen_expr(item, *t, at)?);
                }
                Ok(match whole_values(parts.clone()) {
                    Some(values) => Seen::Is(Value::Tuple(values)),
                    None => Seen::Fields(parts),
                })
            }
            (ExprKind::Set(items), Type::Set(t)) => {
                let mut values = Vec::new();
                for item in items {
                    let v = self.value(&Given::Expr(item, at), *t)?;
                    if !values.contains(&v) {
                        values.push(v);
                    }
                }
                whole(Value::Set(values))
            }
            (ExprKind::Seq(items), Type::Seq(t)) => {
                let mut values = Vec::new();
                for item in items {
                    values.push(self.value(&Given::Expr(item, at), *t)?);
                }
                whole(Value::Seq(values))
            }
            (ExprKind::Set(items), Type::Map(..)) if items.is_empty() => {
                whole(Value::Map(Vec::new()))
            }
            (ExprKind::Map(pairs), Type::Map(k, v)) => {
                let mut values: Vec<(Value, Value)> = Vec::new();
                for (key, value) in pairs {
                    let key_value = self.value(&Given::Expr(key, at), *k)?;
                    if values.iter().any(|(k2, _)| *k2 == key_value) {
                        let message =
                            format!("the key {} is in the map twice", key_value.show(program));
                        return Err(at.error(key.span, message));
                    }
                    let value = self.value(&Given::Expr(value, at), *v)?;
                    values.push((key_value, value));
                }
                whole(Value::Map(values))
            }
            _ => Err(expected(&format!("`{}`", self.text_of(e)))),
        }
    }

    /// The constructor of the variant `id` called `name`.
    fn ctor(&self, id: TypeId, name: &str) -> Option<u32> {
        let TypeDefKind::Variant(ctors) = &self.program.def(id).kind else { return None };
        ctors.iter().position(|c| c.name == name).map(|i| i as u32)
    }

    /// A constructor with its positional payload.
    fn payload(&self, id: TypeId, ctor: u32, args: &[&Expr], e: &Expr, at: At) -> R<Seen> {
        let TypeDefKind::Variant(ctors) = &self.program.def(id).kind else {
            unreachable!("a constructor is of a variant")
        };
        let decl = &ctors[ctor as usize];
        if !decl.fields.is_empty() && !spock_ir::positional(&decl.fields) {
            let message = format!("{} has named fields: `{} {{ .. }}`", decl.name, decl.name);
            return Err(at.error(e.span, message));
        }
        if args.len() != decl.fields.len() {
            let message = format!(
                "{} takes {}, but the trace gives {}",
                decl.name,
                count(decl.fields.len(), "value"),
                args.len()
            );
            return Err(at.error(e.span, message));
        }
        let mut values = Vec::new();
        for (arg, field) in args.iter().zip(&decl.fields) {
            values.push(self.value(&Given::Expr(arg, at), field.ty)?);
        }
        Ok(Seen::Is(Value::Ctor(id, ctor, values)))
    }

    /// A short description of the values of `ty`, for errors: `a Pc (Read, Write or Done)`.
    fn describe(&self, ty: Ty) -> String {
        let program = self.program;
        let name = program.show(ty);
        match program.ty(ty) {
            Type::Def(id) => match &program.def(*id).kind {
                TypeDefKind::Atoms(atoms) => {
                    let atoms: Vec<&str> = atoms.iter().map(String::as_str).collect();
                    format!("a {name} ({})", list_or(&atoms))
                }
                TypeDefKind::Variant(ctors) if ctors.len() <= 6 => {
                    let ctors: Vec<&str> = ctors.iter().map(|c| c.name.as_str()).collect();
                    format!("a {name} ({})", list_or(&ctors))
                }
                _ => format!("a {name}"),
            },
            _ => format!("a value of {name}"),
        }
    }

    fn text_of(&self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(n) => n.to_string(),
            ExprKind::BitVec(raw) | ExprKind::Float(raw) => raw.clone(),
            ExprKind::Char(c) => format!("{c:?}"),
            ExprKind::Str(s) => format!("{s:?}"),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Path(p) => p.last().text.clone(),
            ExprKind::Set(_) | ExprKind::Map(_) => "a set or a map".to_owned(),
            ExprKind::Seq(_) => "a sequence".to_owned(),
            ExprKind::Tuple(_) => "a tuple".to_owned(),
            ExprKind::Struct { path, .. } => format!("{} {{ .. }}", path.last().text),
            _ => "an expression".to_owned(),
        }
    }

    /// A trace of JSON lines.
    fn json(&self, lines: &[Line]) -> Result<(Vec<Event>, bool), Vec<Diagnostic>> {
        let mut events = Vec::new();
        let mut errors = Vec::new();
        let mut ended = false;
        for line in lines.iter().filter(|l| !l.ignored()) {
            if ended {
                errors.push(Diagnostic::new(
                    line.span(),
                    "trace event after end marker (`{\"end\": true}`)",
                ));
                continue;
            }
            let first = events.is_empty();
            match self.json_line_or_end(line, first) {
                Ok(Some(event)) => events.push(event),
                Ok(None) => ended = true,
                Err(e) => errors.push(e),
            }
        }
        if errors.is_empty() { Ok((events, ended)) } else { Err(errors) }
    }

    fn json_line(&self, line: &Line, first: bool) -> R<Event> {
        match self.json_line_or_end(line, first)? {
            Some(event) => Ok(event),
            None => Err(Diagnostic::new(
                line.span(),
                "end marker (`{\"end\": true}`) is not a trace event",
            )),
        }
    }

    /// Parses one JSON trace line, returning `Ok(None)` for the explicit end marker
    /// `{"end": true}` (issue #60).
    fn json_line_or_end(&self, line: &Line, first: bool) -> R<Option<Event>> {
        let span = line.span();
        let fail = |m: String| Diagnostic::new(span, m);
        let object =
            parse_raw_json_object(line.text).map_err(|e| match e {
                RawJsonError::DuplicateKey(k) => fail(format!("duplicate JSON key `{k}`")),
                RawJsonError::Syntax(msg) => {
                    // Delegate invalid-JSON diagnostics to `serde_json` so column/token messages
                    // stay identical to existing callers.
                    let detail = match serde_json::from_str::<
                        serde_json::Map<String, serde_json::Value>,
                    >(line.text)
                    {
                        Err(err) => err.to_string(),
                        Ok(_) => msg,
                    };
                    fail(format!("expected a JSON object on each line: {detail}"))
                }
            })?;
        if let Some((_, end_val)) = object.iter().find(|(key, _)| key == "end") {
            if object.len() > 1 {
                return Err(fail(
                    "`end` cannot be combined with `action`, `args`, or `state`".to_owned(),
                ));
            }
            return match end_val {
                RawJson::Bool(true) => Ok(None),
                _ => Err(fail("`end` must be `true`".to_owned())),
            };
        }
        for (key, _) in &object {
            if !["action", "args", "state"].contains(&key.as_str()) {
                let message = format!("a line has `action`, `args` and `state`, not `{key}`");
                return Err(fail(message));
            }
        }
        let get = |k: &str| object.iter().find(|(key, _)| key == k).map(|(_, v)| v);
        let mut event = self.event(None, line.number);
        let args = match get("args") {
            None | Some(RawJson::Null) => None,
            Some(RawJson::Array(args)) => Some(args),
            Some(_) => return Err(fail("`args` is an array".to_owned())),
        };
        match get("action") {
            None | Some(RawJson::Null) => {
                if args.is_some_and(|a| !a.is_empty()) {
                    return Err(fail("`args` needs an `action`".to_owned()));
                }
            }
            Some(RawJson::String(name)) => {
                let id = self.find_action(name).map_err(fail)?;
                self.check_place(id, first).map_err(fail)?;
                let params = self.params(id);
                let seen = match args {
                    None => vec![Seen::Unknown; params.len()],
                    Some(args) if args.len() == params.len() => {
                        let mut seen = Vec::new();
                        for (i, (arg, ty)) in args.iter().zip(&params).enumerate() {
                            seen.push(
                                self.seen_json(arg, *ty, &format!("args[{i}]"), true)
                                    .map_err(fail)?,
                            );
                        }
                        seen
                    }
                    Some(args) => {
                        let action = &self.program.actions[id.index()].name;
                        return Err(fail(format!(
                            "{action} takes {} after `self`, but the line gives {}",
                            count(params.len(), "argument"),
                            args.len()
                        )));
                    }
                };
                event.action = Some((id, seen));
            }
            Some(_) => return Err(fail("`action` is an action's name".to_owned())),
        }
        match get("state") {
            None | Some(RawJson::Null) => {}
            Some(RawJson::Object(fields)) => {
                for (key, value) in fields {
                    let steps = self.json_path(key, span)?;
                    let given = Given::Json(value, span, format!("state.{key}"));
                    let at = At { delta: 0 };
                    let state = self.state_ty();
                    // A JSON key's spans aren't the line's, so its errors point at the line.
                    self.put(&mut event.state, state, &steps, &given, at, span)
                        .map_err(|d| Diagnostic::new(span, d.message))?;
                }
            }
            Some(_) => return Err(fail("`state` is an object of fields".to_owned())),
        }
        Ok(Some(event))
    }

    /// The path a key of a JSON state names: a field, `x`, or a path, `pc[a]`.
    fn json_path(&self, key: &str, span: Span) -> R<std::rc::Rc<[PathStep]>> {
        if let Some(cached) = self.json_paths.borrow().get(key) {
            return Ok(cached.clone());
        }
        let parsed: std::rc::Rc<[PathStep]> = parse_path(key)
            .map_err(|_| Diagnostic::new(span, format!("`{key}` isn't a field or a path")))?
            .into();
        self.json_paths.borrow_mut().insert(key.to_owned(), parsed.clone());
        Ok(parsed)
    }

    /// What the JSON value `j`, at `path` of its line, says of a value of type `ty`.
    /// `null` is `Option::None` for `Option<T>`, `Seen::Unknown` only when `allow_null_unknown`
    /// is true (positional action arguments), and an error for non-`Option` state fields so
    /// upstream `NaN`/`Infinity` -> `null` serialization can never silently pass as a wildcard.
    fn seen_json(
        &self,
        j: &RawJson,
        ty: Ty,
        path: &str,
        allow_null_unknown: bool,
    ) -> Result<Seen, String> {
        crate::grow_stack(|| self.seen_json_inner(j, ty, path, allow_null_unknown))
    }

    fn seen_json_inner(
        &self,
        j: &RawJson,
        ty: Ty,
        path: &str,
        allow_null_unknown: bool,
    ) -> Result<Seen, String> {
        use RawJson as J;
        let program = self.program;
        let expected = || format!("{path}: expected {}, found {j}", self.describe(ty));
        let whole = |v: Value| Ok(Seen::Is(v));
        if let Some(seen) = self.json_option(j, ty, path)? {
            return Ok(seen);
        }
        match (j, program.ty(ty)) {
            (J::Null, _) if allow_null_unknown => Ok(Seen::Unknown),
            (J::Null, _) => Err(format!(
                "{path}: expected {}, found null (leave the field out to say it wasn't seen)",
                self.describe(ty)
            )),
            (_, Type::BitVec(width)) => {
                let raw = j.to_string();
                let bits = serde_json::from_str::<BitVec>(&raw)
                    .map_err(|err| format!("{path}: expected a tagged {width} value: {err}"))?;
                if bits.ty() != *width {
                    return Err(format!("{path}: expected {width}, found {}", bits.ty()));
                }
                whole(Value::BitVec(bits))
            }
            (J::Bool(b), Type::Bool) => whole(Value::Bool(*b)),
            (J::Number(raw), Type::Float(ft)) => match spock_ir::float::parse_literal(raw, *ft) {
                Ok(v) => whole(Value::Float(v)),
                Err(_) => Err(format!("{path}: expected {ft}, found {raw}")),
            },
            (J::String(s), Type::Float(ft)) => match s.as_str() {
                "NaN" => whole(Value::Float(spock_ir::float::FloatVal::nan(*ft))),
                "Infinity" | "Inf" => {
                    if *ft == spock_ir::float::FloatType::F8 {
                        return Err(format!(
                            "{path}: f8 (OCP E4M3FN) has no infinity representation"
                        ));
                    }
                    whole(Value::Float(spock_ir::float::FloatVal::inf(*ft)))
                }
                "-Infinity" | "-Inf" => {
                    if *ft == spock_ir::float::FloatType::F8 {
                        return Err(format!(
                            "{path}: f8 (OCP E4M3FN) has no infinity representation"
                        ));
                    }
                    whole(Value::Float(spock_ir::float::FloatVal::neg_inf(*ft)))
                }
                _ => Err(format!("{path}: expected {ft}, found {s:?}")),
            },
            (J::String(s), Type::String) => whole(Value::String(s.clone())),
            (J::String(s), Type::Rational) => {
                let r = spock_ir::Rational::parse_decimal(s).ok_or_else(|| {
                    format!("{path}: expected Rational (e.g. \"1/3\" or \"0.25\"), found {s:?}")
                })?;
                whole(Value::Rational(r))
            }
            (J::Number(raw), Type::Rational) => {
                let r = if let Ok(i) = raw.parse::<i64>() {
                    spock_ir::Rational::from_i64(i)
                } else {
                    spock_ir::Rational::parse_decimal(raw)
                        .ok_or_else(|| format!("{path}: expected Rational, found {raw}"))?
                };
                whole(Value::Rational(r))
            }
            (J::String(s), Type::Char) => {
                let mut chars = s.chars();
                match (chars.next(), chars.next()) {
                    (Some(c), None) => whole(Value::Char(c)),
                    _ => Err(format!("{path}: expected a single Unicode scalar Char, found {s:?}")),
                }
            }
            (J::Number(raw), Type::Int | Type::Range { .. }) => match raw.parse::<i64>() {
                Ok(n) => whole(Value::Int(n)),
                Err(_) => Err(expected()),
            },
            (J::Number(raw), Type::Nat) => match raw.parse::<i64>() {
                Ok(n) if n >= 0 => whole(Value::Int(n)),
                Ok(n) => Err(format!("{path}: expected Nat, found {n}: a Nat is never negative")),
                Err(_) => Err(expected()),
            },
            (J::String(name), Type::Def(id)) => match &program.def(*id).kind {
                TypeDefKind::Atoms(atoms) => match atoms.iter().position(|a| a == name) {
                    Some(i) => whole(Value::Atom(*id, i as u32)),
                    None => Err(expected()),
                },
                TypeDefKind::Variant(ctors) => match self.ctor(*id, name) {
                    Some(c) if ctors[c as usize].fields.is_empty() => {
                        whole(Value::Ctor(*id, c, Vec::new()))
                    }
                    _ => Err(expected()),
                },
                TypeDefKind::Struct(_) | TypeDefKind::Abstract => Err(expected()),
            },
            (J::Object(object), Type::Def(id)) => match &program.def(*id).kind {
                TypeDefKind::Struct(decl) => {
                    if object.is_empty() && !decl.is_empty() {
                        let def = &program.def(*id).name;
                        return Err(format!(
                            "{path}: empty object `{{}}` gives no fields of {def}; \
                             leave the field out to say it wasn't seen"
                        ));
                    }
                    let mut parts = vec![Seen::Unknown; decl.len()];
                    for (name, value) in object {
                        let Some(i) = decl.iter().position(|f| f.name == *name) else {
                            let def = &program.def(*id).name;
                            return Err(format!("{path}: {def} has no field `{name}`"));
                        };
                        parts[i] =
                            self.seen_json(value, decl[i].ty, &format!("{path}.{name}"), false)?;
                    }
                    Ok(settle_struct(*id, parts))
                }
                TypeDefKind::Variant(ctors) if object.len() == 1 => {
                    let (name, payload) = &object[0];
                    let Some(c) = self.ctor(*id, name) else { return Err(expected()) };
                    let decl = &ctors[c as usize].fields;
                    let inner = format!("{path}.{name}");
                    let values: Vec<Value> = match payload {
                        J::Object(fields) if !spock_ir::positional(decl) => {
                            let mut values = Vec::new();
                            for f in decl {
                                let Some((_, v)) = fields.iter().find(|(k, _)| k == &f.name) else {
                                    return Err(format!("{inner}: `{}` is missing", f.name));
                                };
                                values.push(self.json_value(
                                    v,
                                    f.ty,
                                    &format!("{inner}.{}", f.name),
                                )?);
                            }
                            values
                        }
                        J::Array(items) if decl.len() != 1 && items.len() == decl.len() => {
                            let mut values = Vec::new();
                            for (i, (item, f)) in items.iter().zip(decl).enumerate() {
                                values.push(self.json_value(
                                    item,
                                    f.ty,
                                    &format!("{inner}[{i}]"),
                                )?);
                            }
                            values
                        }
                        _ if decl.len() == 1 => vec![self.json_value(payload, decl[0].ty, &inner)?],
                        _ => return Err(expected()),
                    };
                    whole(Value::Ctor(*id, c, values))
                }
                _ => Err(expected()),
            },
            (J::Array(items), Type::Tuple(tys)) if items.len() == tys.len() => {
                let mut parts = Vec::new();
                for (i, (item, t)) in items.iter().zip(tys).enumerate() {
                    parts.push(self.seen_json(item, *t, &format!("{path}[{i}]"), false)?);
                }
                Ok(match whole_values(parts.clone()) {
                    Some(values) => Seen::Is(Value::Tuple(values)),
                    None => Seen::Fields(parts),
                })
            }
            (J::Array(items), Type::Set(t)) => {
                let mut values = Vec::new();
                for (i, item) in items.iter().enumerate() {
                    let v = self.json_value(item, *t, &format!("{path}[{i}]"))?;
                    if !values.contains(&v) {
                        values.push(v);
                    }
                }
                whole(Value::Set(values))
            }
            (J::Array(items), Type::Seq(t)) => {
                let mut values = Vec::new();
                for (i, item) in items.iter().enumerate() {
                    values.push(self.json_value(item, *t, &format!("{path}[{i}]"))?);
                }
                whole(Value::Seq(values))
            }
            (J::Array(pairs), Type::Map(k, v)) => {
                let mut values: Vec<(Value, Value)> = Vec::new();
                for (i, pair) in pairs.iter().enumerate() {
                    let J::Array(kv) = pair else {
                        return Err(format!("{path}[{i}]: a map's entry is `[key, value]`"));
                    };
                    let [key, value] = kv.as_slice() else {
                        return Err(format!("{path}[{i}]: a map's entry is `[key, value]`"));
                    };
                    let key = self.json_value(key, *k, &format!("{path}[{i}][0]"))?;
                    let value = self.json_value(value, *v, &format!("{path}[{i}][1]"))?;
                    self.add_entry(&mut values, key, value, path)?;
                }
                whole(Value::Map(values))
            }
            (J::Object(entries), Type::Map(k, v)) => {
                let mut values: Vec<(Value, Value)> = Vec::new();
                for (key, value) in entries {
                    let key = self.key_literal(key, *k, path)?;
                    let value =
                        self.json_value(value, *v, &format!("{path}[{}]", key.show(program)))?;
                    self.add_entry(&mut values, key, value, path)?;
                }
                whole(Value::Map(values))
            }
            _ => Err(expected()),
        }
    }

    /// For an `Option`: `null` is None, and a value that isn't `"None"` or `{"Some": v}` is
    /// the payload of a Some, as serde writes a Rust `Option`.
    fn json_option(&self, j: &RawJson, ty: Ty, path: &str) -> Result<Option<Seen>, String> {
        let Type::Def(id) = self.program.ty(ty) else { return Ok(None) };
        let def = self.program.def(*id);
        let TypeDefKind::Variant(ctors) = &def.kind else { return Ok(None) };
        let (Some(none), Some(some)) = (self.ctor(*id, "None"), self.ctor(*id, "Some")) else {
            return Ok(None);
        };
        if !def.name.starts_with("Option<") || ctors.len() != 2 {
            return Ok(None);
        }
        match j {
            RawJson::Null => Ok(Some(Seen::Is(Value::Ctor(*id, none, Vec::new())))),
            RawJson::String(s) if s == "None" => Ok(None),
            RawJson::Object(o) if o.len() == 1 && o[0].0 == "Some" => Ok(None),
            _ => {
                let payload = ctors[some as usize].fields[0].ty;
                let v = self.json_value(j, payload, path)?;
                Ok(Some(Seen::Is(Value::Ctor(*id, some, vec![v]))))
            }
        }
    }

    fn json_value(&self, j: &RawJson, ty: Ty, path: &str) -> Result<Value, String> {
        match self.seen_json(j, ty, path, false)? {
            Seen::Is(v) => Ok(v),
            _ => Err(format!("{path}: {WHOLE}")),
        }
    }

    /// A map key written as spock writes it, for a JSON object's key: `"a"`, `"1"`.
    fn key_literal(&self, key: &str, ty: Ty, path: &str) -> Result<Value, String> {
        let expr = parse_expr(key).map_err(|_| format!("{path}: `{key}` isn't a key"))?;
        match self.seen_expr(&expr, ty, At { delta: 0 }) {
            Ok(Seen::Is(v)) => Ok(v),
            Ok(_) => Err(format!("{path}: a key must be a whole value")),
            Err(d) => Err(format!("{path}: {}", d.message)),
        }
    }

    fn add_entry(
        &self,
        entries: &mut Vec<(Value, Value)>,
        key: Value,
        value: Value,
        path: &str,
    ) -> Result<(), String> {
        if entries.iter().any(|(k, _)| *k == key) {
            return Err(format!("{path}: the key {} is in the map twice", key.show(self.program)));
        }
        entries.push((key, value));
        Ok(())
    }
}

/// The parts of a struct's or a tuple's node, which is made of parts if it was unknown.
fn fields_of(node: &mut Seen, len: usize) -> &mut Vec<Seen> {
    if let Seen::Unknown = node {
        *node = Seen::Fields(vec![Seen::Unknown; len]);
    }
    match node {
        Seen::Fields(parts) => parts,
        _ => unreachable!("a struct's or a tuple's node is its parts"),
    }
}

/// The values, if each part is whole.
fn whole_values(parts: Vec<Seen>) -> Option<Vec<Value>> {
    parts.into_iter().map(|p| if let Seen::Is(v) = p { Some(v) } else { None }).collect()
}

/// A struct's parts: the whole struct if they're all whole.
fn settle_struct(id: TypeId, parts: Vec<Seen>) -> Seen {
    match whole_values(parts.clone()) {
        Some(values) => Seen::Is(Value::Struct(id, values)),
        None => Seen::Fields(parts),
    }
}

/// `1 argument`, `2 arguments`.
fn count(n: usize, what: &str) -> String {
    if n == 1 { format!("1 {what}") } else { format!("{n} {what}s") }
}

/// `a, b and c`.
fn list(items: &[&str]) -> String {
    joined(items, "and")
}

/// `a, b or c`.
fn list_or(items: &[&str]) -> String {
    joined(items, "or")
}

fn parse_text_special_float(
    name: &str,
    ft: spock_ir::float::FloatType,
    neg: bool,
) -> Option<spock_ir::float::FloatVal> {
    use spock_ir::float::{FloatType as FT, FloatVal};
    let (kind, suffix) = if let Some(rest) = name.strip_prefix("NaN") {
        ("NaN", rest)
    } else if let Some(rest) = name.strip_prefix("Inf") {
        ("Inf", rest)
    } else {
        ("Inf", name.strip_prefix("Infinity")?)
    };
    let parsed_ty = match suffix {
        "" => ft,
        "f8" => FT::F8,
        "f16" => FT::F16,
        "f32" => FT::F32,
        "f64" => FT::F64,
        _ => return None,
    };
    if parsed_ty != ft {
        return None;
    }
    match kind {
        "NaN" if !neg => Some(FloatVal::nan(ft)),
        "Inf" if ft != FT::F8 => Some(if neg { FloatVal::neg_inf(ft) } else { FloatVal::inf(ft) }),
        _ => None,
    }
}

fn joined(items: &[&str], last: &str) -> String {
    let mut out = String::new();
    for (i, item) in items.iter().enumerate() {
        if i + 1 == items.len() && i > 0 {
            let _ = write!(out, " {last} ");
        } else if i > 0 {
            out.push_str(", ");
        }
        out.push_str(item);
    }
    out
}

/// Strict RFC 8259 JSON value preserving exact decimal number tokens (so `f16`/`f8`/`f32`
/// and `Rational` literals never double-round through `f64`) and parsed iteratively without
/// a fixed recursion limit (so values nested 127+ deep round-trip from `spock check --json`).
enum RawJson {
    Null,
    Bool(bool),
    Number(String),
    String(String),
    Array(Vec<RawJson>),
    Object(Vec<(String, RawJson)>),
}

impl Drop for RawJson {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        match self {
            RawJson::Array(xs) => stack.append(xs),
            RawJson::Object(xs) => stack.extend(xs.drain(..).map(|(_, v)| v)),
            _ => return,
        }
        while let Some(mut v) = stack.pop() {
            match &mut v {
                RawJson::Array(xs) => stack.append(xs),
                RawJson::Object(xs) => stack.extend(xs.drain(..).map(|(_, val)| val)),
                _ => {}
            }
        }
    }
}

impl std::fmt::Display for RawJson {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        enum Item<'a> {
            Val(&'a RawJson),
            Str(&'static str),
            Key(&'a str),
        }
        let mut stack = vec![Item::Val(self)];
        while let Some(item) = stack.pop() {
            match item {
                Item::Str(s) => f.write_str(s)?,
                Item::Key(k) => {
                    let encoded = serde_json::to_string(k).unwrap_or_else(|_| format!("{k:?}"));
                    f.write_str(&encoded)?;
                    f.write_str(":")?;
                }
                Item::Val(RawJson::Null) => f.write_str("null")?,
                Item::Val(RawJson::Bool(b)) => f.write_str(if *b { "true" } else { "false" })?,
                Item::Val(RawJson::Number(raw)) => f.write_str(raw)?,
                Item::Val(RawJson::String(s)) => {
                    let encoded = serde_json::to_string(s).unwrap_or_else(|_| format!("{s:?}"));
                    f.write_str(&encoded)?;
                }
                Item::Val(RawJson::Array(xs)) => {
                    f.write_str("[")?;
                    stack.push(Item::Str("]"));
                    for (i, x) in xs.iter().enumerate().rev() {
                        stack.push(Item::Val(x));
                        if i > 0 {
                            stack.push(Item::Str(","));
                        }
                    }
                }
                Item::Val(RawJson::Object(entries)) => {
                    f.write_str("{")?;
                    stack.push(Item::Str("}"));
                    for (i, (k, v)) in entries.iter().enumerate().rev() {
                        stack.push(Item::Val(v));
                        stack.push(Item::Key(k));
                        if i > 0 {
                            stack.push(Item::Str(","));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

enum RawJsonError {
    DuplicateKey(String),
    Syntax(String),
}

/// Parses a single JSON object line iteratively (no recursion limit), rejecting duplicate
/// keys at every nesting level and preserving raw decimal number tokens verbatim.
fn parse_raw_json_object(text: &str) -> Result<Vec<(String, RawJson)>, RawJsonError> {
    use std::collections::HashSet;

    enum Container {
        Object {
            entries: Vec<(String, RawJson)>,
            keys: HashSet<String>,
            pending_key: Option<String>,
        },
        Array(Vec<RawJson>),
    }

    let bytes = text.as_bytes();
    let skip_ws = |mut i: usize| -> usize {
        while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n') {
            i += 1;
        }
        i
    };

    let parse_string = |start: usize| -> Result<(String, usize), RawJsonError> {
        let mut i = start + 1;
        let mut has_escape = false;
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'\\' {
                has_escape = true;
                i += 2;
            } else if b == b'"' {
                let end = i + 1;
                if !has_escape {
                    return Ok((text[start + 1..i].to_owned(), end));
                }
                let decoded: String = serde_json::from_str(&text[start..end])
                    .map_err(|e| RawJsonError::Syntax(e.to_string()))?;
                return Ok((decoded, end));
            } else if b < 0x20 {
                return Err(RawJsonError::Syntax("control character in string".to_owned()));
            } else {
                i += 1;
            }
        }
        Err(RawJsonError::Syntax("unterminated string".to_owned()))
    };

    let parse_number = |start: usize| -> Result<(String, usize), RawJsonError> {
        let mut i = start;
        if i < bytes.len() && bytes[i] == b'-' {
            i += 1;
        }
        if i >= bytes.len() {
            return Err(RawJsonError::Syntax("invalid number".to_owned()));
        }
        if bytes[i] == b'0' {
            i += 1;
        } else if bytes[i].is_ascii_digit() {
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
        } else {
            return Err(RawJsonError::Syntax("invalid number".to_owned()));
        }
        if i < bytes.len() && bytes[i] == b'.' {
            i += 1;
            let frac_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i == frac_start {
                return Err(RawJsonError::Syntax("invalid number fraction".to_owned()));
            }
        }
        if i < bytes.len() && matches!(bytes[i], b'e' | b'E') {
            i += 1;
            if i < bytes.len() && matches!(bytes[i], b'+' | b'-') {
                i += 1;
            }
            let exp_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i == exp_start {
                return Err(RawJsonError::Syntax("invalid number exponent".to_owned()));
            }
        }
        Ok((text[start..i].to_owned(), i))
    };

    let mut i = skip_ws(0);
    if i >= bytes.len() || bytes[i] != b'{' {
        return Err(RawJsonError::Syntax("expected `{`".to_owned()));
    }

    let mut stack: Vec<Container> = Vec::new();
    let mut expect_value = true;
    let mut root: Option<RawJson> = None;

    loop {
        i = skip_ws(i);
        if expect_value {
            if i >= bytes.len() {
                return Err(RawJsonError::Syntax("unexpected EOF".to_owned()));
            }
            let val = match bytes[i] {
                b'{' => {
                    i = skip_ws(i + 1);
                    if i < bytes.len() && bytes[i] == b'}' {
                        i += 1;
                        RawJson::Object(Vec::new())
                    } else {
                        if i >= bytes.len() || bytes[i] != b'"' {
                            return Err(RawJsonError::Syntax("expected object key".to_owned()));
                        }
                        let (key, next_i) = parse_string(i)?;
                        i = skip_ws(next_i);
                        if i >= bytes.len() || bytes[i] != b':' {
                            return Err(RawJsonError::Syntax("expected `:`".to_owned()));
                        }
                        i += 1;
                        let mut keys = HashSet::new();
                        keys.insert(key.clone());
                        stack.push(Container::Object {
                            entries: Vec::new(),
                            keys,
                            pending_key: Some(key),
                        });
                        continue;
                    }
                }
                b'[' => {
                    i = skip_ws(i + 1);
                    if i < bytes.len() && bytes[i] == b']' {
                        i += 1;
                        RawJson::Array(Vec::new())
                    } else {
                        stack.push(Container::Array(Vec::new()));
                        continue;
                    }
                }
                b'"' => {
                    let (s, next_i) = parse_string(i)?;
                    i = next_i;
                    RawJson::String(s)
                }
                b'-' | b'0'..=b'9' => {
                    let (raw, next_i) = parse_number(i)?;
                    i = next_i;
                    RawJson::Number(raw)
                }
                b't' if text[i..].starts_with("true") => {
                    i += 4;
                    RawJson::Bool(true)
                }
                b'f' if text[i..].starts_with("false") => {
                    i += 5;
                    RawJson::Bool(false)
                }
                b'n' if text[i..].starts_with("null") => {
                    i += 4;
                    RawJson::Null
                }
                _ => return Err(RawJsonError::Syntax("expected value".to_owned())),
            };
            if let Some(top) = stack.last_mut() {
                match top {
                    Container::Object { entries, pending_key, .. } => {
                        let key = pending_key.take().expect("pending key");
                        entries.push((key, val));
                    }
                    Container::Array(items) => items.push(val),
                }
                expect_value = false;
            } else {
                root = Some(val);
                break;
            }
        } else {
            // After a completed value inside a container: expect `,` or closing delimiter.
            if i >= bytes.len() {
                return Err(RawJsonError::Syntax("unexpected EOF".to_owned()));
            }
            match stack.last_mut() {
                Some(Container::Object { keys, pending_key, .. }) => match bytes[i] {
                    b',' => {
                        i = skip_ws(i + 1);
                        if i >= bytes.len() || bytes[i] != b'"' {
                            return Err(RawJsonError::Syntax("expected object key".to_owned()));
                        }
                        let (key, next_i) = parse_string(i)?;
                        if !keys.insert(key.clone()) {
                            return Err(RawJsonError::DuplicateKey(key));
                        }
                        i = skip_ws(next_i);
                        if i >= bytes.len() || bytes[i] != b':' {
                            return Err(RawJsonError::Syntax("expected `:`".to_owned()));
                        }
                        i += 1;
                        *pending_key = Some(key);
                        expect_value = true;
                    }
                    b'}' => {
                        i += 1;
                        let Some(Container::Object { entries, .. }) = stack.pop() else {
                            unreachable!();
                        };
                        let finished = RawJson::Object(entries);
                        if let Some(parent) = stack.last_mut() {
                            match parent {
                                Container::Object { entries, pending_key, .. } => {
                                    let key = pending_key.take().expect("pending key");
                                    entries.push((key, finished));
                                }
                                Container::Array(items) => items.push(finished),
                            }
                        } else {
                            root = Some(finished);
                            break;
                        }
                    }
                    _ => return Err(RawJsonError::Syntax("expected `,` or `}`".to_owned())),
                },
                Some(Container::Array(_)) => match bytes[i] {
                    b',' => {
                        i += 1;
                        expect_value = true;
                    }
                    b']' => {
                        i += 1;
                        let Some(Container::Array(items)) = stack.pop() else {
                            unreachable!();
                        };
                        let finished = RawJson::Array(items);
                        if let Some(parent) = stack.last_mut() {
                            match parent {
                                Container::Object { entries, pending_key, .. } => {
                                    let key = pending_key.take().expect("pending key");
                                    entries.push((key, finished));
                                }
                                Container::Array(items) => items.push(finished),
                            }
                        } else {
                            root = Some(finished);
                            break;
                        }
                    }
                    _ => return Err(RawJsonError::Syntax("expected `,` or `]`".to_owned())),
                },
                None => break,
            }
        }
    }

    i = skip_ws(i);
    if i != bytes.len() {
        return Err(RawJsonError::Syntax("trailing characters".to_owned()));
    }
    match root {
        Some(RawJson::Object(ref mut entries)) => Ok(std::mem::take(entries)),
        _ => Err(RawJsonError::Syntax("expected JSON object".to_owned())),
    }
}

/// Parses a Spock text-trace expression as a `Rational` (`1/3`, `-1/3`, `-0.5`, `-2`, `0.25`, `42`).
fn parse_text_rational(e: &Expr) -> Option<spock_ir::Rational> {
    use spock_syntax::ast::BinaryOp;
    fn parse_signed_int(e: &Expr) -> Option<i128> {
        match &e.kind {
            ExprKind::Int(n) => Some(*n as i128),
            ExprKind::Unary { op: UnaryOp::Neg, operand } => {
                parse_signed_int(operand)?.checked_neg()
            }
            _ => None,
        }
    }
    match &e.kind {
        ExprKind::Int(n) => Some(spock_ir::Rational::from_i64(*n)),
        ExprKind::Float(raw) => spock_ir::Rational::parse_decimal(raw),
        ExprKind::Unary { op: UnaryOp::Neg, operand } => {
            parse_text_rational(operand)?.checked_neg()
        }
        ExprKind::Binary { op: BinaryOp::Div, lhs, rhs } => {
            let num = parse_signed_int(lhs)?;
            let den = parse_signed_int(rhs)?;
            spock_ir::Rational::new(num, den)
        }
        _ => None,
    }
}
