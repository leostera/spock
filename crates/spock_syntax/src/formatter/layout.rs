use crate::{
    Diagnostic, Span,
    ast::{
        AnyBody, Arm, Binder, Block, ClosureStyle, Domain, Expr, ExprKind, File, FnItem, Given,
        Item, ModelEntry, Pattern, PatternKind, Payload, Stmt, TypeDef, TypeExpr, TypeExprKind,
        UnaryOp,
    },
    lexer::{Keyword, Punct, Tok, Token},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Group {
    Block,
    Rows,
    Spaced,
    Tight,
    /// An `if` arm: soft braces, broken only with the enclosing `if`.
    Clause,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Break {
    #[default]
    None,
    /// A space when the enclosing group fits, a newline when it breaks.
    Soft,
    /// Consecutive constants have exactly one newline between them.
    Adjacent,
    Line,
    Blank,
}

#[derive(Clone, Copy)]
pub(super) struct Container {
    pub close: usize,
    pub style: Group,
    /// The AST permits an optional comma after a nonempty collection's last element.
    pub trailing_comma: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ClosurePipe {
    Open,
    Close,
}

#[derive(Clone, Copy, Default)]
pub(super) struct TokenLayout {
    pub container: Option<Container>,
    pub unary: bool,
    pub closure: Option<ClosurePipe>,
    pub glue_left: bool,
    pub before: Break,
    /// Inclusive token index. The printer wraps this token through that one in one group.
    pub group_end: Option<usize>,
    /// The group starts on the next line, indented, as a variant list does.
    pub group_break: bool,
    /// A struct field value: indent it when the field does not fit after the colon.
    pub nest_after: bool,
}

pub(super) struct Layout {
    pub tokens: Vec<TokenLayout>,
    /// Parentheses around a literal record receiver, where `S { ... }.method()` is equivalent.
    pub record_parens: Vec<[usize; 2]>,
    /// Choices that only wrap the arms of a bound `any`, as `any x: X { any { a, b } }`.
    pub redundant_choices: Vec<RedundantChoice>,
    /// Legacy `|...| body` / `|| body` closures rewritten to `fn(...) { body }` by `spock fmt`.
    pub pipe_closures: Vec<PipeClosure>,
}

/// Token locations for a legacy `|params| body` or `|| body` closure to migrate to `fn(...) { ... }`.
#[derive(Clone, Copy, Debug)]
pub(super) struct PipeClosure {
    pub open: usize,
    pub close: Option<usize>,
    pub body_is_block: bool,
    pub body_end: u32,
}

/// The tokens of an inner `any { .. }` that is the whole body of a bound `any`, with two arms
/// or more: removing them gives `any x: X { a, b }`, the same step tree (RFD0019).
#[derive(Clone, Copy, Debug)]
pub(super) struct RedundantChoice {
    pub any: usize,
    pub open: usize,
    pub close: usize,
}

struct Open {
    punct: Punct,
    index: usize,
    style: Group,
}

struct IndexedToken<'a> {
    index: usize,
    token: &'a Token,
}

enum Visit<'a> {
    Item(&'a Item),
    Function(&'a FnItem),
    Expr(&'a Expr),
    Type(&'a TypeExpr),
    Pattern(&'a Pattern),
    Block(&'a Block),
}

struct Annotator<'a> {
    tokens: &'a [Token],
    layout: Layout,
    work: Vec<Visit<'a>>,
    /// `else if` stays in the outer `if` group, so the chain breaks together.
    inner_if: Vec<u32>,
    /// Single-expression arms that may stay on the `if` line.
    soft_blocks: Vec<u32>,
}

impl Layout {
    pub fn new(file: &File, tokens: &[Token]) -> Result<Self, Diagnostic> {
        let n = tokens.len();
        let mut a = Annotator {
            tokens,
            layout: Self {
                tokens: vec![TokenLayout::default(); n],
                redundant_choices: Vec::new(),
                record_parens: Vec::new(),
                pipe_closures: Vec::new(),
            },
            work: file.items.iter().map(Visit::Item).collect(),
            inner_if: Vec::new(),
            soft_blocks: Vec::new(),
        };
        a.delimiters()?;
        let mut items = file.items.iter();
        let mut previous = items.next();
        for item in items {
            let gap = if matches!(previous, Some(Item::Const(_))) && matches!(item, Item::Const(_))
            {
                Break::Adjacent
            } else {
                Break::Blank
            };
            a.boundary(item.span().lo, gap);
            previous = Some(item);
        }
        while let Some(node) = a.work.pop() {
            a.visit(node)?;
        }
        Ok(a.layout)
    }
}

impl<'a> Annotator<'a> {
    fn index(&self, byte: u32) -> Option<usize> {
        self.tokens.binary_search_by_key(&byte, |t| t.span.lo).ok()
    }

    fn boundary(&mut self, byte: u32, gap: Break) {
        if let Some(i) = self.index(byte) {
            self.layout.tokens[i].before = self.layout.tokens[i].before.max(gap);
        }
    }

    fn in_span(&self, span: Span) -> impl DoubleEndedIterator<Item = IndexedToken<'_>> {
        let first = self.tokens.partition_point(|t| t.span.lo < span.lo);
        let end = self.tokens.partition_point(|t| t.span.lo < span.hi);
        self.tokens[first..end]
            .iter()
            .enumerate()
            .map(move |(offset, token)| IndexedToken { index: first + offset, token })
    }

    fn find_punct(&self, span: Span, punct: Punct) -> Option<usize> {
        self.in_span(span).find_map(|t| (t.token.tok == Tok::Punct(punct)).then_some(t.index))
    }

    fn punct(&self, span: Span, punct: Punct) -> Result<usize, Diagnostic> {
        self.find_punct(span, punct)
            .ok_or_else(|| Diagnostic::new(span, "formatter could not locate a parsed delimiter"))
    }

    fn brace(&mut self, span: Span, group: Group) -> Result<(), Diagnostic> {
        let i = self.punct(span, Punct::LBrace)?;
        let Some(container) = self.layout.tokens[i].container.as_mut() else {
            return Err(Diagnostic::new(span, "formatter found an unpaired brace"));
        };
        container.style = group;
        Ok(())
    }

    fn collection(&mut self, span: Span, punct: Punct, nonempty: bool) -> Result<(), Diagnostic> {
        let open = self.punct(span, punct)?;
        if let Some(container) = self.layout.tokens[open].container.as_mut() {
            container.trailing_comma = nonempty;
        }
        Ok(())
    }

    fn delimiters(&mut self) -> Result<(), Diagnostic> {
        let mut opens: Vec<Open> = Vec::new();
        for (i, token) in self.tokens.iter().enumerate() {
            if let Tok::Punct(p) = token.tok {
                let kind = match p {
                    Punct::LBrace => Some(Group::Spaced),
                    Punct::LBracket | Punct::LParen => Some(Group::Tight),
                    Punct::RBrace | Punct::RBracket | Punct::RParen => {
                        let Some(open) = opens.pop() else {
                            return Err(Diagnostic::new(
                                token.span,
                                "formatter found an unmatched delimiter",
                            ));
                        };
                        if !matches!(
                            (open.punct, p),
                            (Punct::LBrace, Punct::RBrace)
                                | (Punct::LBracket, Punct::RBracket)
                                | (Punct::LParen, Punct::RParen)
                        ) {
                            return Err(Diagnostic::new(
                                token.span,
                                "formatter found mismatched delimiters",
                            ));
                        }
                        self.layout.tokens[open.index].container =
                            Some(Container { close: i, style: open.style, trailing_comma: false });
                        None
                    }
                    Punct::Lt
                    | Punct::Gt
                    | Punct::Comma
                    | Punct::Semi
                    | Punct::Colon
                    | Punct::ColonColon
                    | Punct::Dot
                    | Punct::DotDot
                    | Punct::DotDotEq
                    | Punct::Arrow
                    | Punct::FatArrow
                    | Punct::Implies
                    | Punct::EqEq
                    | Punct::Ne
                    | Punct::Le
                    | Punct::Ge
                    | Punct::Eq
                    | Punct::Bang
                    | Punct::AndAnd
                    | Punct::OrOr
                    | Punct::Pipe
                    | Punct::Amp
                    | Punct::Caret
                    | Punct::Plus
                    | Punct::PlusPlus
                    | Punct::Minus
                    | Punct::Star
                    | Punct::Slash
                    | Punct::Percent
                    | Punct::Question
                    | Punct::Hash
                    | Punct::Underscore => None,
                };
                if let Some(group) = kind {
                    opens.push(Open { punct: p, index: i, style: group });
                }
            }
        }
        Ok(())
    }

    fn block(&mut self, block: &'a Block) -> Result<(), Diagnostic> {
        let style = if block.stmts.is_empty() && self.soft_blocks.contains(&block.span.lo) {
            Group::Clause
        } else {
            Group::Block
        };
        self.brace(block.span, style)?;
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let { pattern, ty, value, .. } => {
                    self.work.push(Visit::Pattern(pattern));
                    self.work.extend(ty.iter().map(Visit::Type));
                    self.work.push(Visit::Expr(value));
                }
                Stmt::Require { cond, .. } => self.work.push(Visit::Expr(cond)),
                Stmt::RequireLet { pattern, value, .. } => {
                    self.work.push(Visit::Pattern(pattern));
                    self.work.push(Visit::Expr(value));
                }
            }
        }
        self.work.push(Visit::Expr(&block.tail));
        Ok(())
    }

    fn model_entries(&mut self, entries: &'a [ModelEntry]) -> Result<(), Diagnostic> {
        for entry in entries {
            match entry {
                ModelEntry::Atoms { span, .. } => self.brace(*span, Group::Tight)?,
                ModelEntry::Type { ty, ty_args, target, span } => {
                    if !ty_args.is_empty() {
                        let range = Span { lo: ty.span.hi, hi: target.span.lo };
                        self.angle_group(range)?;
                        self.work.extend(ty_args.iter().map(Visit::Type));
                    }
                    let _ = span;
                    self.work.push(Visit::Type(target));
                }
                ModelEntry::Const { value, .. } => self.work.push(Visit::Expr(value)),
                ModelEntry::Set { value, .. } => {
                    if let ExprKind::Seq(items) = &value.kind
                        && items.len() > 1
                    {
                        let open = self.punct(value.span, Punct::LBracket)?;
                        if let Some(container) = self.layout.tokens[open].container.as_mut() {
                            container.style = Group::Rows;
                        }
                    }
                    self.work.push(Visit::Expr(value));
                }
                ModelEntry::Spec { .. } | ModelEntry::Refines { .. } => {}
            }
        }
        Ok(())
    }

    fn item(&mut self, item: &'a Item) -> Result<(), Diagnostic> {
        match item {
            Item::Use(u) => {
                // Keep `lib::a`, `lib::a::*`, and `lib::a::{..}` tightly glued.
                let glued: Vec<usize> =
                    self.in_span(u.module.span).skip(1).map(|t| t.index).collect();
                for i in glued {
                    self.layout.tokens[i].glue_left = true;
                }
                match &u.imports {
                    crate::ast::UseImports::Glob => {
                        let tail = Span { lo: u.module.span.hi, hi: u.span.hi };
                        if let Some(star) = self.find_punct(tail, Punct::Star) {
                            self.layout.tokens[star].glue_left = true;
                        }
                    }
                    crate::ast::UseImports::List(_) => {
                        let tail = Span { lo: u.module.span.hi, hi: u.span.hi };
                        if let Some(open) = self.find_punct(tail, Punct::LBrace) {
                            self.layout.tokens[open].glue_left = true;
                        }
                        self.brace(u.span, Group::Tight)?;
                    }
                    crate::ast::UseImports::Path => {
                        if self.find_punct(u.span, Punct::LBrace).is_some() {
                            self.brace(u.span, Group::Block)?;
                        }
                    }
                }
                for given in &u.givens {
                    match given {
                        Given::Type { ty, .. } => self.work.push(Visit::Type(ty)),
                        Given::Const { value, .. } => self.work.push(Visit::Expr(value)),
                    }
                }
            }
            Item::Const(c) => {
                self.work.push(Visit::Type(&c.ty));
                self.work.extend(c.value.iter().map(Visit::Expr));
            }
            Item::Type(t) => {
                if !t.type_params.is_empty() {
                    let end = t.type_params.last().expect("param").span.hi;
                    self.angle_group(Span { lo: t.name.span.hi, hi: end + 2 })?;
                }
                self.type_definition(t)?;
            }
            Item::Struct(s) => {
                if !s.type_params.is_empty() {
                    let brace = self.punct(s.span, Punct::LBrace)?;
                    self.angle_group(Span { lo: s.name.span.hi, hi: self.tokens[brace].span.lo })?;
                }
                self.brace(s.span, Group::Rows)?;
                self.collection(s.span, Punct::LBrace, !s.fields.is_empty())?;
                self.work.extend(s.fields.iter().map(|f| Visit::Type(&f.ty)));
            }
            Item::Trait(t) => {
                if !t.type_params.is_empty() {
                    let brace = self.punct(t.span, Punct::LBrace)?;
                    self.angle_group(Span { lo: t.name.span.hi, hi: self.tokens[brace].span.lo })?;
                }
                self.brace(t.span, Group::Block)?;
                for m in &t.items {
                    if let Some(sp) = m.self_param
                        && sp.mode == crate::ast::SelfMode::Borrow
                    {
                        self.unary(sp.span, Punct::Amp)?;
                    }
                    self.work.push(Visit::Type(&m.ret));
                    self.work.extend(m.params.iter().map(|p| Visit::Type(&p.ty)));
                }
            }
            Item::Impl(i) => {
                let brace = self.punct(i.span, Punct::LBrace)?;
                let header_end = self.tokens[brace].span.lo;
                if !i.type_params.is_empty() {
                    self.angle_group(Span { lo: i.span.lo, hi: header_end })?;
                }
                if let Some(tr) = &i.trait_path
                    && !i.trait_args.is_empty()
                {
                    self.angle_group(Span { lo: tr.span.hi, hi: i.ty.span.lo })?;
                    self.work.extend(i.trait_args.iter().map(Visit::Type));
                }
                if !i.ty_args.is_empty() {
                    self.angle_group(Span { lo: i.ty.span.hi, hi: header_end })?;
                    self.work.extend(i.ty_args.iter().map(Visit::Type));
                }
                self.brace(i.span, Group::Block)?;
                for f in i.items.iter().skip(1) {
                    self.boundary(f.span.lo, Break::Blank);
                }
                self.work.extend(i.items.iter().map(Visit::Function));
            }
            Item::Fn(f) => self.work.push(Visit::Function(f)),
            Item::Spec(s) => {
                self.brace(s.span, Group::Block)?;
                self.model_entries(&s.entries)?;
            }
            Item::Model(m) => {
                self.brace(m.span, Group::Block)?;
                self.model_entries(&m.entries)?;
            }
        }
        Ok(())
    }

    fn variant_breaks(&mut self, item: &crate::ast::TypeItem, ctors: &[crate::ast::CtorDecl]) {
        let Some(ctor) = ctors.first() else { return };
        let Some(name) = self.index(ctor.span.lo) else { return };
        let first = if name > 0 && self.tokens[name - 1].tok == Tok::Punct(Punct::Pipe) {
            name - 1
        } else {
            name
        };
        let last = self.tokens.partition_point(|t| t.span.lo < item.span.hi).saturating_sub(1);
        self.layout.tokens[first].group_end = Some(last);
        self.layout.tokens[first].group_break = true;
        for ctor in ctors.iter().skip(1) {
            if let Some(name) = self.index(ctor.span.lo) {
                self.layout.tokens[name - 1].before = Break::Line;
            }
        }
    }

    fn type_definition(&mut self, item: &'a crate::ast::TypeItem) -> Result<(), Diagnostic> {
        match &item.def {
            TypeDef::Atoms => {}
            TypeDef::Alias(ty) => self.work.push(Visit::Type(ty)),
            TypeDef::Variant(ctors) => {
                self.variant_breaks(item, ctors);
                for ctor in ctors {
                    match &ctor.payload {
                        Payload::None => {}
                        Payload::Positional(types) => {
                            self.work.extend(types.iter().map(Visit::Type))
                        }
                        Payload::Named(fields) => {
                            self.brace(ctor.span, Group::Spaced)?;
                            self.work.extend(fields.iter().map(|f| Visit::Type(&f.ty)));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn angle_group(&mut self, range: Span) -> Result<(), Diagnostic> {
        let Some(open) = self.find_punct(range, Punct::Lt) else {
            return Ok(());
        };
        let mut depth = 0usize;
        let mut close = None;
        for t in self.in_span(Span { lo: self.tokens[open].span.lo, hi: range.hi }) {
            match t.token.tok {
                Tok::Punct(Punct::Lt) => depth += 1,
                Tok::Punct(Punct::Gt) => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        close = Some(t.index);
                        break;
                    }
                }
                _ => {}
            }
        }
        let close = close.ok_or_else(|| {
            Diagnostic::new(range, "formatter could not locate a generic type closer")
        })?;
        self.layout.tokens[open].container =
            Some(Container { close, style: Group::Tight, trailing_comma: false });
        self.layout.tokens[open].glue_left = true;
        Ok(())
    }

    fn ty(&mut self, ty: &'a TypeExpr) -> Result<(), Diagnostic> {
        match &ty.kind {
            TypeExprKind::Path(path, args) => {
                if !args.is_empty() {
                    self.angle_group(Span { lo: path.span.hi, hi: ty.span.hi })?;
                }
                self.work.extend(args.iter().map(Visit::Type));
            }
            TypeExprKind::AnyTrait(path, args) => {
                if !args.is_empty() {
                    self.angle_group(Span { lo: path.span.hi, hi: ty.span.hi })?;
                }
                self.work.extend(args.iter().map(Visit::Type));
            }
            TypeExprKind::Tuple(types) => self.work.extend(types.iter().map(Visit::Type)),
            TypeExprKind::Range { lo, hi, .. } => {
                self.work.push(Visit::Expr(lo));
                self.work.push(Visit::Expr(hi));
            }
            TypeExprKind::Fn { params, ret } => {
                self.work.push(Visit::Type(ret));
                self.work.extend(params.iter().map(Visit::Type));
            }
        }
        Ok(())
    }

    fn unary(&mut self, span: Span, punct: Punct) -> Result<(), Diagnostic> {
        let i = self.punct(span, punct)?;
        self.layout.tokens[i].unary = true;
        Ok(())
    }

    fn pattern(&mut self, p: &'a Pattern) -> Result<(), Diagnostic> {
        match &p.kind {
            PatternKind::Int(n) if *n < 0 => self.unary(p.span, Punct::Minus)?,
            PatternKind::BitVec(raw) | PatternKind::Float(raw) if raw.starts_with('-') => {
                self.unary(p.span, Punct::Minus)?
            }
            PatternKind::Wild
            | PatternKind::Path(_)
            | PatternKind::Int(_)
            | PatternKind::BitVec(_)
            | PatternKind::Float(_)
            | PatternKind::Char(_)
            | PatternKind::Str(_)
            | PatternKind::Bool(_) => {}
            PatternKind::Positional(_, ps) | PatternKind::Tuple(ps) | PatternKind::Or(ps) => {
                self.work.extend(ps.iter().map(Visit::Pattern))
            }
            PatternKind::Named { fields, path, .. } => {
                self.brace(Span { lo: path.span.hi, hi: p.span.hi }, Group::Spaced)?;
                self.work.extend(fields.iter().filter_map(|(_, p)| p.as_ref()).map(Visit::Pattern));
            }
        }
        Ok(())
    }

    fn binders(&mut self, binders: &'a [Binder]) {
        for b in binders {
            self.work.push(Visit::Pattern(&b.pattern));
            match &b.domain {
                Domain::In(e) => self.work.push(Visit::Expr(e)),
                Domain::Type(t) => self.work.push(Visit::Type(t)),
            }
        }
    }

    fn expr(&mut self, e: &'a Expr) -> Result<(), Diagnostic> {
        match &e.kind {
            ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Path(_)
            | ExprKind::SelfValue
            | ExprKind::Hole => {}
            ExprKind::Int(n) => {
                if *n < 0 {
                    self.unary(e.span, Punct::Minus)?;
                }
            }
            ExprKind::BitVec(raw) | ExprKind::Float(raw) => {
                if raw.starts_with('-') {
                    self.unary(e.span, Punct::Minus)?;
                }
            }
            ExprKind::Tuple(es) => {
                // Parenthesized expressions are not singleton tuples.
                self.collection(e.span, Punct::LParen, es.len() > 1)?;
                self.work.extend(es.iter().map(Visit::Expr));
            }
            ExprKind::Seq(es) => {
                self.collection(e.span, Punct::LBracket, !es.is_empty())?;
                self.work.extend(es.iter().map(Visit::Expr));
            }
            ExprKind::Set(es) => {
                self.brace(e.span, Group::Tight)?;
                self.collection(e.span, Punct::LBrace, !es.is_empty())?;
                self.work.extend(es.iter().map(Visit::Expr));
            }
            ExprKind::Any { binders, body } => self.any(e.span, binders, body)?,
            ExprKind::Map(entries) => {
                self.brace(e.span, Group::Tight)?;
                self.collection(e.span, Punct::LBrace, !entries.is_empty())?;
                for (k, v) in entries {
                    self.work.push(Visit::Expr(k));
                    self.work.push(Visit::Expr(v));
                }
            }
            ExprKind::SetOf { value, binders, filter } => {
                self.set_comprehension(e.span, value, binders, filter.as_deref())?
            }
            ExprKind::MapOf { key, value, binders } => {
                self.brace(e.span, Group::Tight)?;
                self.work.push(Visit::Expr(key));
                self.work.push(Visit::Expr(value));
                self.binders(binders);
            }
            ExprKind::GenericPath { path, type_args, .. } => {
                if !type_args.is_empty() {
                    self.angle_group(Span { lo: path.span.hi, hi: e.span.hi })?;
                    self.work.extend(type_args.iter().map(Visit::Type));
                }
            }
            ExprKind::Struct { path, type_args, fields, base } => {
                // Keep the base and its field updates on separate, scannable rows.
                let style =
                    if base.is_some() && !fields.is_empty() { Group::Rows } else { Group::Spaced };
                let body = Span { lo: path.span.hi, hi: e.span.hi };
                if !type_args.is_empty() {
                    let brace = self.punct(body, Punct::LBrace)?;
                    self.angle_group(Span { lo: path.span.hi, hi: self.tokens[brace].span.lo })?;
                    self.work.extend(type_args.iter().map(Visit::Type));
                }
                self.brace(body, style)?;
                self.collection(body, Punct::LBrace, !fields.is_empty() || base.is_some())?;
                for (name, value) in fields {
                    let Some(value) = value else { continue };
                    self.mark_group(name.span.lo, value.span.hi);
                    if let Some(i) = self.index(value.span.lo) {
                        self.layout.tokens[i].before = Break::Soft;
                        self.layout.tokens[i].nest_after = true;
                    }
                    self.work.push(Visit::Expr(value));
                }
                self.work.extend(base.iter().map(|e| Visit::Expr(e)));
            }
            ExprKind::Call { callee: target, args } => {
                self.work.push(Visit::Expr(target));
                self.work.extend(args.iter().map(|a| Visit::Expr(&a.value)));
            }
            ExprKind::Method { receiver, method, args } => {
                if matches!(method.text.as_str(), "any" | "all")
                    && let Ok(paren) =
                        self.punct(Span { lo: method.span.hi, hi: e.span.hi }, Punct::LParen)
                {
                    self.layout.tokens[paren].glue_left = true;
                }
                self.record_receiver(receiver);
                self.work.push(Visit::Expr(receiver));
                self.work.extend(args.iter().map(|a| Visit::Expr(&a.value)));
            }
            ExprKind::Field { base, .. } | ExprKind::Component { base, .. } => {
                self.work.push(Visit::Expr(base))
            }
            ExprKind::Index { base, index } => self.index_expression(e.span, base, index)?,
            ExprKind::Unary { op, operand } => self.prefix_expression(e.span, *op, operand)?,
            ExprKind::Binary { lhs, rhs, .. } => {
                self.mark_group(e.span.lo, e.span.hi);
                self.work.push(Visit::Expr(lhs));
                self.work.push(Visit::Expr(rhs));
            }
            ExprKind::Range { lo: lhs, hi: rhs, .. } => {
                self.work.push(Visit::Expr(lhs));
                self.work.push(Visit::Expr(rhs));
            }
            ExprKind::If { cond, then, otherwise } => {
                self.if_expression(e.span, cond, then, otherwise.as_deref())
            }
            ExprKind::Match { scrutinee, arms } => {
                self.match_expression(e.span, scrutinee, arms)?
            }
            ExprKind::Block(b) | ExprKind::Within { body: b, .. } => {
                self.work.push(Visit::Block(b))
            }
            ExprKind::Quant { binders, body, .. } => {
                self.binders(binders);
                self.work.push(Visit::Block(body));
            }
            ExprKind::Random { set, outcome, .. } => {
                self.work.push(Visit::Expr(set));
                self.work.push(Visit::Block(outcome));
            }
            ExprKind::Closure { style, params, ret, body } => {
                self.closure(e.span, *style, params, ret.as_ref(), body)?
            }
            ExprKind::Try(inner) => self.work.push(Visit::Expr(inner)),
        }
        Ok(())
    }

    fn any(
        &mut self,
        span: Span,
        binders: &'a [Binder],
        body: &'a AnyBody,
    ) -> Result<(), Diagnostic> {
        self.binders(binders);
        match body {
            AnyBody::Arms(arms) => {
                let after_binders = binders.last().map_or(span.lo, |b| b.span.hi);
                let body = Span { lo: after_binders, hi: span.hi };
                self.brace(body, Group::Spaced)?;
                self.collection(body, Punct::LBrace, !arms.is_empty())?;
                self.work.extend(arms.iter().map(Visit::Expr));
            }
            AnyBody::Block(block) => {
                if !binders.is_empty() && block.stmts.is_empty() {
                    self.redundant_choice(&block.tail);
                }
                self.work.push(Visit::Block(block));
            }
        }
        Ok(())
    }

    /// Records `tail` if it is an unparenthesized `any { a, b, .. }` without binders.
    fn redundant_choice(&mut self, tail: &Expr) {
        let ExprKind::Any { binders, body: AnyBody::Arms(arms) } = &tail.kind else { return };
        if !binders.is_empty() || arms.len() < 2 {
            return;
        }
        let Some(any) = self.index(tail.span.lo) else { return };
        if self.tokens[any].tok != Tok::Keyword(Keyword::Any) {
            return;
        }
        let open = any + 1;
        if self.tokens.get(open).map(|t| &t.tok) != Some(&Tok::Punct(Punct::LBrace)) {
            return;
        }
        let Some(Container { close, .. }) = self.layout.tokens[open].container else { return };
        self.layout.redundant_choices.push(RedundantChoice { any, open, close });
    }

    fn set_comprehension(
        &mut self,
        span: Span,
        value: &'a Expr,
        binders: &'a [Binder],
        filter: Option<&'a Expr>,
    ) -> Result<(), Diagnostic> {
        self.brace(span, Group::Tight)?;
        self.work.push(Visit::Expr(value));
        self.binders(binders);
        self.work.extend(filter.map(Visit::Expr));
        Ok(())
    }

    fn index_expression(
        &mut self,
        span: Span,
        base: &'a Expr,
        index: &'a Expr,
    ) -> Result<(), Diagnostic> {
        let i = self.punct(Span { lo: base.span.hi, hi: span.hi }, Punct::LBracket)?;
        self.layout.tokens[i].glue_left = true;
        self.work.push(Visit::Expr(base));
        self.work.push(Visit::Expr(index));
        Ok(())
    }

    fn prefix_expression(
        &mut self,
        span: Span,
        op: UnaryOp,
        operand: &'a Expr,
    ) -> Result<(), Diagnostic> {
        self.unary(
            Span { lo: span.lo, hi: operand.span.lo },
            if op == UnaryOp::Not { Punct::Bang } else { Punct::Minus },
        )?;
        self.work.push(Visit::Expr(operand));
        Ok(())
    }

    fn record_receiver(&mut self, receiver: &Expr) {
        if !matches!(receiver.kind, ExprKind::Struct { .. }) {
            return;
        }
        let Some(mut open) = self.index(receiver.span.lo) else { return };
        let mut end = self.tokens.partition_point(|t| t.span.lo < receiver.span.hi);
        while self.tokens[open].tok == Tok::Punct(Punct::LParen) {
            let Some(container) = self.layout.tokens[open].container else { break };
            if container.close + 1 != end {
                break;
            }
            self.layout.record_parens.push([open, container.close]);
            open += 1;
            end -= 1;
        }
    }

    fn mark_group(&mut self, lo: u32, hi: u32) {
        let Some(start) = self.index(lo) else { return };
        let end = self.tokens.partition_point(|t| t.span.lo < hi).saturating_sub(1);
        if end > start {
            let previous = self.layout.tokens[start].group_end.unwrap_or(end);
            self.layout.tokens[start].group_end = Some(previous.max(end));
        }
    }

    fn if_expression(
        &mut self,
        span: Span,
        cond: &'a Expr,
        then: &'a Block,
        otherwise: Option<&'a Expr>,
    ) {
        if !self.inner_if.contains(&span.lo) {
            self.mark_group(span.lo, span.hi);
        }
        self.soft_blocks.push(then.span.lo);
        if let Some(other) = otherwise {
            match &other.kind {
                ExprKind::If { .. } => self.inner_if.push(other.span.lo),
                ExprKind::Block(block) => self.soft_blocks.push(block.span.lo),
                _ => {}
            }
        }
        self.work.push(Visit::Expr(cond));
        self.work.push(Visit::Block(then));
        self.work.extend(otherwise.map(Visit::Expr));
    }

    fn match_expression(
        &mut self,
        span: Span,
        scrutinee: &'a Expr,
        arms: &'a [Arm],
    ) -> Result<(), Diagnostic> {
        self.brace(Span { lo: scrutinee.span.hi, hi: span.hi }, Group::Rows)?;
        self.work.push(Visit::Expr(scrutinee));
        for arm in arms {
            self.boundary(arm.pattern.span.lo, Break::Line);
            self.work.push(Visit::Pattern(&arm.pattern));
            if let Some(guard) = &arm.guard {
                self.work.push(Visit::Expr(guard));
            }
            self.work.push(Visit::Expr(&arm.body));
        }
        Ok(())
    }

    fn closure(
        &mut self,
        span: Span,
        style: ClosureStyle,
        params: &'a [crate::ast::ClosureParam],
        ret: Option<&'a TypeExpr>,
        body: &'a Expr,
    ) -> Result<(), Diagnostic> {
        if style == ClosureStyle::Pipe {
            let body_is_block = matches!(body.kind, ExprKind::Block(_));
            if let Ok(open) = self.punct(Span { lo: span.lo, hi: body.span.lo }, Punct::Pipe) {
                let close = self
                    .in_span(Span { lo: self.tokens[open].span.hi, hi: body.span.lo })
                    .rev()
                    .find_map(|t| (t.token.tok == Tok::Punct(Punct::Pipe)).then_some(t.index))
                    .ok_or_else(|| {
                        Diagnostic::new(span, "formatter could not locate closure parameters")
                    })?;
                self.layout.tokens[open].closure = Some(ClosurePipe::Open);
                self.layout.tokens[close].closure = Some(ClosurePipe::Close);
                self.layout.pipe_closures.push(PipeClosure {
                    open,
                    close: Some(close),
                    body_is_block,
                    body_end: body.span.hi,
                });
            } else if let Ok(open) = self.punct(Span { lo: span.lo, hi: body.span.lo }, Punct::OrOr)
            {
                self.layout.pipe_closures.push(PipeClosure {
                    open,
                    close: None,
                    body_is_block,
                    body_end: body.span.hi,
                });
            }
        }
        for p in params {
            self.work.push(Visit::Pattern(&p.pattern));
            if let Some(ty) = &p.ty {
                self.work.push(Visit::Type(ty));
            }
        }
        if let Some(ret) = ret {
            self.work.push(Visit::Type(ret));
        }
        if matches!(body.kind, ExprKind::Block(_)) {
            self.soft_blocks.push(body.span.lo);
        }
        self.work.push(Visit::Expr(body));
        Ok(())
    }

    fn visit(&mut self, visit: Visit<'a>) -> Result<(), Diagnostic> {
        match visit {
            Visit::Item(i) => self.item(i),
            Visit::Expr(e) => self.expr(e),
            Visit::Type(t) => self.ty(t),
            Visit::Pattern(p) => self.pattern(p),
            Visit::Block(b) => self.block(b),
            Visit::Function(f) => {
                if !f.type_params.is_empty() {
                    let paren =
                        self.punct(Span { lo: f.name.span.hi, hi: f.body.span.lo }, Punct::LParen)?;
                    self.angle_group(Span { lo: f.name.span.hi, hi: self.tokens[paren].span.lo })?;
                }
                if let Some(sp) = f.self_param
                    && sp.mode == crate::ast::SelfMode::Borrow
                {
                    self.unary(sp.span, Punct::Amp)?;
                }
                self.work.push(Visit::Block(&f.body));
                self.work.push(Visit::Type(&f.ret));
                self.work.extend(f.params.iter().map(|p| Visit::Type(&p.ty)));
                Ok(())
            }
        }
    }
}
