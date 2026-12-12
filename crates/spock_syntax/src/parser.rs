//! The parser of `.spock` files (RFD0001, Grammar): recursive descent, with precedence
//! climbing for binary operators.

use crate::{
    Diagnostic, Span,
    ast::*,
    lexer::{Keyword, Punct, Tok, Token, lex},
};

type Result<T> = std::result::Result<T, Diagnostic>;

/// Maximum expression nesting depth accepted before returning a diagnostic instead of
/// risking a stack overflow (tighter on `wasm32`, where host JS engines cap the call stack).
#[cfg(target_arch = "wasm32")]
const MAX_EXPR_DEPTH: usize = 512;
#[cfg(not(target_arch = "wasm32"))]
const MAX_EXPR_DEPTH: usize = 12_000;

// On `wasm32`, WebKit's Worker stack is ~512 KiB (half of V8's), and its middle JIT tier
// (BBQ, active after ~1–40 checks) uses the largest frames of any browser tier. Weight each
// recursive parser construct on `wasm32` against WebKit's used-Worker stack so every nested
// shape keeps ~1.5x+ margin, while flat iterative chains (`||`, `&&`, `+`, `-`, `|`, `&`,
// `++`, `let`, `require`, `else if`) stay at cost 1.
#[cfg(target_arch = "wasm32")]
const COST_EXPR: usize = 5;
#[cfg(not(target_arch = "wasm32"))]
const COST_EXPR: usize = 1;

#[cfg(target_arch = "wasm32")]
const COST_PREFIX: usize = 3;
#[cfg(not(target_arch = "wasm32"))]
const COST_PREFIX: usize = 1;

#[cfg(target_arch = "wasm32")]
const COST_LIST: usize = 4;
#[cfg(not(target_arch = "wasm32"))]
const COST_LIST: usize = 0;

const COST_ELIF: usize = 1;

const COST_CHAIN: usize = 1;

const COST_STMT: usize = 1;

#[cfg(target_arch = "wasm32")]
const COST_BLOCK: usize = 4;
#[cfg(not(target_arch = "wasm32"))]
const COST_BLOCK: usize = 0;

#[cfg(target_arch = "wasm32")]
const COST_TYPE: usize = 2;
#[cfg(not(target_arch = "wasm32"))]
const COST_TYPE: usize = 1;

#[cfg(target_arch = "wasm32")]
const COST_PATTERN: usize = 4;
#[cfg(not(target_arch = "wasm32"))]
const COST_PATTERN: usize = 1;

/// Parses a whole file.
pub fn parse(source: &str) -> Result<File> {
    let mut parser = Parser::new(lex(source)?);
    let res = (|| {
        let mut items = Vec::new();
        while !parser.at_eof() {
            items.push(parser.item()?);
        }
        Ok(File { items })
    })();
    parser.finish(res)
}

/// Parses one expression, for tests and tools.
pub fn parse_expr(source: &str) -> Result<Expr> {
    let mut parser = Parser::new(lex(source)?);
    let res = (|| {
        let expr = parser.expr()?;
        if !parser.at_eof() {
            return Err(parser.unexpected("the end of the expression"));
        }
        Ok(expr)
    })();
    parser.finish(res)
}

/// Parses a trace's changes of a state, `x = 1, pc[a] = Write`, as `spock check` prints
/// them, one or more with a `,` between them (RFD0008).
pub fn parse_changes(source: &str) -> Result<Vec<Change>> {
    let mut parser = Parser::new(lex(source)?);
    let res = (|| {
        let mut changes = vec![parser.change()?];
        while parser.eat(Punct::Comma) && !parser.at_eof() {
            changes.push(parser.change()?);
        }
        if !parser.at_eof() {
            return Err(parser.unexpected("`,` and another change"));
        }
        Ok(changes)
    })();
    parser.finish(res)
}

/// Parses a path into a state, `x` or `pc[a].pc`, as a trace's JSON names a part of one.
pub fn parse_path(source: &str) -> Result<Vec<PathStep>> {
    let mut parser = Parser::new(lex(source)?);
    let res = (|| {
        let path = parser.path_steps()?;
        if !parser.at_eof() {
            return Err(parser.unexpected("the end of the path"));
        }
        Ok(path)
    })();
    parser.finish(res)
}

fn too_deep_message(what: &str) -> String {
    #[cfg(target_arch = "wasm32")]
    {
        format!(
            "{what} is nested deeper than {MAX_EXPR_DEPTH} levels \
             (the wasm build's limit, with nested calls, blocks, and lists counting as several; \
             installed `spock` allows 12,000)"
        )
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        format!("{what} is nested deeper than {MAX_EXPR_DEPTH} levels")
    }
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
    no_paren_range_before: usize,
    too_deep: Option<(Span, &'static str)>,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Parser { tokens, pos: 0, depth: 0, no_paren_range_before: 0, too_deep: None }
    }

    /// Records a depth-limit error with zero allocation or formatting at the deepest frame;
    /// `Parser::finish` formats the diagnostic once the call stack has unwound.
    fn too_deep(&mut self, span: Span, what: &'static str) -> Diagnostic {
        if self.too_deep.is_none() {
            self.too_deep = Some((span, what));
        }
        Diagnostic::new(span, String::new())
    }

    fn finish<T>(&self, res: Result<T>) -> Result<T> {
        res.map_err(|err| match self.too_deep {
            Some((span, what)) => Diagnostic::new(span, too_deep_message(what)),
            None => err,
        })
    }

    fn with_depth<T>(
        &mut self,
        span: Span,
        what: &'static str,
        cost: usize,
        f: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        if self.depth + cost > MAX_EXPR_DEPTH {
            return Err(self.too_deep(span, what));
        }
        self.depth += cost;
        let res = grow_stack(|| f(self));
        self.depth -= cost;
        res
    }
}

/// Binary operators: their level (RFD0001's table) and associativity.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Assoc {
    Left,
    Right,
    None,
}

/// The level of a binder's value domain: `|` and tighter.
const DOMAIN_LEVEL: u8 = 5;
const RANGE_LEVEL: u8 = 8;
const SHIFT_LEVEL: u8 = RANGE_LEVEL + 1;
// Type ranges parse each bound at SUM_LEVEL, which must exclude `..` and `..=`.
const SUM_LEVEL: u8 = SHIFT_LEVEL + 1;
const PRODUCT_LEVEL: u8 = SUM_LEVEL + 1;
const PREFIX_LEVEL: u8 = PRODUCT_LEVEL + 1;

enum Infix {
    Binary(BinaryOp),
    Range { inclusive: bool },
}

fn infix(tok: &Tok) -> Option<(Infix, u8, Assoc)> {
    use BinaryOp::*;
    let binary = |op, level, assoc| Some((Infix::Binary(op), level, assoc));
    match tok {
        Tok::Punct(p) => match p {
            Punct::Implies => binary(Implies, 1, Assoc::Right),
            Punct::OrOr => binary(Or, 2, Assoc::Left),
            Punct::AndAnd => binary(And, 3, Assoc::Left),
            Punct::EqEq => binary(Eq, 4, Assoc::None),
            Punct::Ne => binary(Ne, 4, Assoc::None),
            Punct::Lt => binary(Lt, 4, Assoc::None),
            Punct::Le => binary(Le, 4, Assoc::None),
            Punct::Gt => binary(Gt, 4, Assoc::None),
            Punct::Ge => binary(Ge, 4, Assoc::None),
            Punct::Pipe => binary(Union, 5, Assoc::Left),
            Punct::Caret => binary(Xor, 6, Assoc::Left),
            Punct::Amp => binary(Intersect, 7, Assoc::Left),
            Punct::DotDot => Some((Infix::Range { inclusive: false }, RANGE_LEVEL, Assoc::None)),
            Punct::DotDotEq => Some((Infix::Range { inclusive: true }, RANGE_LEVEL, Assoc::None)),
            Punct::Plus => binary(Add, SUM_LEVEL, Assoc::Left),
            Punct::Minus => binary(Sub, SUM_LEVEL, Assoc::Left),
            Punct::PlusPlus => binary(Concat, SUM_LEVEL, Assoc::Left),
            Punct::Star => binary(Mul, PRODUCT_LEVEL, Assoc::Left),
            Punct::Slash => binary(Div, PRODUCT_LEVEL, Assoc::Left),
            Punct::Percent => binary(Rem, PRODUCT_LEVEL, Assoc::Left),
            _ => None,
        },
        Tok::Keyword(Keyword::In) => binary(In, 4, Assoc::None),
        _ => None,
    }
}

/// Where an expression is: some positions can't hold a struct literal, because the `{`
/// after a name there starts a block (`if x { .. }`, `any p in procs { .. }`).
struct FnHeader {
    is_spec: bool,
    kind: FnKind,
    name: Ident,
    type_params: Vec<Ident>,
    self_param: Option<SelfParam>,
    params: Vec<Param>,
    ret: TypeExpr,
}

#[derive(Clone, Copy)]
struct Restrict {
    no_struct: bool,
}

const FREE: Restrict = Restrict { no_struct: false };
const NO_STRUCT: Restrict = Restrict { no_struct: true };

impl Parser {
    // Tokens.

    fn peek(&self) -> &Tok {
        &self.tokens[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        &self.tokens[(self.pos + n).min(self.tokens.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.tokens[self.pos].span
    }

    fn prev_span(&self) -> Span {
        self.tokens[self.pos.saturating_sub(1)].span
    }

    fn at_eof(&self) -> bool {
        *self.peek() == Tok::Eof
    }

    fn bump(&mut self) -> Token {
        let token = self.tokens[self.pos].clone();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        token
    }

    fn at(&self, p: Punct) -> bool {
        *self.peek() == Tok::Punct(p)
    }

    fn at_kw(&self, k: Keyword) -> bool {
        *self.peek() == Tok::Keyword(k)
    }

    fn eat(&mut self, p: Punct) -> bool {
        let at = self.at(p);
        if at {
            self.bump();
        }
        at
    }

    fn eat_kw(&mut self, k: Keyword) -> bool {
        let at = self.at_kw(k);
        if at {
            self.bump();
        }
        at
    }

    fn unexpected(&self, expected: &str) -> Diagnostic {
        Diagnostic::new(
            self.span(),
            format!("expected {expected}, found {}", self.peek().describe()),
        )
    }

    fn expect(&mut self, p: Punct) -> Result<Span> {
        if self.at(p) {
            Ok(self.bump().span)
        } else {
            Err(self.unexpected(&format!("`{}`", p.text())))
        }
    }

    fn expect_kw(&mut self, k: Keyword) -> Result<Span> {
        if self.at_kw(k) {
            Ok(self.bump().span)
        } else {
            Err(self.unexpected(&format!("`{}`", k.text())))
        }
    }

    fn ident(&mut self, what: &str) -> Result<Ident> {
        match self.peek().clone() {
            Tok::Ident(text) => Ok(Ident { text, span: self.bump().span }),
            Tok::Keyword(k) => Err(Diagnostic::new(
                self.span(),
                format!("expected {what}, found the keyword `{}`", k.text()),
            )),
            _ => Err(self.unexpected(what)),
        }
    }

    /// `a` or `A::b::C`.
    fn path(&mut self, what: &str) -> Result<Path> {
        let first = self.ident(what)?;
        let mut span = first.span;
        let mut segments = vec![first];
        while self.at(Punct::ColonColon) && *self.peek_at(1) != Tok::Punct(Punct::Lt) {
            self.bump();
            let next = self.ident("a name after `::`")?;
            span = span.to(next.span);
            segments.push(next);
        }
        Ok(Path { segments, span })
    }

    /// Optional type parameter list `<A, B>`.
    fn type_params(&mut self) -> Result<Vec<Ident>> {
        if !self.eat(Punct::Lt) {
            return Ok(Vec::new());
        }
        let params = self.list(Punct::Comma, Punct::Gt, |p| p.ident("a type parameter"))?;
        if params.is_empty() {
            return Err(Diagnostic::new(self.prev_span(), "expected at least one type parameter"));
        }
        Ok(params)
    }

    /// Optional type argument list `<T, U>`.
    fn type_args(&mut self) -> Result<Vec<TypeExpr>> {
        if !self.eat(Punct::Lt) {
            return Ok(Vec::new());
        }
        let args = self.list(Punct::Comma, Punct::Gt, |p| p.type_expr())?;
        if args.is_empty() {
            return Err(Diagnostic::new(self.prev_span(), "expected at least one type argument"));
        }
        Ok(args)
    }

    /// Items separated by `sep` until `close`, which is consumed. A trailing `sep` is allowed.
    fn list<T>(
        &mut self,
        sep: Punct,
        close: Punct,
        mut item: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<Vec<T>> {
        self.depth += COST_LIST;
        let res = (|| {
            let mut items = Vec::new();
            while !self.eat(close) {
                items.push(item(self)?);
                if !self.eat(sep) {
                    self.expect(close).map_err(|_| {
                        self.unexpected(&format!("`{}` or `{}`", sep.text(), close.text()))
                    })?;
                    break;
                }
            }
            Ok(items)
        })();
        self.depth -= COST_LIST;
        res
    }

    // Items.

    fn item(&mut self) -> Result<Item> {
        match self.peek() {
            Tok::Keyword(Keyword::Use) => self.use_item().map(Item::Use),
            Tok::Keyword(Keyword::Const) => self.const_item().map(Item::Const),
            Tok::Keyword(Keyword::Type) => self.type_item().map(Item::Type),
            Tok::Keyword(Keyword::Struct) => self.struct_item().map(Item::Struct),
            Tok::Keyword(Keyword::Trait) => self.trait_item().map(Item::Trait),
            Tok::Keyword(Keyword::Impl) => self.impl_item().map(Item::Impl),
            Tok::Keyword(Keyword::Fn | Keyword::Action) => self.fn_item().map(Item::Fn),
            Tok::Keyword(Keyword::Spec) if *self.peek_at(1) == Tok::Keyword(Keyword::Fn) => {
                self.fn_item().map(Item::Fn)
            }
            Tok::Keyword(Keyword::Spec) => self.spec_item().map(Item::Spec),
            Tok::Keyword(Keyword::Model) => self.model_item().map(Item::Model),
            _ => Err(self.unexpected(
                "`use`, `const`, `type`, `struct`, `trait`, `impl`, `fn`, `action`, `spec` or `model`",
            )),
        }
    }

    fn use_item(&mut self) -> Result<UseItem> {
        let start = self.expect_kw(Keyword::Use)?;
        const WHAT: &str = "a module's path from the root, as `lib::a`";
        let mut segments = vec![self.module_segment(WHAT)?];
        let mut imports = UseImports::Path;
        while self.eat(Punct::ColonColon) {
            if self.eat(Punct::Star) {
                imports = UseImports::Glob;
                break;
            }
            if self.eat(Punct::LBrace) {
                let selected = self.list(Punct::Comma, Punct::RBrace, |p| {
                    let name = p.ident("an item name")?;
                    let alias =
                        if p.eat_kw(Keyword::As) { Some(p.ident("an alias")?) } else { None };
                    let span = alias.as_ref().map_or(name.span, |a| name.span.to(a.span));
                    Ok(UseSelect { name, alias, span })
                })?;
                if selected.is_empty() {
                    return Err(Diagnostic::new(
                        self.prev_span(),
                        "expected at least one item in `use ..::{..}`",
                    ));
                }
                imports = UseImports::List(selected);
                break;
            }
            segments.push(self.module_segment("a name after `::`")?);
        }
        if self.at(Punct::Slash) {
            return Err(Diagnostic::new(
                self.span(),
                "a module path separates its names with `::`, not `/`: write `use lib::a;`",
            ));
        }
        if self.at(Punct::Dot) {
            return Err(Diagnostic::new(
                self.span(),
                "a module path separates its names with `::` and leaves out `.spock`: write `use lib::a;`",
            ));
        }
        let path_span = segments[0].span.to(segments.last().expect("segment").span);
        let file = segments.pop().ok_or_else(|| self.unexpected(WHAT))?;
        let module = ModulePath { dirs: segments, file, span: path_span };

        if imports != UseImports::Path {
            let end = self.expect(Punct::Semi)?;
            return Ok(UseItem {
                module,
                alias: None,
                imports,
                givens: Vec::new(),
                span: start.to(end),
            });
        }

        let alias = if self.eat_kw(Keyword::As) { Some(self.ident("a name")?) } else { None };
        let mut givens = Vec::new();
        if !self.at(Punct::LBrace) {
            let end = self.expect(Punct::Semi).map_err(|_| self.unexpected("`{` or `;`"))?;
            return Ok(UseItem { module, alias, imports, givens, span: start.to(end) });
        }
        self.bump();
        {
            while !self.eat(Punct::RBrace) {
                let given_start = self.span();
                if self.eat_kw(Keyword::Type) {
                    let name = self.ident("a type of the used file")?;
                    self.expect(Punct::Eq)?;
                    let ty = self.type_expr()?;
                    let span = given_start.to(self.expect(Punct::Semi)?);
                    givens.push(Given::Type { name, ty, span });
                } else if self.eat_kw(Keyword::Const) {
                    let name = self.ident("a constant of the used file")?;
                    self.expect(Punct::Eq)?;
                    let value = self.expr()?;
                    let span = given_start.to(self.expect(Punct::Semi)?);
                    givens.push(Given::Const { name, value, span });
                } else {
                    return Err(self.unexpected("`type`, `const` or `}`"));
                }
            }
        }
        Ok(UseItem { module, alias, imports, givens, span: start.to(self.prev_span()) })
    }

    /// One name of a module path. `..`, `.`, `/` and a leading `::` would leave the root, which
    /// a module path never does.
    fn module_segment(&mut self, what: &str) -> Result<Ident> {
        if self.at(Punct::Slash)
            || self.at(Punct::Dot)
            || self.at(Punct::DotDot)
            || self.at(Punct::ColonColon)
        {
            return Err(Diagnostic::new(
                self.span(),
                "a module path names a file under the root, without `::` or `/` first, `.` or `..`: write `use lib::a;`",
            ));
        }
        self.ident(what)
    }

    fn spec_item(&mut self) -> Result<SpecItem> {
        let start = self.expect_kw(Keyword::Spec)?;
        let name = self.ident("the spec's name")?;
        self.expect(Punct::LBrace)?;
        let mut entries = Vec::new();
        while !self.eat(Punct::RBrace) {
            let entry_start = self.span();
            let key = self.ident("`init`, `next`, `fairness` or `}`")?;
            self.expect(Punct::Eq)?;
            let value = self.expr()?;
            let span = entry_start.to(self.expect(Punct::Semi)?);
            entries.push(ModelEntry::Set { key, value, span });
        }
        Ok(SpecItem { name, entries, span: start.to(self.prev_span()) })
    }

    /// `consensus::main via State::as_consensus`.
    fn refinement(&mut self) -> Result<Refinement> {
        let spec = self.path("a spec")?;
        // `via` is a keyword only here, so that it stays a name elsewhere.
        match self.peek() {
            Tok::Ident(word) if word == "via" => {
                self.bump();
            }
            _ => {
                return Err(
                    self.unexpected("`via` and the function that maps a state to the spec's")
                );
            }
        }
        let map = self.path("a function")?;
        let span = spec.span.to(map.span);
        Ok(Refinement { spec, map, span })
    }

    fn const_item(&mut self) -> Result<ConstItem> {
        let start = self.expect_kw(Keyword::Const)?;
        let name = self.ident("the constant's name")?;
        self.expect(Punct::Colon).map_err(|_| {
            Diagnostic::new(
                self.span(),
                format!("constant {} needs a type: `const {}: Int;`", name.text, name.text),
            )
        })?;
        let ty = self.type_expr()?;
        let value = if self.eat(Punct::Eq) { Some(self.expr()?) } else { None };
        let end = self.expect(Punct::Semi)?;
        Ok(ConstItem { name, ty, value, span: start.to(end) })
    }

    fn type_item(&mut self) -> Result<TypeItem> {
        let start = self.expect_kw(Keyword::Type)?;
        let name = self.ident("the type's name")?;
        let type_params = self.type_params()?;
        if self.eat(Punct::Semi) {
            if !type_params.is_empty() {
                return Err(Diagnostic::new(
                    start.to(self.prev_span()),
                    "abstract atom types cannot have type parameters",
                ));
            }
            return Ok(TypeItem {
                name,
                type_params,
                def: TypeDef::Atoms,
                span: start.to(self.prev_span()),
            });
        }
        self.expect(Punct::Eq).map_err(|_| self.unexpected("`=` or `;`"))?;
        let variant = self.at(Punct::Pipe)
            || (matches!(self.peek(), Tok::Ident(_))
                && matches!(
                    self.peek_at(1),
                    Tok::Punct(Punct::Pipe | Punct::LBrace | Punct::LParen)
                ));
        if variant {
            self.eat(Punct::Pipe);
            let mut ctors = vec![self.ctor_decl()?];
            while self.eat(Punct::Pipe) {
                ctors.push(self.ctor_decl()?);
            }
            self.eat(Punct::Semi);
            return Ok(TypeItem {
                name,
                type_params,
                def: TypeDef::Variant(ctors),
                span: start.to(self.prev_span()),
            });
        }
        let ty = self.type_expr()?;
        let end = self.expect(Punct::Semi)?;
        Ok(TypeItem { name, type_params, def: TypeDef::Alias(ty), span: start.to(end) })
    }

    fn ctor_decl(&mut self) -> Result<CtorDecl> {
        let name = self.ident("a constructor")?;
        let payload = if self.eat(Punct::LParen) {
            Payload::Positional(self.list(Punct::Comma, Punct::RParen, |p| p.type_expr())?)
        } else if self.eat(Punct::LBrace) {
            let fields = self.list(Punct::Comma, Punct::RBrace, |p| p.field_decl())?;
            for f in &fields {
                if f.name.text.starts_with('#') {
                    return Err(Diagnostic::new(
                        f.name.span,
                        "ghost fields (`#field`) are only allowed on structs, not variant constructors",
                    ));
                }
            }
            Payload::Named(fields)
        } else {
            Payload::None
        };
        let span = name.span.to(self.prev_span());
        Ok(CtorDecl { name, payload, span })
    }

    /// Parses a field name, allowing an optional leading `#` for ghost fields (`#history`).
    fn field_name(&mut self, what: &str) -> Result<Ident> {
        if self.eat(Punct::Hash) {
            let h = self.prev_span();
            let ident = self.ident(what)?;
            Ok(Ident { text: format!("#{}", ident.text), span: h.to(ident.span) })
        } else {
            self.ident(what)
        }
    }

    fn field_decl(&mut self) -> Result<FieldDecl> {
        let name = self.field_name("a field")?;
        self.expect(Punct::Colon).map_err(|_| {
            Diagnostic::new(
                self.span(),
                format!("field {} needs a type: `{}: Int`", name.text, name.text),
            )
        })?;
        let ty = self.type_expr()?;
        let span = name.span.to(ty.span);
        Ok(FieldDecl { name, ty, span })
    }

    fn struct_item(&mut self) -> Result<StructItem> {
        let start = self.expect_kw(Keyword::Struct)?;
        let name = self.ident("the struct's name")?;
        let type_params = self.type_params()?;
        self.expect(Punct::LBrace)?;
        let fields = self.list(Punct::Comma, Punct::RBrace, |p| p.field_decl())?;
        Ok(StructItem { name, type_params, fields, span: start.to(self.prev_span()) })
    }

    fn trait_item(&mut self) -> Result<TraitItem> {
        let start = self.expect_kw(Keyword::Trait)?;
        let name = self.ident("the trait's name")?;
        let type_params = self.type_params()?;
        self.expect(Punct::LBrace)?;
        let mut items = Vec::new();
        while !self.eat(Punct::RBrace) {
            if !self.at_kw(Keyword::Fn)
                && !self.at_kw(Keyword::Action)
                && !self.at_kw(Keyword::Spec)
            {
                return Err(self.unexpected("`fn`, `action`, `spec fn` or `}`"));
            }
            items.push(self.trait_method()?);
        }
        Ok(TraitItem { name, type_params, items, span: start.to(self.prev_span()) })
    }

    fn trait_method(&mut self) -> Result<TraitMethod> {
        let start = self.span();
        let h = self.fn_header()?;
        let end = self.expect(Punct::Semi)?;
        Ok(TraitMethod {
            is_spec: h.is_spec,
            kind: h.kind,
            name: h.name,
            self_param: h.self_param,
            params: h.params,
            ret: h.ret,
            span: start.to(end),
        })
    }

    fn impl_item(&mut self) -> Result<ImplItem> {
        let start = self.expect_kw(Keyword::Impl)?;
        let type_params = self.type_params()?;
        let first = self.path("the type or trait")?;
        let first_args = self.type_args()?;
        let (trait_path, trait_args, ty, ty_args) = if self.eat_kw(Keyword::For) {
            let ty = self.ident("the implementing type")?;
            let ty_args = self.type_args()?;
            (Some(first), first_args, ty, ty_args)
        } else {
            if first.segments.len() != 1 {
                return Err(Diagnostic::new(
                    first.span,
                    "expected a type name, or `impl Trait for Type`",
                ));
            }
            let ty = first.segments.into_iter().next().expect("one segment");
            (None, Vec::new(), ty, first_args)
        };
        self.expect(Punct::LBrace)?;
        let mut items = Vec::new();
        while !self.eat(Punct::RBrace) {
            if !self.at_kw(Keyword::Fn)
                && !self.at_kw(Keyword::Action)
                && !self.at_kw(Keyword::Spec)
            {
                return Err(self.unexpected("`fn`, `action`, `spec fn` or `}`"));
            }
            items.push(self.fn_item()?);
        }
        Ok(ImplItem {
            type_params,
            trait_path,
            trait_args,
            ty,
            ty_args,
            items,
            span: start.to(self.prev_span()),
        })
    }

    fn fn_header(&mut self) -> Result<FnHeader> {
        let is_spec = self.eat_kw(Keyword::Spec);
        let kind = if self.eat_kw(Keyword::Fn) {
            FnKind::Fn
        } else if is_spec {
            return Err(Diagnostic::new(self.span(), "`spec` applies to `fn`, not `action`"));
        } else {
            self.expect_kw(Keyword::Action)?;
            FnKind::Action
        };
        let name = self.ident("a name")?;
        let type_params = self.type_params()?;
        self.expect(Punct::LParen)?;
        let mut self_param = None;
        if self.at(Punct::Amp) && *self.peek_at(1) == Tok::Keyword(Keyword::SelfValue) {
            let amp = self.bump().span;
            let self_span = self.bump().span;
            self_param = Some(SelfParam { mode: SelfMode::Borrow, span: amp.to(self_span) });
            if !self.at(Punct::RParen) {
                self.expect(Punct::Comma)?;
            }
        } else if self.at_kw(Keyword::SelfValue) {
            let span = self.bump().span;
            self_param = Some(SelfParam { mode: SelfMode::Move, span });
            if !self.at(Punct::RParen) {
                self.expect(Punct::Comma)?;
            }
        }
        let params = self.list(Punct::Comma, Punct::RParen, |p| p.param())?;
        if !self.at(Punct::Arrow) {
            return Err(Diagnostic::new(
                self.span(),
                format!(
                    "{} needs a result type: `-> {}`",
                    name.text,
                    if kind == FnKind::Action { "State" } else { "Bool" }
                ),
            ));
        }
        self.bump();
        let ret = self.type_expr()?;
        Ok(FnHeader { is_spec, kind, name, type_params, self_param, params, ret })
    }

    fn fn_item(&mut self) -> Result<FnItem> {
        let start = self.span();
        let h = self.fn_header()?;
        let body = self.block()?;
        Ok(FnItem {
            is_spec: h.is_spec,
            kind: h.kind,
            name: h.name,
            type_params: h.type_params,
            self_param: h.self_param,
            params: h.params,
            ret: h.ret,
            span: start.to(body.span),
            body,
        })
    }

    fn param(&mut self) -> Result<Param> {
        if self.at_kw(Keyword::SelfValue) {
            return Err(Diagnostic::new(self.span(), "`self` is the first parameter or none"));
        }
        let name = self.ident("a parameter")?;
        self.expect(Punct::Colon).map_err(|_| {
            Diagnostic::new(
                self.span(),
                format!("parameter {} needs a type: `{}: Int`", name.text, name.text),
            )
        })?;
        let ty = self.type_expr()?;
        let span = name.span.to(ty.span);
        Ok(Param { name, ty, span })
    }

    fn model_item(&mut self) -> Result<ModelItem> {
        let start = self.expect_kw(Keyword::Model)?;
        let name = self.ident("the model's name")?;
        if matches!(self.peek(), Tok::Ident(s) if s == "extends") {
            return Err(Diagnostic::new(
                self.span(),
                format!(
                    "write `..base;` first inside the model: `model {} {{ ..base; .. }}`",
                    name.text
                ),
            ));
        }
        self.expect(Punct::LBrace)?;
        let base = if self.eat(Punct::DotDot) {
            let base = self.ident("the model to start from")?;
            self.expect(Punct::Semi)?;
            Some(base)
        } else {
            None
        };
        let mut entries = Vec::new();
        while !self.eat(Punct::RBrace) {
            let entry_start = self.span();
            let entry = if self.at(Punct::DotDot) {
                return Err(Diagnostic::new(
                    self.span(),
                    format!("`..base;` comes first: `model {} {{ ..base; .. }}`", name.text),
                ));
            } else if self.eat_kw(Keyword::Type) {
                let ty_path = self.path("a type or trait")?;
                let ty_args = self.type_args()?;
                self.expect(Punct::Eq)?;
                if self.eat(Punct::LBrace) {
                    if ty_path.segments.len() != 1 || !ty_args.is_empty() {
                        return Err(Diagnostic::new(
                            ty_path.span,
                            "only a local abstract type can be given atoms",
                        ));
                    }
                    let ty = ty_path.segments.into_iter().next().expect("one segment");
                    let atoms = self.list(Punct::Comma, Punct::RBrace, |p| p.ident("an atom"))?;
                    let span = entry_start.to(self.expect(Punct::Semi)?);
                    ModelEntry::Atoms { ty, atoms, span }
                } else {
                    let target = self.type_expr()?;
                    let span = entry_start.to(self.expect(Punct::Semi)?);
                    ModelEntry::Type { ty: ty_path, ty_args, target, span }
                }
            } else if self.eat_kw(Keyword::Const) {
                let name = self.ident("a constant")?;
                self.expect(Punct::Eq)?;
                let value = self.expr()?;
                let span = entry_start.to(self.expect(Punct::Semi)?);
                ModelEntry::Const { name, value, span }
            } else if self.eat_kw(Keyword::Spec) {
                self.expect(Punct::Eq)?;
                let spec = self.path("a spec")?;
                let span = entry_start.to(self.expect(Punct::Semi)?);
                ModelEntry::Spec { spec, span }
            } else {
                let key = self.ident("`type`, `const`, a setting such as `init`, or `}`")?;
                self.expect(Punct::Eq)?;
                if key.text == "refines" {
                    self.expect(Punct::LBracket)?;
                    let refinements =
                        self.list(Punct::Comma, Punct::RBracket, |p| p.refinement())?;
                    let span = entry_start.to(self.expect(Punct::Semi)?);
                    ModelEntry::Refines { refinements, span }
                } else {
                    let value = self.expr()?;
                    let span = entry_start.to(self.expect(Punct::Semi)?);
                    ModelEntry::Set { key, value, span }
                }
            };
            entries.push(entry);
        }
        Ok(ModelItem { name, base, entries, span: start.to(self.prev_span()) })
    }

    // Types.

    fn type_expr(&mut self) -> Result<TypeExpr> {
        let span = self.span();
        self.with_depth(span, "type", COST_TYPE, |p| p.type_expr_inner())
    }

    fn type_expr_inner(&mut self) -> Result<TypeExpr> {
        let start = self.span();
        if self.eat_kw(Keyword::Any) {
            let path = self.path("a trait")?;
            let args = self.type_args()?;
            return Ok(TypeExpr {
                span: start.to(self.prev_span()),
                kind: TypeExprKind::AnyTrait(path, args),
            });
        }
        if self.eat_kw(Keyword::Fn) {
            self.expect(Punct::LParen)?;
            let params = self.list(Punct::Comma, Punct::RParen, |p| p.type_expr())?;
            self.expect(Punct::Arrow)?;
            let ret = self.type_expr()?;
            let span = start.to(ret.span);
            return Ok(TypeExpr { kind: TypeExprKind::Fn { params, ret: Box::new(ret) }, span });
        }
        if let Some(range) = self.try_range_type()? {
            return Ok(range);
        }
        if self.eat(Punct::LParen) {
            let mut items = self.list(Punct::Comma, Punct::RParen, |p| p.type_expr())?;
            let span = start.to(self.prev_span());
            return Ok(match items.len() {
                1 => items.pop().expect("one item"),
                0 => return Err(Diagnostic::new(span, "spock has no `()` type")),
                _ => TypeExpr { kind: TypeExprKind::Tuple(items), span },
            });
        }
        let path = self.path("a type")?;
        let mut args = Vec::new();
        if self.eat(Punct::Lt) {
            args = self.list(Punct::Comma, Punct::Gt, |p| p.type_expr())?;
        }
        Ok(TypeExpr { span: start.to(self.prev_span()), kind: TypeExprKind::Path(path, args) })
    }

    /// Whether a `(` at `self.pos` can start a parenthesized range bound like `(N - 1)..=N`.
    fn looks_like_paren_range(&mut self) -> bool {
        if self.pos < self.no_paren_range_before {
            return false;
        }
        let mut depth = 0usize;
        let mut saw_rparen = false;
        for i in self.pos..self.tokens.len() {
            match self.tokens[i].tok {
                Tok::Punct(Punct::LParen) => depth += 1,
                Tok::Punct(Punct::RParen) => {
                    saw_rparen = true;
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        return matches!(
                            self.tokens.get(i + 1).map(|t| &t.tok),
                            Some(Tok::Punct(
                                Punct::DotDot
                                    | Punct::DotDotEq
                                    | Punct::Plus
                                    | Punct::Minus
                                    | Punct::Star
                                    | Punct::Slash
                                    | Punct::Percent
                            ))
                        );
                    }
                }
                Tok::Punct(
                    Punct::Comma
                    | Punct::DotDot
                    | Punct::DotDotEq
                    | Punct::Semi
                    | Punct::LBrace
                    | Punct::RBrace,
                )
                | Tok::Eof => {
                    if !saw_rparen {
                        self.no_paren_range_before = i;
                    }
                    return false;
                }
                _ => {}
            }
        }
        false
    }

    /// `lo..hi` or `lo..=hi` in a type, if that's what comes next.
    fn try_range_type(&mut self) -> Result<Option<TypeExpr>> {
        if !matches!(
            self.peek(),
            Tok::Int(_) | Tok::Ident(_) | Tok::Punct(Punct::Minus | Punct::LParen)
        ) {
            return Ok(None);
        }
        if matches!(self.peek(), Tok::Punct(Punct::LParen)) && !self.looks_like_paren_range() {
            return Ok(None);
        }
        // Only a range type starts with an integer literal or `-`; if we're out of depth budget,
        // surface the nesting error instead of falling through to `expected a type`.
        if matches!(self.peek(), Tok::Int(_) | Tok::Punct(Punct::Minus))
            && self.depth + COST_EXPR > MAX_EXPR_DEPTH
        {
            return Err(self.too_deep(self.span(), "type"));
        }
        let save = self.pos;
        let saved_too_deep = self.too_deep;
        let attempt = (|| {
            let lo = self.binary(SUM_LEVEL, NO_STRUCT).ok()?;
            let inclusive = match self.peek() {
                Tok::Punct(Punct::DotDot) => false,
                Tok::Punct(Punct::DotDotEq) => true,
                _ => return None,
            };
            self.bump();
            let hi = self.binary(SUM_LEVEL, NO_STRUCT).ok()?;
            let span = lo.span.to(hi.span);
            Some(TypeExpr {
                kind: TypeExprKind::Range { lo: Box::new(lo), hi: Box::new(hi), inclusive },
                span,
            })
        })();
        if attempt.is_none() {
            self.pos = save;
            self.too_deep = saved_too_deep;
        }
        Ok(attempt)
    }

    // Blocks and statements.

    fn block(&mut self) -> Result<Block> {
        let start = self.expect(Punct::LBrace)?;
        self.block_rest(start)
    }

    /// A block after its `{`.
    fn block_rest(&mut self, start: Span) -> Result<Block> {
        self.depth += COST_BLOCK;
        let res = self.block_body(start);
        self.depth -= COST_BLOCK;
        res
    }

    fn block_body(&mut self, start: Span) -> Result<Block> {
        let saved_depth = self.depth;
        let res = (|| {
            let mut stmts = Vec::new();
            loop {
                if self.at_kw(Keyword::Let) {
                    if self.depth + COST_PATTERN > MAX_EXPR_DEPTH {
                        return Err(self.too_deep(self.span(), "expression"));
                    }
                    let let_start = self.bump().span;
                    let pattern = self.pattern()?;
                    let ty = if self.eat(Punct::Colon) { Some(self.type_expr()?) } else { None };
                    self.expect(Punct::Eq)?;
                    let value = self.expr()?;
                    let end = self.expect(Punct::Semi)?;
                    stmts.push(Stmt::Let { pattern, ty, value, span: let_start.to(end) });
                    self.depth += COST_STMT;
                } else if self.at_kw(Keyword::Require) {
                    if self.depth + COST_PATTERN > MAX_EXPR_DEPTH {
                        return Err(self.too_deep(self.span(), "expression"));
                    }
                    let req_start = self.bump().span;
                    if self.eat_kw(Keyword::Let) {
                        let pattern = self.pattern()?;
                        self.expect(Punct::Eq)?;
                        let value = self.expr()?;
                        let end = self.expect(Punct::Semi)?;
                        stmts.push(Stmt::RequireLet { pattern, value, span: req_start.to(end) });
                        self.depth += COST_STMT;
                        continue;
                    }
                    let cond = self.expr()?;
                    let end = self.expect(Punct::Semi)?;
                    stmts.push(Stmt::Require { cond, span: req_start.to(end) });
                    self.depth += COST_STMT;
                } else if self.at(Punct::RBrace) {
                    return Err(Diagnostic::new(self.span(), "a block ends with its value"));
                } else {
                    let tail = self.expr()?;
                    if self.at(Punct::Semi) {
                        return Err(Diagnostic::new(
                            self.span(),
                            "only `let` and `require` end with `;`: a block ends with its value",
                        ));
                    }
                    let end = self.expect(Punct::RBrace).map_err(|_| self.unexpected("`}`"))?;
                    return Ok(Block { stmts, tail: Box::new(tail), span: start.to(end) });
                }
            }
        })();
        self.depth = saved_depth;
        res
    }

    // Expressions.

    fn expr(&mut self) -> Result<Expr> {
        self.binary(0, FREE)
    }

    fn expr_restricted(&mut self, r: Restrict) -> Result<Expr> {
        self.binary(0, r)
    }

    /// An expression whose operators are all at `min_level` or tighter.
    fn binary(&mut self, min_level: u8, r: Restrict) -> Result<Expr> {
        let span = self.span();
        self.with_depth(span, "expression", COST_EXPR, |p| p.binary_inner(min_level, r))
    }

    fn binary_inner(&mut self, min_level: u8, r: Restrict) -> Result<Expr> {
        let saved_depth = self.depth;
        let res = (|| {
            let mut lhs = self.prefix(r)?;
            let mut last_level = None;
            while let Some((op, level, assoc, tokens)) = self.infix() {
                if level < min_level {
                    break;
                }
                if self.depth + COST_CHAIN > MAX_EXPR_DEPTH {
                    return Err(self.too_deep(self.span(), "expression"));
                }
                if assoc == Assoc::None && last_level == Some(level) {
                    let what = if level == 4 { "comparisons" } else { "ranges" };
                    return Err(Diagnostic::new(
                        self.span(),
                        format!("{what} don't chain: add parentheses"),
                    ));
                }
                for _ in 0..tokens {
                    self.bump();
                }
                self.depth += COST_CHAIN;
                let next = if assoc == Assoc::Right { level } else { level + 1 };
                let rhs = self.binary(next, r)?;
                let span = lhs.span.to(rhs.span);
                let kind = match op {
                    Infix::Binary(op) => {
                        ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }
                    }
                    Infix::Range { inclusive } => {
                        ExprKind::Range { lo: Box::new(lhs), hi: Box::new(rhs), inclusive }
                    }
                };
                lhs = Expr { kind, span };
                last_level = Some(level);
            }
            Ok(lhs)
        })();
        self.depth = saved_depth;
        res
    }

    /// Only adjacent angle tokens in infix position make a shift. In a type,
    /// e.g. `Set<Set<u8>>`, each `>` remains a separate generic closer.
    fn infix(&self) -> Option<(Infix, u8, Assoc, usize)> {
        let op = match (self.peek(), self.peek_at(1)) {
            (Tok::Punct(Punct::Lt), Tok::Punct(Punct::Lt)) => Some(BinaryOp::Shl),
            (Tok::Punct(Punct::Gt), Tok::Punct(Punct::Gt)) => Some(BinaryOp::Shr),
            _ => None,
        };
        if let Some(op) = op
            && self.span().hi == self.tokens[self.pos + 1].span.lo
        {
            return Some((Infix::Binary(op), SHIFT_LEVEL, Assoc::Left, 2));
        }
        infix(self.peek()).map(|(op, level, assoc)| (op, level, assoc, 1))
    }

    fn negative_bitvec(&self) -> bool {
        self.at(Punct::Minus)
            && matches!(self.peek_at(1), Tok::BitVec(_) | Tok::Float(_))
            && self.span().hi == self.tokens[self.pos + 1].span.lo
    }

    fn prefix(&mut self, r: Restrict) -> Result<Expr> {
        if self.negative_bitvec() {
            return self.postfix(r);
        }
        let op = match self.peek() {
            Tok::Punct(Punct::Bang) => UnaryOp::Not,
            Tok::Punct(Punct::Minus) => UnaryOp::Neg,
            _ => return self.postfix(r),
        };
        let start = self.bump().span;
        if op == UnaryOp::Neg && matches!(self.peek(), Tok::Int(n) if *n == I64_MIN_MAG) {
            let end = self.bump().span;
            return Ok(Expr { kind: ExprKind::Int(i64::MIN), span: start.to(end) });
        }
        self.with_depth(start, "expression", COST_PREFIX, |p| {
            let operand = p.binary_inner(PREFIX_LEVEL, r)?;
            Ok(Expr {
                span: start.to(operand.span),
                kind: ExprKind::Unary { op, operand: Box::new(operand) },
            })
        })
    }

    fn postfix(&mut self, r: Restrict) -> Result<Expr> {
        let saved_depth = self.depth;
        let res = (|| {
            let mut expr = self.primary(r)?;
            while self.at(Punct::Dot)
                || self.at(Punct::LBracket)
                || self.at(Punct::LParen)
                || self.at(Punct::Question)
            {
                if self.depth + COST_EXPR > MAX_EXPR_DEPTH {
                    return Err(self.too_deep(self.span(), "expression"));
                }
                self.depth += COST_EXPR;
                expr = self.postfix_step(expr, r)?;
            }
            Ok(expr)
        })();
        self.depth = saved_depth;
        res
    }

    fn postfix_step(&mut self, expr: Expr, r: Restrict) -> Result<Expr> {
        let start = expr.span;
        if self.eat(Punct::Dot) {
            if let Tok::Int(index) = self.peek().clone() {
                let index_span = self.bump().span;
                let index = fit_u32(index, index_span)?;
                let kind = ExprKind::Component { base: Box::new(expr), index, index_span };
                return Ok(Expr { kind, span: start.to(index_span) });
            }
            if let Tok::Float(raw) = self.peek().clone()
                && let Some((first, first_span, second, second_span)) =
                    split_tuple_pair(&raw, self.span())
            {
                self.bump();
                let inner = Expr {
                    kind: ExprKind::Component {
                        base: Box::new(expr),
                        index: first,
                        index_span: first_span,
                    },
                    span: start.to(first_span),
                };
                return Ok(Expr {
                    kind: ExprKind::Component {
                        base: Box::new(inner),
                        index: second,
                        index_span: second_span,
                    },
                    span: start.to(second_span),
                });
            }
            if self.eat(Punct::Hash) {
                let h = self.prev_span();
                let ident = self.ident("a ghost field")?;
                let field = Ident { text: format!("#{}", ident.text), span: h.to(ident.span) };
                let span = start.to(field.span);
                return Ok(Expr { kind: ExprKind::Field { base: Box::new(expr), field }, span });
            }
            let name = match self.peek() {
                Tok::Keyword(Keyword::Any) => {
                    let span = self.bump().span;
                    Ident { text: "any".to_owned(), span }
                }
                Tok::Keyword(Keyword::All) => {
                    let span = self.bump().span;
                    Ident { text: "all".to_owned(), span }
                }
                _ => self.ident("a field or a method")?,
            };
            if self.eat(Punct::LParen) {
                let args = self.args()?;
                let kind = ExprKind::Method { receiver: Box::new(expr), method: name, args };
                return Ok(Expr { kind, span: start.to(self.prev_span()) });
            }
            let span = start.to(name.span);
            return Ok(Expr { kind: ExprKind::Field { base: Box::new(expr), field: name }, span });
        }
        if self.eat(Punct::LBracket) {
            let index = self.expr()?;
            let end = self.expect(Punct::RBracket)?;
            return Ok(Expr {
                kind: ExprKind::Index { base: Box::new(expr), index: Box::new(index) },
                span: start.to(end),
            });
        }
        if self.eat(Punct::Question) {
            return Ok(Expr {
                kind: ExprKind::Try(Box::new(expr)),
                span: start.to(self.prev_span()),
            });
        }
        self.bump();
        let args = self.args()?;
        // Contextual: `within(x)` is still an ordinary call, including in `if within(x) { .. }`.
        if !r.no_struct
            && self.at(Punct::LBrace)
            && matches!(&expr.kind, ExprKind::Path(p) if p.segments.len() == 1 && p.last().text == "within")
        {
            let [Arg { name: None, value }] = args.as_slice() else {
                return Err(Diagnostic::new(
                    start.to(self.prev_span()),
                    "within(k) takes one step bound",
                ));
            };
            let changes = match value.kind {
                ExprKind::Int(n) => u32::try_from(n).ok(),
                _ => None,
            }
            .ok_or_else(|| {
                Diagnostic::new(
                    value.span,
                    "within(k) needs an integer literal from 0 to 4294967295",
                )
            })?;
            let body = self.block()?;
            return Ok(Expr {
                span: start.to(body.span),
                kind: ExprKind::Within { changes, body },
            });
        }
        Ok(Expr {
            kind: ExprKind::Call { callee: Box::new(expr), args },
            span: start.to(self.prev_span()),
        })
    }

    /// Call arguments after `(`: `e` or `name: e`.
    fn args(&mut self) -> Result<Vec<Arg>> {
        self.list(Punct::Comma, Punct::RParen, |p| {
            let named =
                matches!(p.peek(), Tok::Ident(_)) && *p.peek_at(1) == Tok::Punct(Punct::Colon);
            let name = if named {
                let name = p.ident("an argument name")?;
                p.bump();
                Some(name)
            } else {
                None
            };
            Ok(Arg { name, value: p.expr()? })
        })
    }

    /// A path and its new value: `f.g[k] = v`.
    fn change(&mut self) -> Result<Change> {
        let start = self.span();
        let path = self.path_steps()?;
        self.expect(Punct::Eq).map_err(|_| self.unexpected("`=` and the new value"))?;
        let value = self.expr()?;
        Ok(Change { span: start.to(value.span), path, value })
    }

    /// A field, then fields, components and indexes: `procs[p].pc`, `last.1`, `#history`.
    fn path_steps(&mut self) -> Result<Vec<PathStep>> {
        let mut path = vec![PathStep::Field(self.field_name("a field of the state")?)];
        loop {
            if self.eat(Punct::Dot) {
                match self.peek().clone() {
                    Tok::Int(i) => {
                        let span = self.bump().span;
                        path.push(PathStep::Component(fit_u32(i, span)?, span));
                    }
                    Tok::Float(raw) if split_tuple_pair(&raw, self.span()).is_some() => {
                        let span = self.bump().span;
                        let (a, sa, b, sb) = split_tuple_pair(&raw, span).unwrap();
                        path.push(PathStep::Component(a, sa));
                        path.push(PathStep::Component(b, sb));
                    }
                    _ => path.push(PathStep::Field(self.field_name("a field")?)),
                }
            } else if self.eat(Punct::LBracket) {
                path.push(PathStep::Index(self.expr()?));
                self.expect(Punct::RBracket)?;
            } else {
                return Ok(path);
            }
        }
    }

    fn primary(&mut self, r: Restrict) -> Result<Expr> {
        let start = self.span();
        let expr = |kind, end: Span| Expr { kind, span: start.to(end) };
        match self.peek().clone() {
            Tok::Int(n) => {
                let span = self.bump().span;
                Ok(expr(ExprKind::Int(fit_i64(n, span)?), span))
            }
            Tok::BitVec(raw) => Ok(expr(ExprKind::BitVec(raw), self.bump().span)),
            Tok::Float(raw) => Ok(expr(ExprKind::Float(raw), self.bump().span)),
            Tok::Char(ch) => Ok(expr(ExprKind::Char(ch), self.bump().span)),
            Tok::Str(s) => Ok(expr(ExprKind::Str(s), self.bump().span)),
            Tok::Punct(Punct::Minus) if self.negative_bitvec() => {
                self.bump();
                match self.bump() {
                    Token { tok: Tok::BitVec(raw), span } => {
                        Ok(expr(ExprKind::BitVec(format!("-{raw}")), span))
                    }
                    Token { tok: Tok::Float(raw), span } => {
                        Ok(expr(ExprKind::Float(format!("-{raw}")), span))
                    }
                    _ => unreachable!("a fixed-width or float literal follows the minus"),
                }
            }
            Tok::Keyword(Keyword::True) => Ok(expr(ExprKind::Bool(true), self.bump().span)),
            Tok::Keyword(Keyword::False) => Ok(expr(ExprKind::Bool(false), self.bump().span)),
            Tok::Keyword(Keyword::SelfValue) => Ok(expr(ExprKind::SelfValue, self.bump().span)),
            Tok::Punct(Punct::Underscore) => Ok(expr(ExprKind::Hole, self.bump().span)),
            Tok::Ident(ref name)
                if name == "random"
                    && matches!(self.peek_at(1), Tok::Ident(_))
                    && *self.peek_at(2) == Tok::Keyword(Keyword::In) =>
            {
                self.bump();
                self.random(start)
            }
            Tok::Ident(_) => {
                let path = self.path("a name")?;
                if self.at(Punct::ColonColon) && *self.peek_at(1) == Tok::Punct(Punct::Lt) {
                    self.bump(); // `::`
                    let type_args = self.type_args()?;
                    if self.eat(Punct::ColonColon) {
                        let member = self.ident("a member after `::`")?;
                        let span = path.span.to(member.span);
                        return Ok(Expr {
                            span,
                            kind: ExprKind::GenericPath { path, type_args, member: Some(member) },
                        });
                    }
                    if self.at(Punct::LBrace) && !r.no_struct {
                        self.bump();
                        return self.struct_literal(path, type_args);
                    }
                    let span = path.span.to(self.prev_span());
                    return Ok(Expr {
                        span,
                        kind: ExprKind::GenericPath { path, type_args, member: None },
                    });
                }
                if self.at(Punct::LBrace) && !r.no_struct {
                    self.bump();
                    return self.struct_literal(path, Vec::new());
                }
                Ok(Expr { span: path.span, kind: ExprKind::Path(path) })
            }
            Tok::Punct(Punct::LParen) => {
                self.bump();
                if self.at(Punct::RParen) {
                    return Err(Diagnostic::new(start.to(self.span()), "spock has no `()` value"));
                }
                let mut first = self.expr()?;
                if self.eat(Punct::RParen) {
                    first.span = start.to(self.prev_span());
                    return Ok(first);
                }
                self.expect(Punct::Comma).map_err(|_| self.unexpected("`,` or `)`"))?;
                let mut items = vec![first];
                items.extend(self.list(Punct::Comma, Punct::RParen, |p| p.expr())?);
                Ok(expr(ExprKind::Tuple(items), self.prev_span()))
            }
            Tok::Punct(Punct::LBracket) => {
                self.bump();
                let items = self.list(Punct::Comma, Punct::RBracket, |p| p.expr())?;
                Ok(expr(ExprKind::Seq(items), self.prev_span()))
            }
            Tok::Punct(Punct::LBrace) => {
                self.bump();
                self.braces(start)
            }
            Tok::Punct(Punct::Pipe) => self.closure(),
            Tok::Punct(Punct::OrOr) => self.empty_closure(),
            Tok::Keyword(Keyword::Fn) => self.fn_closure(),
            Tok::Keyword(Keyword::If) => self.if_expr(),
            Tok::Keyword(Keyword::Match) => self.match_expr(),
            Tok::Keyword(Keyword::All) => {
                self.bump();
                self.quant(Quant::All, start)
            }
            Tok::Keyword(Keyword::Choose) => {
                self.bump();
                self.quant(Quant::Choose, start)
            }
            Tok::Keyword(Keyword::Exists) => {
                self.bump();
                self.quant(Quant::Exists, start)
            }
            Tok::Keyword(Keyword::Any) => {
                self.bump();
                self.any(start)
            }
            _ => Err(self.unexpected("an expression")),
        }
    }

    /// An arm's or a branch's body: a block if it starts with `{`, else an expression.
    /// A match arm's body. Braces there start a block, as in Rust, so a set or a map needs
    /// parentheses, and when braces that don't make a block would make one, the error says so.
    fn branch(&mut self) -> Result<Expr> {
        if !self.at(Punct::LBrace) {
            return self.expr();
        }
        let save = self.pos;
        let error = match self.block() {
            Ok(block) => return Ok(Expr { span: block.span, kind: ExprKind::Block(block) }),
            Err(error) => error,
        };
        self.pos = save;
        let start = self.bump().span;
        match self.braces(start) {
            Ok(Expr { kind: ExprKind::Block(_), .. }) | Err(_) => Err(error),
            Ok(value) => Err(Diagnostic::new(
                value.span,
                "after `=>`, braces start a block, so a set or a map here needs parentheses: \
                 `({ .. })`",
            )),
        }
    }

    /// After `{` in an expression: a block, a set, a map or a comprehension.
    fn braces(&mut self, start: Span) -> Result<Expr> {
        let expr = |kind, end: Span| Expr { kind, span: start.to(end) };
        if self.at_kw(Keyword::Let) || self.at_kw(Keyword::Require) {
            let block = self.block_rest(start)?;
            return Ok(Expr { span: block.span, kind: ExprKind::Block(block) });
        }
        if self.eat(Punct::RBrace) {
            return Ok(expr(ExprKind::Set(Vec::new()), self.prev_span()));
        }
        self.with_depth(start, "expression", COST_LIST, |p| p.braces_body(start))
    }

    fn braces_body(&mut self, start: Span) -> Result<Expr> {
        let expr = |kind, end: Span| Expr { kind, span: start.to(end) };
        let first = self.expr()?;
        if self.eat(Punct::Arrow) {
            let value = self.expr()?;
            if self.eat_kw(Keyword::For) {
                let binders = self.binders()?;
                let end = self.expect(Punct::RBrace)?;
                return Ok(expr(
                    ExprKind::MapOf { key: Box::new(first), value: Box::new(value), binders },
                    end,
                ));
            }
            let mut pairs = vec![(first, value)];
            if self.eat(Punct::Comma) {
                pairs.extend(self.list(Punct::Comma, Punct::RBrace, |p| {
                    let key = p.expr()?;
                    p.expect(Punct::Arrow)?;
                    Ok((key, p.expr()?))
                })?);
            } else {
                self.expect(Punct::RBrace).map_err(|_| self.unexpected("`,`, `for` or `}`"))?;
            }
            return Ok(expr(ExprKind::Map(pairs), self.prev_span()));
        }
        if self.eat_kw(Keyword::For) {
            let binders = self.binders()?;
            let filter = if self.eat_kw(Keyword::If) { Some(Box::new(self.expr()?)) } else { None };
            let end = self.expect(Punct::RBrace)?;
            return Ok(expr(ExprKind::SetOf { value: Box::new(first), binders, filter }, end));
        }
        let mut items = vec![first];
        if self.eat(Punct::Comma) {
            items.extend(self.list(Punct::Comma, Punct::RBrace, |p| p.expr())?);
        } else {
            self.expect(Punct::RBrace).map_err(|_| self.unexpected("`,`, `->`, `for` or `}`"))?;
        }
        Ok(expr(ExprKind::Set(items), self.prev_span()))
    }

    /// After `Path {`: `S { f: e, g }`, or `S { ..base, f: e }`, which is `base` with those
    /// fields.
    fn struct_literal(&mut self, path: Path, type_args: Vec<TypeExpr>) -> Result<Expr> {
        let mut fields = Vec::new();
        let mut base = None;
        if self.eat(Punct::DotDot) {
            base = Some(Box::new(self.expr()?));
            if !self.eat(Punct::Comma) {
                self.expect(Punct::RBrace)
                    .map_err(|_| self.unexpected("`,` or `}` after `..base`"))?;
                let span = path.span.to(self.prev_span());
                return Ok(Expr { kind: ExprKind::Struct { path, type_args, fields, base }, span });
            }
        }
        while !self.eat(Punct::RBrace) {
            if self.at(Punct::DotDot) {
                return Err(Diagnostic::new(
                    self.span(),
                    "`..base` comes first: `S { ..base, f: e }`",
                ));
            }
            let name = self.field_name("a field")?;
            let value = if self.eat(Punct::Colon) { Some(self.expr()?) } else { None };
            fields.push((name, value));
            if !self.eat(Punct::Comma) {
                self.expect(Punct::RBrace).map_err(|_| self.unexpected("`,` or `}`"))?;
                break;
            }
        }
        let span = path.span.to(self.prev_span());
        Ok(Expr { kind: ExprKind::Struct { path, type_args, fields, base }, span })
    }

    fn closure_param(&mut self) -> Result<ClosureParam> {
        let pattern = self.pattern_one()?;
        if self.eat(Punct::Colon) {
            let ty = self.type_expr()?;
            let span = pattern.span.to(ty.span);
            Ok(ClosureParam { pattern, ty: Some(ty), span })
        } else {
            let span = pattern.span;
            Ok(ClosureParam { pattern, ty: None, span })
        }
    }

    fn closure(&mut self) -> Result<Expr> {
        let start = self.expect(Punct::Pipe)?;
        let params = self.list(Punct::Comma, Punct::Pipe, |p| p.closure_param())?;
        let body = self.expr()?;
        Ok(Expr {
            span: start.to(body.span),
            kind: ExprKind::Closure {
                style: ClosureStyle::Pipe,
                params,
                ret: None,
                body: Box::new(body),
            },
        })
    }

    fn empty_closure(&mut self) -> Result<Expr> {
        let start = self.expect(Punct::OrOr)?;
        let body = self.expr()?;
        Ok(Expr {
            span: start.to(body.span),
            kind: ExprKind::Closure {
                style: ClosureStyle::Pipe,
                params: Vec::new(),
                ret: None,
                body: Box::new(body),
            },
        })
    }

    /// `fn(x, y: Int) -> Int { ... }` anonymous function expression.
    fn fn_closure(&mut self) -> Result<Expr> {
        let start = self.expect_kw(Keyword::Fn)?;
        self.expect(Punct::LParen)?;
        let params = self.list(Punct::Comma, Punct::RParen, |p| p.closure_param())?;
        let ret = if self.eat(Punct::Arrow) { Some(self.type_expr()?) } else { None };
        let block = self.block()?;
        let end = block.span;
        Ok(Expr {
            span: start.to(end),
            kind: ExprKind::Closure {
                style: ClosureStyle::Fn,
                params,
                ret,
                body: Box::new(Expr { kind: ExprKind::Block(block), span: end }),
            },
        })
    }

    fn if_expr(&mut self) -> Result<Expr> {
        let saved_depth = self.depth;
        let res = (|| {
            let mut branches = Vec::new();
            let mut acc: Option<Expr> = None;
            loop {
                if !branches.is_empty() {
                    if self.depth + COST_ELIF > MAX_EXPR_DEPTH {
                        return Err(self.too_deep(self.span(), "expression"));
                    }
                    self.depth += COST_ELIF;
                }
                let start = self.expect_kw(Keyword::If)?;
                let cond = self.expr_restricted(NO_STRUCT)?;
                let then = self.block()?;
                branches.push((start, cond, then));
                if !self.eat_kw(Keyword::Else) {
                    break;
                }
                if !self.at_kw(Keyword::If) {
                    let block = self.block()?;
                    acc = Some(Expr { span: block.span, kind: ExprKind::Block(block) });
                    break;
                }
            }
            for (start, cond, then) in branches.into_iter().rev() {
                let end = acc.as_ref().map_or(then.span, |e| e.span);
                acc = Some(Expr {
                    kind: ExprKind::If { cond: Box::new(cond), then, otherwise: acc.map(Box::new) },
                    span: start.to(end),
                });
            }
            Ok(acc.expect("at least one if branch"))
        })();
        self.depth = saved_depth;
        res
    }

    fn match_expr(&mut self) -> Result<Expr> {
        let start = self.expect_kw(Keyword::Match)?;
        let scrutinee = self.expr_restricted(NO_STRUCT)?;
        self.expect(Punct::LBrace)?;
        let arms = self.with_depth(start, "expression", COST_BLOCK, |p| {
            let mut arms = Vec::new();
            while !p.eat(Punct::RBrace) {
                let pattern = p.pattern()?;
                let guard = if p.eat_kw(Keyword::If) { Some(p.expr()?) } else { None };
                p.expect(Punct::FatArrow)?;
                let block_body = p.at(Punct::LBrace);
                let body = p.branch()?;
                let span = pattern.span.to(body.span);
                arms.push(Arm { pattern, guard, body, span });
                if !p.eat(Punct::Comma) && !block_body && !p.at(Punct::RBrace) {
                    return Err(p.unexpected("`,` or `}`"));
                }
            }
            Ok(arms)
        })?;
        Ok(Expr {
            kind: ExprKind::Match { scrutinee: Box::new(scrutinee), arms },
            span: start.to(self.prev_span()),
        })
    }

    fn random(&mut self, start: Span) -> Result<Expr> {
        let name = self.ident("a random draw binder")?;
        self.expect_kw(Keyword::In)?;
        let set = Box::new(self.binary(DOMAIN_LEVEL, NO_STRUCT)?);
        let outcome = self.block()?;
        Ok(Expr { span: start.to(outcome.span), kind: ExprKind::Random { name, set, outcome } })
    }

    /// After `any`: `any { a, b }`, `any binders { a, b }` or `any binders { ..; step }`.
    fn any(&mut self, start: Span) -> Result<Expr> {
        let binders = if self.at(Punct::LBrace) { Vec::new() } else { self.binders()? };
        let open = self.expect(Punct::LBrace)?;
        let body = if binders.is_empty() {
            AnyBody::Arms(self.any_arms(start)?)
        } else {
            self.with_depth(open, "expression", COST_BLOCK, |p| p.bound_any_body(open))?
        };
        Ok(Expr { kind: ExprKind::Any { binders, body }, span: start.to(self.prev_span()) })
    }

    /// After `any {`: at least one arm.
    fn any_arms(&mut self, start: Span) -> Result<Vec<Expr>> {
        let arms = self.list(Punct::Comma, Punct::RBrace, |p| p.branch())?;
        if arms.is_empty() {
            return Err(Diagnostic::new(start.to(self.prev_span()), "`any { }` needs a branch"));
        }
        Ok(arms)
    }

    /// After `any binders {`: a block, which a single step is too, or arms separated by
    /// commas. A `{` first starts a block arm, as after `=>`.
    fn bound_any_body(&mut self, open: Span) -> Result<AnyBody> {
        if self.at_kw(Keyword::Let) || self.at_kw(Keyword::Require) || self.at(Punct::RBrace) {
            return Ok(AnyBody::Block(self.block_rest(open)?));
        }
        let first = self.branch()?;
        if self.eat(Punct::RBrace) {
            let span = open.to(self.prev_span());
            return Ok(AnyBody::Block(Block { stmts: Vec::new(), tail: Box::new(first), span }));
        }
        if self.at(Punct::Semi) {
            return Err(Diagnostic::new(
                self.span(),
                "only `let` and `require` end with `;`: a block ends with its value",
            ));
        }
        self.expect(Punct::Comma).map_err(|_| self.unexpected("`,` or `}`"))?;
        let mut arms = vec![first];
        arms.extend(self.list(Punct::Comma, Punct::RBrace, |p| p.branch())?);
        Ok(AnyBody::Arms(arms))
    }

    fn quant(&mut self, quant: Quant, start: Span) -> Result<Expr> {
        let binders = self.binders()?;
        if quant == Quant::Choose && binders.len() != 1 {
            return Err(Diagnostic::new(start, "`choose` takes one binder"));
        }
        let body = self.block()?;
        Ok(Expr { span: start.to(body.span), kind: ExprKind::Quant { quant, binders, body } })
    }

    fn binders(&mut self) -> Result<Vec<Binder>> {
        let mut binders = vec![self.binder()?];
        while self.eat(Punct::Comma) {
            binders.push(self.binder()?);
        }
        Ok(binders)
    }

    fn binder(&mut self) -> Result<Binder> {
        let pattern = self.pattern_one()?;
        let domain = if self.eat_kw(Keyword::In) {
            Domain::In(self.binary(DOMAIN_LEVEL, NO_STRUCT)?)
        } else if self.eat(Punct::Colon) {
            Domain::Type(self.type_expr()?)
        } else {
            return Err(self.unexpected("`in` and a set, or `:` and a type"));
        };
        let end = match &domain {
            Domain::In(e) => e.span,
            Domain::Type(t) => t.span,
        };
        Ok(Binder { span: pattern.span.to(end), pattern, domain })
    }

    // Patterns.

    /// A pattern, with alternatives: `A | B`.
    fn pattern(&mut self) -> Result<Pattern> {
        let span = self.span();
        self.with_depth(span, "pattern", COST_PATTERN, |p| p.pattern_inner())
    }

    fn pattern_inner(&mut self) -> Result<Pattern> {
        let first = self.pattern_one()?;
        if !self.at(Punct::Pipe) {
            return Ok(first);
        }
        let mut alternatives = vec![first];
        while self.eat(Punct::Pipe) {
            alternatives.push(self.pattern_one()?);
        }
        let span = alternatives[0].span.to(alternatives.last().expect("two").span);
        Ok(Pattern { kind: PatternKind::Or(alternatives), span })
    }

    fn pattern_one(&mut self) -> Result<Pattern> {
        let start = self.span();
        let pattern = |kind, end: Span| Pattern { kind, span: start.to(end) };
        match self.peek().clone() {
            Tok::Punct(Punct::Underscore) => Ok(pattern(PatternKind::Wild, self.bump().span)),
            Tok::Int(n) => {
                let span = self.bump().span;
                Ok(pattern(PatternKind::Int(fit_i64(n, span)?), span))
            }
            Tok::BitVec(raw) => Ok(pattern(PatternKind::BitVec(raw), self.bump().span)),
            Tok::Float(raw) => Ok(pattern(PatternKind::Float(raw), self.bump().span)),
            Tok::Char(ch) => Ok(pattern(PatternKind::Char(ch), self.bump().span)),
            Tok::Str(s) => Ok(pattern(PatternKind::Str(s), self.bump().span)),
            Tok::Punct(Punct::Minus) => {
                self.bump();
                match self.peek().clone() {
                    Tok::BitVec(raw) => {
                        Ok(pattern(PatternKind::BitVec(format!("-{raw}")), self.bump().span))
                    }
                    Tok::Float(raw) => {
                        Ok(pattern(PatternKind::Float(format!("-{raw}")), self.bump().span))
                    }
                    Tok::Int(n) => {
                        let span = self.bump().span;
                        let value = if n == I64_MIN_MAG { i64::MIN } else { -fit_i64(n, span)? };
                        Ok(pattern(PatternKind::Int(value), span))
                    }
                    _ => Err(self.unexpected("a number")),
                }
            }
            Tok::Keyword(Keyword::True) => Ok(pattern(PatternKind::Bool(true), self.bump().span)),
            Tok::Keyword(Keyword::False) => Ok(pattern(PatternKind::Bool(false), self.bump().span)),
            Tok::Punct(Punct::LParen) => {
                self.bump();
                let mut items = self.list(Punct::Comma, Punct::RParen, |p| p.pattern())?;
                if items.len() == 1 {
                    return Ok(items.pop().expect("one"));
                }
                Ok(pattern(PatternKind::Tuple(items), self.prev_span()))
            }
            Tok::Ident(_) => {
                let path = self.path("a pattern")?;
                if self.eat(Punct::LParen) {
                    let items = self.list(Punct::Comma, Punct::RParen, |p| p.pattern())?;
                    return Ok(pattern(PatternKind::Positional(path, items), self.prev_span()));
                }
                if self.eat(Punct::LBrace) {
                    let mut fields = Vec::new();
                    let mut rest = false;
                    while !self.eat(Punct::RBrace) {
                        if self.eat(Punct::DotDot) {
                            rest = true;
                            self.expect(Punct::RBrace)?;
                            break;
                        }
                        let name = self.field_name("a field")?;
                        let sub = if self.eat(Punct::Colon) { Some(self.pattern()?) } else { None };
                        fields.push((name, sub));
                        if !self.eat(Punct::Comma) {
                            self.expect(Punct::RBrace)
                                .map_err(|_| self.unexpected("`,` or `}`"))?;
                            break;
                        }
                    }
                    return Ok(pattern(
                        PatternKind::Named { path, fields, rest },
                        self.prev_span(),
                    ));
                }
                Ok(Pattern { span: path.span, kind: PatternKind::Path(path) })
            }
            _ => Err(self.unexpected("a pattern")),
        }
    }
}

#[inline(always)]
fn grow_stack<R>(f: impl FnOnce() -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    {
        stacker::maybe_grow(128 * 1024, 2 * 1024 * 1024, f)
    }
    #[cfg(target_arch = "wasm32")]
    {
        f()
    }
}

/// The magnitude of `i64::MIN` (`9223372036854775808`), valid only right after unary `-`.
const I64_MIN_MAG: u64 = 1u64 << 63;

fn fit_i64(n: u64, span: Span) -> Result<i64> {
    i64::try_from(n).map_err(|_| Diagnostic::new(span, "this integer doesn't fit in 64 bits"))
}

fn fit_u32(n: u64, span: Span) -> Result<u32> {
    u32::try_from(n).map_err(|_| Diagnostic::new(span, "this tuple index is too large"))
}

/// Splits a lexer `Tok::Float` like `0.1` into two tuple indices `(0, span0, 1, span1)` so
/// nested tuple accesses `t.0.1` parse identically to Rust.
fn split_tuple_pair(raw: &str, span: Span) -> Option<(u32, Span, u32, Span)> {
    let (a, b) = raw.split_once('.')?;
    if a.is_empty()
        || b.is_empty()
        || !a.bytes().all(|c| c.is_ascii_digit())
        || !b.bytes().all(|c| c.is_ascii_digit())
    {
        return None;
    }
    let first: u32 = a.parse().ok()?;
    let second: u32 = b.parse().ok()?;
    let dot = span.lo as usize + a.len();
    Some((first, Span::new(span.lo as usize, dot), second, Span::new(dot + 1, span.hi as usize)))
}
