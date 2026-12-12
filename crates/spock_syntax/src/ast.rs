//! The syntax tree of a `.spock` file, as written: names are unresolved and nothing is typed.
//! `spock_types` resolves and checks it, and lowers it to `spock_ir`.

use crate::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ident {
    pub text: String,
    pub span: Span,
}

/// `a`, `State::init`, `Pc::Read`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub segments: Vec<Ident>,
    pub span: Span,
}

impl Path {
    pub fn last(&self) -> &Ident {
        self.segments.last().expect("a path has a segment")
    }

    /// The path as written: `Pc::Read`.
    pub fn text(&self) -> String {
        self.segments.iter().map(|s| s.text.as_str()).collect::<Vec<_>>().join("::")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Use(UseItem),
    Const(ConstItem),
    Type(TypeItem),
    Struct(StructItem),
    Trait(TraitItem),
    Impl(ImplItem),
    Fn(FnItem),
    Spec(SpecItem),
    Model(ModelItem),
}

impl Item {
    pub fn span(&self) -> Span {
        match self {
            Item::Use(i) => i.span,
            Item::Const(i) => i.span,
            Item::Type(i) => i.span,
            Item::Struct(i) => i.span,
            Item::Trait(i) => i.span,
            Item::Impl(i) => i.span,
            Item::Fn(i) => i.span,
            Item::Spec(i) => i.span,
            Item::Model(i) => i.span,
        }
    }
}

/// `use consensus { type Value = Value; }` or `use lib/paxos as small { const N = 1; }`: the
/// What items a `use` brings into scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UseImports {
    /// `use base::net;` or `use base::net::Rpc;` (resolved at load time to either a module
    /// `base/net.spock` or an item `Rpc` from `base/net.spock`).
    Path,
    /// `use base::net::*;` — imports every top-level item from `base/net.spock`.
    Glob,
    /// `use base::net::{Rpc, GoodRpc as G};` — imports only the named items.
    List(Vec<UseSelect>),
}

/// One item in a selective import list: `Rpc` or `GoodRpc as G`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseSelect {
    pub name: Ident,
    pub alias: Option<Ident>,
    pub span: Span,
}

impl UseSelect {
    pub fn local_name(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.name)
    }
}

/// `use base::net;`, `use base::net::Rpc;`, `use base::net::{Rpc, GoodRpc};`, `use base::net::*;`,
/// or `use voting { type Value = Value; }`: brings another file or selected items under the source
/// root into scope (RFD0020).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UseItem {
    /// The `::`-separated path from the root, without `.spock`.
    pub module: ModulePath,
    /// `as small`, if written on a single-path `use`.
    pub alias: Option<Ident>,
    /// What items this `use` brings into scope.
    pub imports: UseImports,
    pub givens: Vec<Given>,
    pub span: Span,
}

impl UseItem {
    /// The local name bound by a single-path `use`: the alias, or the last segment
    /// (`a` for `use lib::a;`, `Rpc` for `use base::net::Rpc;`).
    pub fn name(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.module.file)
    }
}

/// `consensus` or `lib::paxos`: identifiers separated by `::`, naming `lib/paxos.spock` under
/// the source root (or an item inside its parent module). The grammar has no way to write `..`
/// or a leading `/` or `::`, so a module path never leaves the root lexically (RFD0020).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModulePath {
    /// The leading segments, outermost first: `lib` of `lib::paxos`.
    pub dirs: Vec<Ident>,
    /// The last segment: `paxos` of `lib::paxos`.
    pub file: Ident,
    pub span: Span,
}

impl ModulePath {
    /// The segments, outermost first, the last segment last.
    pub fn segments(&self) -> impl Iterator<Item = &Ident> {
        self.dirs.iter().chain(std::iter::once(&self.file))
    }

    /// The path without its last segment (`base::net` for `base::net::Rpc`), if it has at least
    /// two segments.
    pub fn parent(&self) -> Option<ModulePath> {
        let mut dirs = self.dirs.clone();
        let file = dirs.pop()?;
        let span = dirs.first().map_or(file.span, |first| first.span.to(file.span));
        Some(ModulePath { dirs, file, span })
    }

    /// The path as written: `lib::paxos`.
    pub fn text(&self) -> String {
        self.segments().map(|s| s.text.as_str()).collect::<Vec<_>>().join("::")
    }

    /// The relative filesystem stem: `lib/paxos`.
    pub fn file_stem(&self) -> String {
        self.segments().map(|s| s.text.as_str()).collect::<Vec<_>>().join("/")
    }
}

/// What a `use` gives the used file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Given {
    /// `type Value = Value;`.
    Type { name: Ident, ty: TypeExpr, span: Span },
    /// `const N = N + 1;`.
    Const { name: Ident, value: Expr, span: Span },
}

/// `spec main { init = State::init; next = State::next; fairness = [..]; }`: behaviors that
/// a model can check, or refine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecItem {
    pub name: Ident,
    /// [`ModelEntry::Set`]s of `init`, `next` and `fairness`.
    pub entries: Vec<ModelEntry>,
    pub span: Span,
}

/// `const N: Int;` or `const LAST: Int = N - 1;`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstItem {
    pub name: Ident,
    pub ty: TypeExpr,
    pub value: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeItem {
    pub name: Ident,
    pub type_params: Vec<Ident>,
    pub def: TypeDef,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeDef {
    /// `type Proc;`: atoms the model gives.
    Atoms,
    /// `type Pc = | Read | Write { x: Int } | Done(Int)`.
    Variant(Vec<CtorDecl>),
    /// `type Node = 0..N;`.
    Alias(TypeExpr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtorDecl {
    pub name: Ident,
    pub payload: Payload,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Payload {
    None,
    /// `Some(Int)`.
    Positional(Vec<TypeExpr>),
    /// `Prepared { rm: RM }`.
    Named(Vec<FieldDecl>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructItem {
    pub name: Ident,
    pub type_params: Vec<Ident>,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// `trait Net<Node, Msg> { action init() -> Self; action send(self, m: Msg) -> (Self, Sent); }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitItem {
    pub name: Ident,
    pub type_params: Vec<Ident>,
    pub items: Vec<TraitMethod>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraitMethod {
    pub is_spec: bool,
    pub kind: FnKind,
    pub name: Ident,
    pub self_param: Option<SelfParam>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelfMode {
    /// `self`: consumes/moves the receiver (linear on `any Trait` values).
    Move,
    /// `&self`: read-only borrow (does not consume `any Trait` values).
    Borrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelfParam {
    pub mode: SelfMode,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImplItem {
    pub type_params: Vec<Ident>,
    /// `impl<T> Trait<T> for Type<T> { .. }`, if implementing a trait.
    pub trait_path: Option<Path>,
    pub trait_args: Vec<TypeExpr>,
    pub ty: Ident,
    pub ty_args: Vec<TypeExpr>,
    pub items: Vec<FnItem>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnKind {
    Fn,
    Action,
}

/// Whether a closure was written with canonical `fn(...) { ... }` syntax or legacy `|...|`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClosureStyle {
    Fn,
    Pipe,
}

/// A closure parameter: `x`, `x: T`, `(a, b)`, or `State { x, .. }: State`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureParam {
    pub pattern: Pattern,
    pub ty: Option<TypeExpr>,
    pub span: Span,
}

impl ClosureParam {
    /// If this parameter is a simple identifier `x`, returns that identifier.
    pub fn as_ident(&self) -> Option<&Ident> {
        match &self.pattern.kind {
            PatternKind::Path(p) if p.segments.len() == 1 => Some(&p.segments[0]),
            _ => None,
        }
    }
}

/// `fn f(self, x: T) -> R { .. }` or `action a(self, x: T) -> State { .. }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnItem {
    pub is_spec: bool,
    pub kind: FnKind,
    pub name: Ident,
    pub type_params: Vec<Ident>,
    /// Where `self` or `&self` is written, if it is.
    pub self_param: Option<SelfParam>,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

/// `model name { .. }` or `model name { ..base; .. }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelItem {
    pub name: Ident,
    pub base: Option<Ident>,
    pub entries: Vec<ModelEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModelEntry {
    /// `type Proc = {a, b};`.
    Atoms { ty: Ident, atoms: Vec<Ident>, span: Span },
    /// `type Net = GoodNet;` or `type Net<Node, Msg> = Bag<Node, Msg>;`: pin a trait implementation.
    Type { ty: Path, ty_args: Vec<TypeExpr>, target: TypeExpr, span: Span },
    /// `const N = 3;`.
    Const { name: Ident, value: Expr, span: Span },
    /// `init = State::init;`, `invariants = [..];`, `deadlock = false;`.
    Set { key: Ident, value: Expr, span: Span },
    /// `spec = main;`: the spec's `init`, `next` and `fairness`.
    Spec { spec: Path, span: Span },
    /// `refines = [consensus::main via State::as_consensus];`.
    Refines { refinements: Vec<Refinement>, span: Span },
}

/// `consensus::main via State::as_consensus`: the model's behaviors, mapped by the function,
/// are behaviors of the spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refinement {
    pub spec: Path,
    pub map: Path,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExprKind {
    /// `Int`, `Proc`, `Set<T>`, `Map<K, V>`.
    Path(Path, Vec<TypeExpr>),
    /// `any Net` or `any Net<Node, Msg>`: an opaque value implementing a trait.
    AnyTrait(Path, Vec<TypeExpr>),
    /// `(A, B)`.
    Tuple(Vec<TypeExpr>),
    /// `lo..hi` or `lo..=hi`.
    Range { lo: Box<Expr>, hi: Box<Expr>, inclusive: bool },
    /// `fn(A, B) -> C`: a first-class defunctionalized function type.
    Fn { params: Vec<TypeExpr>, ret: Box<TypeExpr> },
}

/// `{ statements; tail }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Box<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    /// `let pattern: T = value;`.
    Let { pattern: Pattern, ty: Option<TypeExpr>, value: Expr, span: Span },
    /// `require cond;`.
    Require { cond: Expr, span: Span },
    /// `require let pattern = value;`: a guard that `value` matches `pattern`, binding its
    /// names for the rest of the block.
    RequireLet { pattern: Pattern, value: Expr, span: Span },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Bool(bool),
    Int(i64),
    BitVec(String),
    Float(String),
    Char(char),
    Str(String),
    /// A name: a local, a constant, a function, a constructor, `State::init`.
    Path(Path),
    /// A turbofish path: `Net::<Node, Msg>::init` or `Result::<Int, Err>::Ok`.
    GenericPath {
        path: Path,
        type_args: Vec<TypeExpr>,
        member: Option<Ident>,
    },
    SelfValue,
    /// `_`: a value a trace doesn't know (RFD0008). A spec has no use for it.
    Hole,
    /// `(a, b)`.
    Tuple(Vec<Expr>),
    /// `{a, b}`, `{}`.
    Set(Vec<Expr>),
    /// `{ value for binders if filter }`.
    SetOf {
        value: Box<Expr>,
        binders: Vec<Binder>,
        filter: Option<Box<Expr>>,
    },
    /// `{k -> v, ..}`.
    Map(Vec<(Expr, Expr)>),
    /// `{ key -> value for binders }`.
    MapOf {
        key: Box<Expr>,
        value: Box<Expr>,
        binders: Vec<Binder>,
    },
    /// `[a, b]`.
    Seq(Vec<Expr>),
    /// `S { f: e, g, ..base }` or `S::<T> { .. }`, a struct or a constructor with named fields.
    /// A field without a value is the local of the same name.
    Struct {
        path: Path,
        type_args: Vec<TypeExpr>,
        fields: Vec<(Ident, Option<Expr>)>,
        base: Option<Box<Expr>>,
    },
    /// `f(args)`, `Some(x)`, `weakly_fair(a, changes: v)`.
    Call {
        callee: Box<Expr>,
        args: Vec<Arg>,
    },
    /// `receiver.method(args)`.
    Method {
        receiver: Box<Expr>,
        method: Ident,
        args: Vec<Arg>,
    },
    Field {
        base: Box<Expr>,
        field: Ident,
    },
    /// `t.0`.
    Component {
        base: Box<Expr>,
        index: u32,
        index_span: Span,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    Unary {
        op: UnaryOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// `lo..hi`, `lo..=hi`.
    Range {
        lo: Box<Expr>,
        hi: Box<Expr>,
        inclusive: bool,
    },
    If {
        cond: Box<Expr>,
        then: Block,
        otherwise: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
    },
    Block(Block),
    /// `within(k) { formula }`: a temporal bound in changes of the user state.
    Within {
        changes: u32,
        body: Block,
    },
    /// `all binders { body }`, `exists binders { body }`, `choose binder { body }`.
    Quant {
        quant: Quant,
        binders: Vec<Binder>,
        body: Block,
    },
    /// `any { a, b }`, `any x: X { a(x), b(x) }` or `any x: X { let y = f(x); step }`: a
    /// nondeterministic choice of steps, for every binding of the binders (none in the first
    /// form) and every arm, all from the same state.
    Any {
        binders: Vec<Binder>,
        body: AnyBody,
    },
    /// `random x in set { state }`: one draw with a pure outcome per element.
    Random {
        name: Ident,
        set: Box<Expr>,
        outcome: Block,
    },
    /// `fn(x: Int) -> Int { body }` (or legacy `|s: State| body`, migrated by `spock fmt`).
    Closure {
        style: ClosureStyle,
        params: Vec<ClosureParam>,
        ret: Option<TypeExpr>,
        body: Box<Expr>,
    },
    /// `expr?`: propagates `Err(e)` / `None` from `Result` or `Option`.
    Try(Box<Expr>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub name: Option<Ident>,
    pub value: Expr,
}

/// What an `any` chooses between, inside its braces.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AnyBody {
    /// `a, b`: each arm is a step, or a block `{ ..; step }` of its own. An `any` without
    /// binders always has arms, at least one.
    Arms(Vec<Expr>),
    /// `let y = f(x); step`, or a single step: the braces are the block's. Only an `any` with
    /// binders has one.
    Block(Block),
}

/// A Boolean quantifier, or `choose`. Nondeterministic choice is [`ExprKind::Any`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quant {
    All,
    Exists,
    Choose,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub pattern: Pattern,
    pub domain: Domain,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Domain {
    /// `x in s`.
    In(Expr),
    /// `x: T`.
    Type(TypeExpr),
}

/// A change of a state in a trace, as `spock check` prints one: `pc[a] = Write` (RFD0008).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change {
    pub path: Vec<PathStep>,
    pub value: Expr,
    pub span: Span,
}

/// A step of a path into a value: `procs[p].pc` is `[Field(procs), Index(p), Field(pc)]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathStep {
    Field(Ident),
    Component(u32, Span),
    Index(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatternKind {
    Wild,
    /// A name: a binding, or a constructor or atom without a payload. The checker decides.
    Path(Path),
    Int(i64),
    BitVec(String),
    Float(String),
    Char(char),
    Str(String),
    Bool(bool),
    /// `Some(p)`.
    Positional(Path, Vec<Pattern>),
    /// `Prepared { rm, bal: b, .. }`: a field without a pattern binds its name.
    Named {
        path: Path,
        fields: Vec<(Ident, Option<Pattern>)>,
        rest: bool,
    },
    Tuple(Vec<Pattern>),
    Or(Vec<Pattern>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Implies,
    Or,
    And,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    Union,
    Intersect,
    Xor,
    Shl,
    Shr,
    Add,
    Sub,
    Concat,
    Mul,
    Div,
    Rem,
}

impl BinaryOp {
    pub fn text(self) -> &'static str {
        match self {
            BinaryOp::Implies => "==>",
            BinaryOp::Or => "||",
            BinaryOp::And => "&&",
            BinaryOp::Eq => "==",
            BinaryOp::Ne => "!=",
            BinaryOp::Lt => "<",
            BinaryOp::Le => "<=",
            BinaryOp::Gt => ">",
            BinaryOp::Ge => ">=",
            BinaryOp::In => "in",
            BinaryOp::Union => "|",
            BinaryOp::Intersect => "&",
            BinaryOp::Xor => "^",
            BinaryOp::Shl => "<<",
            BinaryOp::Shr => ">>",
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Concat => "++",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            BinaryOp::Rem => "%",
        }
    }
}

enum DropNode {
    Expr(ExprKind),
    Type(TypeExprKind),
    Pattern(PatternKind),
}

fn push_type(work: &mut Vec<DropNode>, mut t: TypeExpr) {
    work.push(DropNode::Type(std::mem::replace(&mut t.kind, TypeExprKind::Tuple(Vec::new()))));
}

fn push_pattern(work: &mut Vec<DropNode>, mut p: Pattern) {
    work.push(DropNode::Pattern(std::mem::replace(&mut p.kind, PatternKind::Wild)));
}

fn push_block(work: &mut Vec<DropNode>, mut block: Block) {
    for stmt in block.stmts.drain(..) {
        match stmt {
            Stmt::Let { pattern, ty, value, .. } => {
                push_pattern(work, pattern);
                if let Some(t) = ty {
                    push_type(work, t);
                }
                push_expr(work, value);
            }
            Stmt::Require { cond, .. } => push_expr(work, cond),
            Stmt::RequireLet { pattern, value, .. } => {
                push_pattern(work, pattern);
                push_expr(work, value);
            }
        }
    }
    push_expr(work, *block.tail);
}

fn push_binders(work: &mut Vec<DropNode>, binders: Vec<Binder>) {
    for b in binders {
        push_pattern(work, b.pattern);
        match b.domain {
            Domain::In(e) => push_expr(work, e),
            Domain::Type(t) => push_type(work, t),
        }
    }
}

fn push_expr(work: &mut Vec<DropNode>, mut e: Expr) {
    work.push(DropNode::Expr(std::mem::replace(&mut e.kind, ExprKind::SelfValue)));
}

fn push_exprs(work: &mut Vec<DropNode>, exprs: Vec<Expr>) {
    for e in exprs {
        push_expr(work, e);
    }
}

fn push_args(work: &mut Vec<DropNode>, args: Vec<Arg>) {
    for a in args {
        push_expr(work, a.value);
    }
}

fn push_opt_expr(work: &mut Vec<DropNode>, opt: Option<Box<Expr>>) {
    if let Some(e) = opt {
        push_expr(work, *e);
    }
}

fn drain_expr(work: &mut Vec<DropNode>, kind: ExprKind) {
    match kind {
        ExprKind::Bool(_)
        | ExprKind::Int(_)
        | ExprKind::BitVec(_)
        | ExprKind::Float(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::Path(_)
        | ExprKind::SelfValue
        | ExprKind::Hole => {}
        ExprKind::Tuple(v) | ExprKind::Set(v) | ExprKind::Seq(v) => {
            push_exprs(work, v);
        }
        ExprKind::Any { binders, body } => {
            push_binders(work, binders);
            match body {
                AnyBody::Arms(arms) => push_exprs(work, arms),
                AnyBody::Block(block) => push_block(work, block),
            }
        }
        ExprKind::SetOf { value, binders, filter } => {
            push_expr(work, *value);
            push_binders(work, binders);
            push_opt_expr(work, filter);
        }
        ExprKind::Map(pairs) => {
            for (k, v) in pairs {
                push_expr(work, k);
                push_expr(work, v);
            }
        }
        ExprKind::MapOf { key, value, binders } => {
            push_expr(work, *key);
            push_expr(work, *value);
            push_binders(work, binders);
        }
        ExprKind::GenericPath { type_args, .. } => {
            for t in type_args {
                push_type(work, t);
            }
        }
        ExprKind::Struct { type_args, fields, base, .. } => {
            for t in type_args {
                push_type(work, t);
            }
            for (_, v) in fields {
                if let Some(e) = v {
                    push_expr(work, e);
                }
            }
            push_opt_expr(work, base);
        }
        ExprKind::Call { callee: base, args } | ExprKind::Method { receiver: base, args, .. } => {
            push_expr(work, *base);
            push_args(work, args);
        }
        ExprKind::Field { base, .. }
        | ExprKind::Component { base, .. }
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Try(base) => push_expr(work, *base),
        ExprKind::Index { base: a, index: b }
        | ExprKind::Binary { lhs: a, rhs: b, .. }
        | ExprKind::Range { lo: a, hi: b, .. } => {
            push_expr(work, *a);
            push_expr(work, *b);
        }
        ExprKind::If { cond, then, otherwise } => {
            push_expr(work, *cond);
            push_block(work, then);
            push_opt_expr(work, otherwise);
        }
        ExprKind::Match { scrutinee, arms } => {
            push_expr(work, *scrutinee);
            for arm in arms {
                push_pattern(work, arm.pattern);
                push_opt_expr(work, arm.guard.map(Box::new));
                push_expr(work, arm.body);
            }
        }
        ExprKind::Block(block) | ExprKind::Within { body: block, .. } => push_block(work, block),
        ExprKind::Random { set, outcome, .. } => {
            push_expr(work, *set);
            push_block(work, outcome);
        }
        ExprKind::Quant { binders, body, .. } => {
            push_binders(work, binders);
            push_block(work, body);
        }
        ExprKind::Closure { params, ret, body, .. } => {
            for p in params {
                push_pattern(work, p.pattern);
                if let Some(ty) = p.ty {
                    push_type(work, ty);
                }
            }
            if let Some(r) = ret {
                push_type(work, r);
            }
            push_expr(work, *body);
        }
    }
}

fn drop_iter(first: DropNode) {
    let mut work = vec![first];
    while let Some(node) = work.pop() {
        match node {
            DropNode::Expr(kind) => drain_expr(&mut work, kind),
            DropNode::Type(kind) => match kind {
                TypeExprKind::Path(_, args)
                | TypeExprKind::AnyTrait(_, args)
                | TypeExprKind::Tuple(args) => {
                    for t in args {
                        push_type(&mut work, t);
                    }
                }
                TypeExprKind::Range { lo, hi, .. } => {
                    push_expr(&mut work, *lo);
                    push_expr(&mut work, *hi);
                }
                TypeExprKind::Fn { params, ret } => {
                    for t in params {
                        push_type(&mut work, t);
                    }
                    push_type(&mut work, *ret);
                }
            },
            DropNode::Pattern(kind) => match kind {
                PatternKind::Wild
                | PatternKind::Path(_)
                | PatternKind::Int(_)
                | PatternKind::BitVec(_)
                | PatternKind::Float(_)
                | PatternKind::Char(_)
                | PatternKind::Str(_)
                | PatternKind::Bool(_) => {}
                PatternKind::Positional(_, pats)
                | PatternKind::Tuple(pats)
                | PatternKind::Or(pats) => {
                    for p in pats {
                        push_pattern(&mut work, p);
                    }
                }
                PatternKind::Named { fields, .. } => {
                    for (_, p) in fields {
                        if let Some(p) = p {
                            push_pattern(&mut work, p);
                        }
                    }
                }
            },
        }
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        if !matches!(
            self.kind,
            ExprKind::Bool(_)
                | ExprKind::Int(_)
                | ExprKind::BitVec(_)
                | ExprKind::Float(_)
                | ExprKind::Char(_)
                | ExprKind::Str(_)
                | ExprKind::Path(_)
                | ExprKind::SelfValue
                | ExprKind::Hole
        ) {
            drop_iter(DropNode::Expr(std::mem::replace(&mut self.kind, ExprKind::SelfValue)));
        }
    }
}

impl Drop for TypeExpr {
    fn drop(&mut self) {
        match &self.kind {
            TypeExprKind::Path(_, args) if args.is_empty() => {}
            TypeExprKind::AnyTrait(_, args) if args.is_empty() => {}
            TypeExprKind::Tuple(items) if items.is_empty() => {}
            _ => {
                drop_iter(DropNode::Type(std::mem::replace(
                    &mut self.kind,
                    TypeExprKind::Tuple(Vec::new()),
                )));
            }
        }
    }
}

impl Drop for Pattern {
    fn drop(&mut self) {
        if !matches!(
            self.kind,
            PatternKind::Wild
                | PatternKind::Path(_)
                | PatternKind::Int(_)
                | PatternKind::BitVec(_)
                | PatternKind::Float(_)
                | PatternKind::Char(_)
                | PatternKind::Str(_)
                | PatternKind::Bool(_)
        ) {
            drop_iter(DropNode::Pattern(std::mem::replace(&mut self.kind, PatternKind::Wild)));
        }
    }
}
