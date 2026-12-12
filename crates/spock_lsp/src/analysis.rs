//! One open file, checked with the compiler and queried for editor features.
//!
//! Hover, inlays and go to definition use a lowered program when the compiler produced one.
//! They do not invent a type for a name the compiler did not check. Symbols and formatting
//! need only a parse.

use std::collections::HashMap;

use spock_ir::{self as ir, Program};
use spock_syntax::{
    Diagnostic, SourceRoot, Span,
    ast::{self, Expr, Item, PatternKind},
};
use spock_types::{Authored, Entry, author};

use crate::{
    explain,
    facts::{TypeFact, type_facts},
    overlay::Overlay,
};

/// A diagnostic attributed to a path. A diagnostic the compiler left without a path is in
/// the file that was checked.
#[derive(Clone, Debug)]
pub struct FileDiagnostic {
    pub path: String,
    pub message: String,
    pub span: Span,
    pub notes: Vec<(Span, String)>,
}

/// Where a name is defined, as a byte span of `path`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Definition {
    pub path: String,
    pub span: Span,
}

/// An outline entry. Kinds are the editor's, named as the protocol names them.
#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    pub detail: Option<String>,
    pub kind: SymbolKind,
    pub span: Span,
    pub selection: Span,
    pub children: Vec<Symbol>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Module,
    Namespace,
    Function,
    Struct,
    Enum,
    EnumMember,
    Field,
    Constant,
    Type,
}

/// A hover the compiler or the language definition can explain.
#[derive(Clone, Debug)]
pub struct Hover {
    pub span: Span,
    pub markdown: String,
}

/// The check of one buffer, with every open buffer visible to its imports.
pub struct Checked {
    path: String,
    source: String,
    root: SourceRoot,
    parsed: Result<ast::File, Diagnostic>,
    authored: Authored,
}

impl Checked {
    pub fn new(path: &str, source: &str, buffers: &HashMap<String, String>) -> Checked {
        let root = SourceRoot::infer(path);
        let parsed = spock_syntax::parse(source);
        let authored = match &parsed {
            Ok(file) => {
                let overlay = Overlay::new(buffers);
                author(file, Entry { path, source, root: &root, files: &overlay })
            }
            Err(diagnostic) => {
                Authored { diagnostics: vec![diagnostic.clone()], views: Vec::new() }
            }
        };
        Checked { path: path.to_owned(), source: source.to_owned(), root, parsed, authored }
    }

    pub fn diagnostics(&self) -> Vec<FileDiagnostic> {
        self.authored
            .diagnostics
            .iter()
            .map(|diagnostic| FileDiagnostic {
                path: diagnostic.file.clone().unwrap_or_else(|| self.path.clone()),
                message: diagnostic.message.clone(),
                span: diagnostic.span,
                notes: diagnostic.notes.clone(),
            })
            .collect()
    }

    pub fn format(&self) -> Result<Option<String>, String> {
        match spock_syntax::format(&self.source) {
            Ok(formatted) if formatted == self.source => Ok(None),
            Ok(formatted) => Ok(Some(formatted)),
            Err(diagnostic) => Err(diagnostic.message),
        }
    }

    pub fn symbols(&self) -> Vec<Symbol> {
        let Ok(file) = &self.parsed else { return Vec::new() };
        file.items.iter().filter_map(symbol_of).collect()
    }

    pub fn inlays(&self) -> Vec<TypeFact> {
        let Ok(file) = &self.parsed else { return Vec::new() };
        type_facts(&self.source, file, &self.authored.views)
    }

    pub fn hover_at(&self, offset: u32) -> Option<Hover> {
        let file = self.parsed.as_ref().ok()?;
        let hit = hit_at(file, offset)?;
        let markdown = self.explain(file, &hit)?;
        Some(Hover { span: hit.span(), markdown })
    }

    pub fn definitions_at(&self, offset: u32) -> Vec<Definition> {
        let Ok(file) = &self.parsed else { return Vec::new() };
        let Some(hit) = hit_at(file, offset) else { return Vec::new() };
        let mut defs = Vec::new();
        match &hit {
            Hit::Use { module, span } => {
                let path = self.root.module_file(module);
                defs.push(Definition { path, span: Span::default() });
                let _ = span;
            }
            Hit::Name { path, span } | Hit::Type { path, span } => {
                defs.extend(self.defs_named(path, *span));
            }
            Hit::Method { name, call } => {
                defs.extend(self.defs_from_call(*call, name));
            }
        }
        defs.sort_by(|a, b| (&a.path, a.span.lo, a.span.hi).cmp(&(&b.path, b.span.lo, b.span.hi)));
        defs.dedup();
        defs
    }

    fn explain(&self, file: &ast::File, hit: &Hit) -> Option<String> {
        match hit {
            Hit::Type { path, span } => self.explain_type(path, *span),
            Hit::Name { path, span } => self.explain_name(file, path, *span),
            Hit::Method { name, call } => self.explain_method(name, *call),
            Hit::Use { module, .. } => Some(format!(
                "**{}**\n\nModule `{}`.",
                module.text(),
                self.root.module_file(module)
            )),
        }
    }

    fn explain_type(&self, path: &ast::Path, span: Span) -> Option<String> {
        let name = path.text();
        if let Some(text) = builtin_type_at(&name) {
            return Some(with_compiler_type(&name, text, self.type_at(span)));
        }
        let detail = self.declaration_detail(&name).or_else(|| self.ir_type_detail(&name));
        detail.map(|detail| format!("**{name}**\n\n{detail}"))
    }

    fn explain_name(&self, file: &ast::File, path: &ast::Path, span: Span) -> Option<String> {
        let name = path.text();
        if path.segments.len() == 1
            && let Some(text) = explain::builtin_call(&name)
            && call_name(file, span)
        {
            return Some(with_compiler_type(&name, text, self.type_at(span)));
        }
        if let Some(resolved) = self.resolved_at(span) {
            return Some(resolved.markdown());
        }
        self.declaration_detail(&name).map(|detail| format!("**{name}**\n\n{detail}"))
    }

    fn explain_method(&self, name: &str, call: Span) -> Option<String> {
        if let Some(resolved) = self.resolved_at(call) {
            return Some(resolved.markdown());
        }
        explain::builtin_method(name).map(|text| format!("**{name}**\n\n{text}"))
    }

    fn type_at(&self, span: Span) -> Option<String> {
        self.resolved_at(span).and_then(|resolved| resolved.ty)
    }

    fn resolved_at(&self, span: Span) -> Option<Resolved> {
        let mut found = None;
        for view in &self.authored.views {
            let Some(next) = resolve(&view.program, &self.path, span) else { continue };
            match &found {
                None => found = Some(next),
                Some(prev) if prev.agrees(&next) => {}
                Some(_) => return None,
            }
        }
        found
    }

    fn ir_type_detail(&self, name: &str) -> Option<String> {
        for view in &self.authored.views {
            if let Some(def) = view.program.types.iter().find(|def| def.name == name) {
                return Some(type_detail(&view.program, def));
            }
        }
        None
    }

    fn declaration_detail(&self, name: &str) -> Option<String> {
        let file = self.parsed.as_ref().ok()?;
        declaration_text(file, name)
    }

    fn defs_named(&self, path: &ast::Path, span: Span) -> Vec<Definition> {
        if let Some(resolved) = self.resolved_at(span) {
            return resolved.definitions(&self.path);
        }
        let mut defs = Vec::new();
        for view in &self.authored.views {
            defs.extend(defs_in_program(&view.program, &path.text()));
        }
        if defs.is_empty()
            && let Ok(file) = &self.parsed
            && let Some(span) = declaration_span(file, &path.text())
        {
            defs.push(Definition { path: self.path.clone(), span });
        }
        defs
    }

    fn defs_from_call(&self, call: Span, name: &str) -> Vec<Definition> {
        if let Some(resolved) = self.resolved_at(call) {
            return resolved.definitions(&self.path);
        }
        self.defs_named(
            &ast::Path {
                segments: vec![ast::Ident { text: name.to_owned(), span: call }],
                span: call,
            },
            call,
        )
    }
}

fn with_compiler_type(name: &str, text: &str, ty: Option<String>) -> String {
    match ty {
        Some(ty) => format!("**{name}:** `{ty}`\n\n{text}"),
        None => format!("**{name}**\n\n{text}"),
    }
}

fn builtin_type_at(name: &str) -> Option<&'static str> {
    let last = name.rsplit("::").next().unwrap_or(name);
    explain::builtin_type(last)
}

struct Resolved {
    title: String,
    ty: Option<String>,
    prose: String,
    defs: Vec<Definition>,
}

impl Resolved {
    fn markdown(&self) -> String {
        match &self.ty {
            Some(ty) => format!("**{}:** `{ty}`\n\n{}", self.title, self.prose),
            None => format!("**{}**\n\n{}", self.title, self.prose),
        }
    }

    fn agrees(&self, other: &Resolved) -> bool {
        self.ty == other.ty && self.defs == other.defs
    }

    fn definitions(&self, entry: &str) -> Vec<Definition> {
        self.defs
            .iter()
            .map(|def| Definition {
                path: if def.path.is_empty() { entry.to_owned() } else { def.path.clone() },
                span: def.span,
            })
            .collect()
    }
}

fn resolve(program: &Program, entry: &str, span: Span) -> Option<Resolved> {
    if let Some(local) = local_at(program, span) {
        return Some(binding(program, local));
    }
    find_expr(program, span, false)
        .or_else(|| find_expr(program, span, true))
        .map(|found| resolved_hit(program, entry, found))
}

fn local_at(program: &Program, span: Span) -> Option<&ir::Local> {
    bodies(program).find_map(|locals| {
        locals.iter().find(|local| {
            local.span.file == 0 && local.span.lo == span.lo && local.span.hi == span.hi
        })
    })
}

fn value_of(ty: &str) -> String {
    format!("a value of the type {ty}")
}

fn binding(program: &Program, local: &ir::Local) -> Resolved {
    let ty = program.show(local.ty);
    Resolved {
        title: local.name.clone(),
        prose: value_of(&ty),
        ty: Some(ty),
        defs: vec![Definition {
            path: String::new(),
            span: Span { lo: local.span.lo, hi: local.span.hi },
        }],
    }
}

fn builtin_name(builtin: &ir::Builtin) -> &str {
    use ir::Builtin as B;
    match builtin {
        B::Len => "len",
        B::Keys => "keys",
        B::HasKey => "contains_key",
        B::Remove => "remove",
        B::RangeSet | B::RangeSetExcl => "range",
        B::UnionAll => "flatten",
        B::Subsets => "subsets",
        B::Maps => "maps",
        B::Push => "push",
        B::Head => "head",
        B::Tail => "tail",
        B::Slice => "slice",
        B::Elements => "elements",
        B::Min => "min",
        B::Max => "max",
        B::ToNat => "to_nat",
        B::BitVec(_) => "fixed-width",
        B::Float(_) => "float",
        B::Rational(_) => "rational",
        B::Text(_) => "text",
    }
}

fn def_at(program: &Program, entry: &str, span: ir::Span) -> Definition {
    Definition { path: path_of(program, entry, span.file), span: Span { lo: span.lo, hi: span.hi } }
}

fn path_of(program: &Program, entry: &str, file: u32) -> String {
    program.files.get(file as usize).cloned().filter(|path| path != entry).unwrap_or_default()
}

fn defs_in_program(program: &Program, name: &str) -> Vec<Definition> {
    let mut defs = Vec::new();
    for def in &program.types {
        if def.name == name {
            defs.push(def_at(program, "", def.span));
        }
    }
    for constant in &program.consts {
        if constant.name == name {
            defs.push(def_at(program, "", constant.span));
        }
    }
    for function in &program.fns {
        if function.name == name || function.name.ends_with(&format!("::{name}")) {
            defs.push(def_at(program, "", function.span));
        }
    }
    for action in &program.actions {
        if action.name == name || action.name.ends_with(&format!("::{name}")) {
            defs.push(def_at(program, "", action.span));
        }
    }
    defs
}

fn bodies(program: &Program) -> impl Iterator<Item = &[ir::Local]> {
    program
        .fns
        .iter()
        .map(|f| f.locals.as_slice())
        .chain(program.actions.iter().map(|a| a.locals.as_slice()))
        .chain(program.consts.iter().map(|c| c.locals.as_slice()))
}

enum Hit {
    Type { path: ast::Path, span: Span },
    Name { path: ast::Path, span: Span },
    Method { name: String, call: Span },
    Use { module: ast::ModulePath, span: Span },
}

impl Hit {
    fn span(&self) -> Span {
        match self {
            Hit::Type { span, .. } | Hit::Name { span, .. } | Hit::Use { span, .. } => *span,
            Hit::Method { call, .. } => *call,
        }
    }
}

fn hit_at(file: &ast::File, offset: u32) -> Option<Hit> {
    let mut found: Option<Hit> = None;
    for item in &file.items {
        consider_item(item, offset, &mut found);
    }
    found
}

fn consider_item(item: &Item, offset: u32, found: &mut Option<Hit>) {
    if !contains(item.span(), offset) {
        return;
    }
    match item {
        Item::Use(use_) => {
            if contains(use_.module.span, offset) {
                remember(found, Hit::Use { module: use_.module.clone(), span: use_.module.span });
            }
        }
        Item::Fn(function) => consider_fn(function, offset, found),
        Item::Impl(impl_) => {
            for function in &impl_.items {
                consider_fn(function, offset, found);
            }
        }
        Item::Const(constant) => {
            if contains(constant.name.span, offset) {
                remember(
                    found,
                    Hit::Name { path: name_path(&constant.name), span: constant.name.span },
                );
            }
            if let Some(value) = &constant.value {
                consider_expr(value, offset, found);
            }
            consider_type(&constant.ty, offset, found);
        }
        Item::Type(ty) => {
            if contains(ty.name.span, offset) {
                remember(found, Hit::Name { path: name_path(&ty.name), span: ty.name.span });
            }
            if let ast::TypeDef::Alias(target) = &ty.def {
                consider_type(target, offset, found);
            }
            if let ast::TypeDef::Variant(ctors) = &ty.def {
                for ctor in ctors {
                    consider_payload(&ctor.payload, offset, found);
                }
            }
        }
        Item::Struct(struct_) => {
            if contains(struct_.name.span, offset) {
                remember(
                    found,
                    Hit::Name { path: name_path(&struct_.name), span: struct_.name.span },
                );
            }
            for field in &struct_.fields {
                consider_type(&field.ty, offset, found);
            }
        }
        Item::Trait(trait_) => {
            if contains(trait_.name.span, offset) {
                remember(
                    found,
                    Hit::Name { path: name_path(&trait_.name), span: trait_.name.span },
                );
            }
            for method in &trait_.items {
                consider_type(&method.ret, offset, found);
                for param in &method.params {
                    consider_type(&param.ty, offset, found);
                }
            }
        }
        Item::Model(model) => {
            for entry in &model.entries {
                consider_model(entry, offset, found);
            }
        }
        Item::Spec(spec) => {
            for entry in &spec.entries {
                consider_model(entry, offset, found);
            }
        }
    }
}

fn consider_fn(function: &ast::FnItem, offset: u32, found: &mut Option<Hit>) {
    if contains(function.name.span, offset) {
        remember(found, Hit::Name { path: name_path(&function.name), span: function.name.span });
    }
    consider_type(&function.ret, offset, found);
    for param in &function.params {
        if contains(param.name.span, offset) {
            remember(found, Hit::Name { path: name_path(&param.name), span: param.name.span });
        }
        consider_type(&param.ty, offset, found);
    }
    consider_block(&function.body, offset, found);
}

fn name_path(name: &ast::Ident) -> ast::Path {
    ast::Path { span: name.span, segments: vec![name.clone()] }
}

fn consider_model(entry: &ast::ModelEntry, offset: u32, found: &mut Option<Hit>) {
    match entry {
        ast::ModelEntry::Const { value, .. } | ast::ModelEntry::Set { value, .. } => {
            consider_expr(value, offset, found)
        }
        ast::ModelEntry::Spec { spec, .. } if contains(spec.span, offset) => {
            remember(found, Hit::Name { path: spec.clone(), span: spec.span });
        }
        _ => {}
    }
}

fn consider_payload(payload: &ast::Payload, offset: u32, found: &mut Option<Hit>) {
    match payload {
        ast::Payload::Positional(types) => {
            types.iter().for_each(|ty| consider_type(ty, offset, found))
        }
        ast::Payload::Named(fields) => {
            fields.iter().for_each(|field| consider_type(&field.ty, offset, found))
        }
        ast::Payload::None => {}
    }
}

fn consider_block(block: &ast::Block, offset: u32, found: &mut Option<Hit>) {
    for stmt in &block.stmts {
        match stmt {
            ast::Stmt::Let { pattern, ty, value, .. } => {
                consider_pattern(pattern, offset, found);
                if let Some(ty) = ty {
                    consider_type(ty, offset, found);
                }
                consider_expr(value, offset, found);
            }
            ast::Stmt::Require { cond, .. } => consider_expr(cond, offset, found),
            ast::Stmt::RequireLet { value, .. } => consider_expr(value, offset, found),
        }
    }
    consider_expr(&block.tail, offset, found);
}

fn consider_type(ty: &ast::TypeExpr, offset: u32, found: &mut Option<Hit>) {
    if !contains(ty.span, offset) {
        return;
    }
    match &ty.kind {
        ast::TypeExprKind::Path(path, args) => {
            if contains(path.span, offset) {
                remember(found, Hit::Type { path: path.clone(), span: path.span });
            }
            args.iter().for_each(|arg| consider_type(arg, offset, found));
        }
        ast::TypeExprKind::AnyTrait(path, args) => {
            if contains(path.span, offset) {
                remember(found, Hit::Type { path: path.clone(), span: path.span });
            }
            args.iter().for_each(|arg| consider_type(arg, offset, found));
        }
        ast::TypeExprKind::Tuple(items) => {
            items.iter().for_each(|item| consider_type(item, offset, found))
        }
        ast::TypeExprKind::Range { lo, hi, .. } => {
            consider_expr(lo, offset, found);
            consider_expr(hi, offset, found);
        }
        ast::TypeExprKind::Fn { params, ret } => {
            for p in params {
                consider_type(p, offset, found);
            }
            consider_type(ret, offset, found);
        }
    }
}

fn consider_expr(expr: &Expr, offset: u32, found: &mut Option<Hit>) {
    if !contains(expr.span, offset) {
        return;
    }
    match &expr.kind {
        ast::ExprKind::Path(path) if contains(path.span, offset) => {
            remember(found, Hit::Name { path: path.clone(), span: path.span });
        }
        ast::ExprKind::Call { callee, args } => {
            consider_expr(callee, offset, found);
            for arg in args {
                consider_expr(&arg.value, offset, found);
            }
        }
        ast::ExprKind::Method { receiver, method, args } => {
            consider_expr(receiver, offset, found);
            if contains(method.span, offset) {
                remember(found, Hit::Method { name: method.text.clone(), call: expr.span });
            }
            for arg in args {
                consider_expr(&arg.value, offset, found);
            }
        }
        ast::ExprKind::Field { base, .. }
        | ast::ExprKind::Component { base, .. }
        | ast::ExprKind::Unary { operand: base, .. } => consider_expr(base, offset, found),
        ast::ExprKind::Index { base, index } => {
            consider_expr(base, offset, found);
            consider_expr(index, offset, found);
        }
        ast::ExprKind::Binary { lhs, rhs, .. } | ast::ExprKind::Range { lo: lhs, hi: rhs, .. } => {
            consider_expr(lhs, offset, found);
            consider_expr(rhs, offset, found);
        }
        ast::ExprKind::Tuple(items) | ast::ExprKind::Set(items) | ast::ExprKind::Seq(items) => {
            items.iter().for_each(|item| consider_expr(item, offset, found));
        }
        ast::ExprKind::Struct { path, type_args, fields, base } => {
            if contains(path.span, offset) {
                remember(found, Hit::Name { path: path.clone(), span: path.span });
            }
            type_args.iter().for_each(|arg| consider_type(arg, offset, found));
            for (_, value) in fields {
                if let Some(value) = value {
                    consider_expr(value, offset, found);
                }
            }
            if let Some(base) = base {
                consider_expr(base, offset, found);
            }
        }
        ast::ExprKind::GenericPath { path, type_args, .. } => {
            if contains(path.span, offset) {
                remember(found, Hit::Name { path: path.clone(), span: path.span });
            }
            type_args.iter().for_each(|arg| consider_type(arg, offset, found));
        }
        ast::ExprKind::If { cond, then, otherwise } => {
            consider_expr(cond, offset, found);
            consider_block(then, offset, found);
            if let Some(otherwise) = otherwise {
                consider_expr(otherwise, offset, found);
            }
        }
        ast::ExprKind::Match { scrutinee, arms } => {
            consider_expr(scrutinee, offset, found);
            for arm in arms {
                if let Some(guard) = &arm.guard {
                    consider_expr(guard, offset, found);
                }
                consider_expr(&arm.body, offset, found);
            }
        }
        ast::ExprKind::Block(block) | ast::ExprKind::Within { body: block, .. } => {
            consider_block(block, offset, found)
        }
        ast::ExprKind::Quant { binders, body, .. } => {
            consider_binders(binders, offset, found);
            consider_block(body, offset, found);
        }
        ast::ExprKind::Any { binders, body } => {
            consider_binders(binders, offset, found);
            match body {
                ast::AnyBody::Arms(arms) => {
                    arms.iter().for_each(|arm| consider_expr(arm, offset, found))
                }
                ast::AnyBody::Block(block) => consider_block(block, offset, found),
            }
        }
        ast::ExprKind::SetOf { value, binders, filter } => {
            consider_binders(binders, offset, found);
            consider_expr(value, offset, found);
            if let Some(filter) = filter {
                consider_expr(filter, offset, found);
            }
        }
        ast::ExprKind::Map(pairs) => {
            for (key, value) in pairs {
                consider_expr(key, offset, found);
                consider_expr(value, offset, found);
            }
        }
        ast::ExprKind::MapOf { key, value, binders } => {
            consider_binders(binders, offset, found);
            consider_expr(key, offset, found);
            consider_expr(value, offset, found);
        }
        ast::ExprKind::Random { set, outcome, .. } => {
            consider_expr(set, offset, found);
            consider_block(outcome, offset, found);
        }
        ast::ExprKind::Closure { params, ret, body, .. } => {
            for param in params {
                if let Some(ty) = &param.ty {
                    consider_type(ty, offset, found);
                }
            }
            if let Some(r) = ret {
                consider_type(r, offset, found);
            }
            consider_expr(body, offset, found);
        }
        ast::ExprKind::Try(inner) => consider_expr(inner, offset, found),
        _ => {}
    }
}

fn consider_pattern(pattern: &ast::Pattern, offset: u32, found: &mut Option<Hit>) {
    match &pattern.kind {
        PatternKind::Path(path) if contains(path.span, offset) => {
            remember(found, Hit::Name { path: path.clone(), span: path.span });
        }
        PatternKind::Tuple(items) => {
            items.iter().for_each(|item| consider_pattern(item, offset, found))
        }
        PatternKind::Positional(_, items) => {
            items.iter().for_each(|item| consider_pattern(item, offset, found))
        }
        _ => {}
    }
}

fn consider_binders(binders: &[ast::Binder], offset: u32, found: &mut Option<Hit>) {
    for binder in binders {
        match &binder.domain {
            ast::Domain::In(set) => consider_expr(set, offset, found),
            ast::Domain::Type(ty) => consider_type(ty, offset, found),
        }
        if let PatternKind::Path(path) = &binder.pattern.kind
            && contains(path.span, offset)
        {
            remember(found, Hit::Name { path: path.clone(), span: path.span });
        }
    }
}

fn contains(span: Span, offset: u32) -> bool {
    span.lo <= offset && offset < span.hi
}

fn remember(found: &mut Option<Hit>, hit: Hit) {
    let replace = found.as_ref().is_none_or(|prev| {
        let width = hit.span().hi - hit.span().lo;
        let prev_width = prev.span().hi - prev.span().lo;
        width <= prev_width
    });
    if replace {
        *found = Some(hit);
    }
}

fn call_name(file: &ast::File, span: Span) -> bool {
    file.items.iter().any(|item| item_calls(item, span))
}

fn item_calls(item: &Item, span: Span) -> bool {
    match item {
        Item::Fn(function) => block_calls(&function.body, span),
        Item::Impl(impl_) => impl_.items.iter().any(|function| block_calls(&function.body, span)),
        Item::Const(constant) => {
            constant.value.as_ref().is_some_and(|value| expr_calls(value, span))
        }
        Item::Model(model) => model.entries.iter().any(|entry| match entry {
            ast::ModelEntry::Const { value, .. } | ast::ModelEntry::Set { value, .. } => {
                expr_calls(value, span)
            }
            _ => false,
        }),
        _ => false,
    }
}

fn block_calls(block: &ast::Block, span: Span) -> bool {
    block.stmts.iter().any(|stmt| match stmt {
        ast::Stmt::Let { value, .. }
        | ast::Stmt::Require { cond: value, .. }
        | ast::Stmt::RequireLet { value, .. } => expr_calls(value, span),
    }) || expr_calls(&block.tail, span)
}

fn expr_calls(expr: &Expr, span: Span) -> bool {
    let here = matches!(&expr.kind, ast::ExprKind::Call { callee, .. }
        if matches!(&callee.kind, ast::ExprKind::Path(path) if path.span == span));
    here || match &expr.kind {
        ast::ExprKind::Call { callee, args } => {
            expr_calls(callee, span) || args.iter().any(|arg| expr_calls(&arg.value, span))
        }
        ast::ExprKind::Block(block) | ast::ExprKind::Within { body: block, .. } => {
            block_calls(block, span)
        }
        ast::ExprKind::If { cond, then, otherwise } => {
            expr_calls(cond, span)
                || block_calls(then, span)
                || otherwise.as_ref().is_some_and(|expr| expr_calls(expr, span))
        }
        ast::ExprKind::Quant { body, .. } => block_calls(body, span),
        ast::ExprKind::Binary { lhs, rhs, .. } => expr_calls(lhs, span) || expr_calls(rhs, span),
        ast::ExprKind::Unary { operand, .. } => expr_calls(operand, span),
        _ => false,
    }
}

fn declaration_text(file: &ast::File, name: &str) -> Option<String> {
    for item in &file.items {
        match item {
            Item::Struct(struct_) if struct_.name.text == name => {
                return Some("Struct.".to_owned());
            }
            Item::Trait(trait_) if trait_.name.text == name => {
                return Some("Trait.".to_owned());
            }
            Item::Type(ty) if ty.name.text == name => {
                let kind = match &ty.def {
                    ast::TypeDef::Atoms => "Abstract type. A model gives its atoms.",
                    ast::TypeDef::Variant(_) => "Variant.",
                    ast::TypeDef::Alias(_) => "Type alias.",
                };
                return Some(kind.to_owned());
            }
            Item::Const(constant) if constant.name.text == name => {
                return Some("Constant.".to_owned());
            }
            Item::Fn(function) if function.name.text == name => {
                return Some(fn_prose(function));
            }
            Item::Impl(impl_) => {
                for function in &impl_.items {
                    if function.name.text == name
                        || format!("{}::{}", impl_.ty.text, function.name.text) == name
                    {
                        return Some(fn_prose(function));
                    }
                }
            }
            Item::Model(model) if model.name.text == name => return Some("Model.".to_owned()),
            Item::Spec(spec) if spec.name.text == name => return Some("Spec.".to_owned()),
            _ => {}
        }
    }
    None
}

fn fn_prose(function: &ast::FnItem) -> String {
    match function.kind {
        ast::FnKind::Action => {
            "Action. It yields the next state, or nothing where a guard fails.".to_owned()
        }
        ast::FnKind::Fn => "Function.".to_owned(),
    }
}

fn declaration_span(file: &ast::File, name: &str) -> Option<Span> {
    for item in &file.items {
        match item {
            Item::Struct(s) if s.name.text == name => return Some(s.name.span),
            Item::Trait(t) if t.name.text == name => return Some(t.name.span),
            Item::Type(t) if t.name.text == name => return Some(t.name.span),
            Item::Const(c) if c.name.text == name => return Some(c.name.span),
            Item::Fn(f) if f.name.text == name => return Some(f.name.span),
            Item::Model(m) if m.name.text == name => return Some(m.name.span),
            Item::Spec(s) if s.name.text == name => return Some(s.name.span),
            Item::Impl(impl_) => {
                for function in &impl_.items {
                    if function.name.text == name {
                        return Some(function.name.span);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn type_detail(program: &Program, def: &ir::TypeDef) -> String {
    match &def.kind {
        ir::TypeDefKind::Struct(fields) => {
            let shown: Vec<String> = fields
                .iter()
                .map(|field| format!("{}: {}", field.name, program.show(field.ty)))
                .collect();
            format!("Struct. {}", shown.join(", "))
        }
        ir::TypeDefKind::Variant(ctors) => {
            let names: Vec<_> = ctors.iter().map(|c| c.name.as_str()).collect();
            format!("Variant with constructors {}.", names.join(", "))
        }
        ir::TypeDefKind::Atoms(atoms) => format!("Atoms {}.", atoms.join(", ")),
        ir::TypeDefKind::Abstract => "Abstract type. A model gives its atoms.".to_owned(),
    }
}

fn symbol_of(item: &Item) -> Option<Symbol> {
    Some(match item {
        Item::Use(use_) => Symbol {
            name: use_.module.text(),
            detail: Some("use".to_owned()),
            kind: SymbolKind::Module,
            span: use_.span,
            selection: use_.module.span,
            children: Vec::new(),
        },
        Item::Const(constant) => Symbol {
            name: constant.name.text.clone(),
            detail: None,
            kind: SymbolKind::Constant,
            span: constant.span,
            selection: constant.name.span,
            children: Vec::new(),
        },
        Item::Type(ty) => Symbol {
            name: ty.name.text.clone(),
            detail: None,
            kind: match &ty.def {
                ast::TypeDef::Variant(_) => SymbolKind::Enum,
                ast::TypeDef::Atoms | ast::TypeDef::Alias(_) => SymbolKind::Type,
            },
            span: ty.span,
            selection: ty.name.span,
            children: variant_children(&ty.def),
        },
        Item::Struct(struct_) => Symbol {
            name: struct_.name.text.clone(),
            detail: None,
            kind: SymbolKind::Struct,
            span: struct_.span,
            selection: struct_.name.span,
            children: struct_
                .fields
                .iter()
                .map(|field| Symbol {
                    name: field.name.text.clone(),
                    detail: None,
                    kind: SymbolKind::Field,
                    span: field.span,
                    selection: field.name.span,
                    children: Vec::new(),
                })
                .collect(),
        },
        Item::Trait(trait_) => Symbol {
            name: trait_.name.text.clone(),
            detail: Some("trait".to_owned()),
            kind: SymbolKind::Type,
            span: trait_.span,
            selection: trait_.name.span,
            children: trait_
                .items
                .iter()
                .map(|m| Symbol {
                    name: m.name.text.clone(),
                    detail: Some(match m.kind {
                        ast::FnKind::Fn => "fn".to_owned(),
                        ast::FnKind::Action => "action".to_owned(),
                    }),
                    kind: SymbolKind::Function,
                    span: m.span,
                    selection: m.name.span,
                    children: Vec::new(),
                })
                .collect(),
        },
        Item::Impl(impl_) => Symbol {
            name: match &impl_.trait_path {
                Some(tr) => format!("{} for {}", tr.text(), impl_.ty.text),
                None => impl_.ty.text.clone(),
            },
            detail: Some("impl".to_owned()),
            kind: SymbolKind::Namespace,
            span: impl_.span,
            selection: impl_.ty.span,
            children: impl_.items.iter().filter_map(fn_symbol).collect(),
        },
        Item::Fn(function) => fn_symbol(function)?,
        Item::Model(model) => Symbol {
            name: model.name.text.clone(),
            detail: Some("model".to_owned()),
            kind: SymbolKind::Namespace,
            span: model.span,
            selection: model.name.span,
            children: Vec::new(),
        },
        Item::Spec(spec) => Symbol {
            name: spec.name.text.clone(),
            detail: Some("spec".to_owned()),
            kind: SymbolKind::Namespace,
            span: spec.span,
            selection: spec.name.span,
            children: Vec::new(),
        },
    })
}

fn fn_symbol(function: &ast::FnItem) -> Option<Symbol> {
    Some(Symbol {
        name: function.name.text.clone(),
        detail: Some(match function.kind {
            ast::FnKind::Action => "action".to_owned(),
            ast::FnKind::Fn => "fn".to_owned(),
        }),
        kind: SymbolKind::Function,
        span: function.span,
        selection: function.name.span,
        children: Vec::new(),
    })
}

fn variant_children(def: &ast::TypeDef) -> Vec<Symbol> {
    let ast::TypeDef::Variant(ctors) = def else { return Vec::new() };
    ctors
        .iter()
        .map(|ctor| Symbol {
            name: ctor.name.text.clone(),
            detail: None,
            kind: SymbolKind::EnumMember,
            span: ctor.span,
            selection: ctor.name.span,
            children: Vec::new(),
        })
        .collect()
}

struct ExprHit {
    body: BodyRef,
    ty: ir::Ty,
    span: ir::Span,
    kind: ExprId,
}

#[derive(Clone, Copy)]
enum BodyRef {
    Fn(u32),
    Action(u32),
    Const(u32),
}

enum ExprId {
    Local(u32),
    Const(u32),
    Call(u32),
    Builtin(String),
    Ctor { type_id: u32, index: u32 },
    Atom { type_id: u32, index: u32 },
    Other,
}

fn find_expr(program: &Program, span: Span, calls_only: bool) -> Option<ExprHit> {
    let mut found: Option<ExprHit> = None;
    let consider = |found: &mut Option<ExprHit>, body: BodyRef, expr: &ir::Expr| {
        let same = expr.span.file == 0 && expr.span.lo == span.lo && expr.span.hi == span.hi;
        let covers = expr.span.file == 0 && expr.span.lo <= span.lo && span.hi <= expr.span.hi;
        let call = matches!(
            expr.kind,
            ir::ExprKind::Call(..) | ir::ExprKind::Builtin(..) | ir::ExprKind::Ctor(..)
        );
        if calls_only && !(covers && call) || !calls_only && !same {
            return;
        }
        let take = found
            .as_ref()
            .is_none_or(|prev| expr.span.hi - expr.span.lo <= prev.span.hi - prev.span.lo);
        if take {
            *found = Some(ExprHit { body, ty: expr.ty, span: expr.span, kind: expr_id(expr) });
        }
    };
    for (index, function) in program.fns.iter().enumerate() {
        let body = BodyRef::Fn(index as u32);
        function.body.visit(&mut |expr| consider(&mut found, body, expr));
    }
    for (index, action) in program.actions.iter().enumerate() {
        let body = BodyRef::Action(index as u32);
        action.body.visit(&mut |expr| consider(&mut found, body, expr), &mut |_| {});
    }
    for (index, constant) in program.consts.iter().enumerate() {
        let Some(value) = &constant.value else { continue };
        let body = BodyRef::Const(index as u32);
        value.visit(&mut |expr| consider(&mut found, body, expr));
    }
    found
}

fn expr_id(expr: &ir::Expr) -> ExprId {
    match &expr.kind {
        ir::ExprKind::Local(id) => ExprId::Local(id.0),
        ir::ExprKind::Const(id) => ExprId::Const(id.0),
        ir::ExprKind::Call(id, _) => ExprId::Call(id.0),
        ir::ExprKind::Builtin(builtin, _) => ExprId::Builtin(builtin_name(builtin).to_owned()),
        ir::ExprKind::Ctor(id, index, _) => ExprId::Ctor { type_id: id.0, index: *index },
        ir::ExprKind::Atom(id, index) => ExprId::Atom { type_id: id.0, index: *index },
        _ => ExprId::Other,
    }
}

fn resolved_hit(program: &Program, entry: &str, hit: ExprHit) -> Resolved {
    let display_type = program.show(hit.ty);
    let ty = Some(display_type.clone());
    let locals = body_locals(program, &hit.body);
    match hit.kind {
        ExprId::Local(id) => {
            let local = locals.and_then(|locals| locals.get(id as usize));
            let name = local.map(|l| l.name.clone()).unwrap_or_else(|| "binding".to_owned());
            let def = local.map(|l| Definition {
                path: path_of(program, entry, l.span.file),
                span: Span { lo: l.span.lo, hi: l.span.hi },
            });
            Resolved {
                title: name,
                prose: value_of(&display_type),
                ty,
                defs: def.into_iter().collect(),
            }
        }
        ExprId::Const(id) => named(
            program.consts.get(id as usize).map(|c| (c.name.clone(), c.span)),
            "constant",
            ty,
            "Constant.",
            program,
            entry,
        ),
        ExprId::Call(id) => named(
            program.fns.get(id as usize).map(|f| (f.name.clone(), f.span)),
            "function",
            ty,
            "Function.",
            program,
            entry,
        ),
        ExprId::Builtin(name) => Resolved {
            title: name.clone(),
            ty,
            prose: explain::builtin_method(&name)
                .or_else(|| explain::builtin_call(&name))
                .unwrap_or("Built-in operation.")
                .to_owned(),
            defs: Vec::new(),
        },
        ExprId::Ctor { type_id, index } => {
            let ctor = program.types.get(type_id as usize).and_then(|def| match &def.kind {
                ir::TypeDefKind::Variant(ctors) => ctors.get(index as usize),
                _ => None,
            });
            named(
                ctor.map(|c| (c.name.clone(), c.span)),
                "constructor",
                ty,
                "Constructor.",
                program,
                entry,
            )
        }
        ExprId::Atom { type_id, index } => {
            let def = program.types.get(type_id as usize);
            let atom = def.and_then(|def| match &def.kind {
                ir::TypeDefKind::Atoms(names) => names.get(index as usize).cloned(),
                _ => None,
            });
            Resolved {
                title: atom.unwrap_or_else(|| "atom".to_owned()),
                ty,
                prose: "An atom of the model.".to_owned(),
                defs: def.map(|d| def_at(program, entry, d.span)).into_iter().collect(),
            }
        }
        ExprId::Other => Resolved {
            title: "expression".to_owned(),
            ty,
            prose: "The type the compiler gave this expression.".to_owned(),
            defs: Vec::new(),
        },
    }
}

fn named(
    found: Option<(String, ir::Span)>,
    fallback: &str,
    ty: Option<String>,
    prose: &str,
    program: &Program,
    entry: &str,
) -> Resolved {
    let (title, def) = match found {
        Some((name, span)) => (name, Some(def_at(program, entry, span))),
        None => (fallback.to_owned(), None),
    };
    Resolved { title, ty, prose: prose.to_owned(), defs: def.into_iter().collect() }
}

fn body_locals<'a>(program: &'a Program, body: &BodyRef) -> Option<&'a [ir::Local]> {
    match *body {
        BodyRef::Fn(index) => program.fns.get(index as usize).map(|f| f.locals.as_slice()),
        BodyRef::Action(index) => program.actions.get(index as usize).map(|a| a.locals.as_slice()),
        BodyRef::Const(index) => program.consts.get(index as usize).map(|c| c.locals.as_slice()),
    }
}

// Redirect the earlier searches through the real walker. The placeholders stay so the
// match in `resolve` reads in order; they delegate.
