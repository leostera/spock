//! Traits, opaque `any Trait` fields, multi-impl model expansion, and linearity (`&self` vs `self`).
//!
//! A trait declares an opaque interface of `fn`, `spec fn`, and `action` methods. A struct field
//! typed `any Net` hides the concrete implementing struct from actions and enforces linear threading
//! on `self`-consuming methods (while `&self` borrows read-only). When a model does not pin
//! `type Net = Concrete;`, the checker expands the model across every `impl Net` in scope,
//! monomorphizing each instance directly into `spock_ir` with zero IR or backend changes.

use std::collections::{HashMap, HashSet};

use spock_ir::{self as ir, ActionId, FnId, LocalId, Step, Ty, Type, TypeDefKind, TypeId};
use spock_syntax::{
    Diagnostic, Files, SourceRoot, Span,
    ast::{self, FnKind, Item, SelfMode, TypeExpr, TypeExprKind},
};

use super::{ActiveImpls, Body, Callable, Lowerer, R, TypeName, Unit, err};

/// Abstract opacity shape of a lowered expression or local.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Opaque {
    None,
    /// An opaque `any Trait` value (keyed by qualified trait name, e.g. `"Net"`).
    Trait(String),
    /// A tuple whose components may hold opaque trait values, e.g. `(any Net, Sent)`.
    Tuple(Vec<Opaque>),
}

impl Opaque {
    pub(super) fn is_opaque(&self) -> bool {
        match self {
            Opaque::None => false,
            Opaque::Trait(_) => true,
            Opaque::Tuple(items) => items.iter().any(Opaque::is_opaque),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct TraitMethodSig {
    pub is_spec: bool,
    pub kind: FnKind,
    pub self_mode: Option<SelfMode>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub ret_opaque: Opaque,
    /// Callable key of the bound implementation's method: `<Concrete as Trait>::method`.
    pub impl_key: String,
}

#[derive(Clone)]
pub(super) struct TraitImpl<'a> {
    pub unit: usize,
    pub ty_key: String,
    pub ty_id: TypeId,
    pub item: &'a ast::ImplItem,
}

pub(super) struct TraitDef<'a> {
    pub unit: usize,
    pub item: &'a ast::TraitItem,
    pub impls: Vec<TraitImpl<'a>>,
    pub bound: Option<TypeId>,
    pub bound_key: Option<String>,
    pub methods: HashMap<String, TraitMethodSig>,
}

/// Parses an expanded model name like `ring[Net<Node, Token>=GoodNet, Disk=CrashDisk]` into
/// `("ring", [("Net<Node, Token>", "GoodNet"), ("Disk", "CrashDisk")])`.
pub(crate) fn parse_model_spec(spec: &str) -> (&str, Vec<(&str, &str)>) {
    let Some((base, rest)) = spec.split_once('[') else {
        return (spec, Vec::new());
    };
    let Some(inner) = rest.strip_suffix(']') else {
        return (spec, Vec::new());
    };
    let mut bindings = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '<' | '(' => depth += 1,
            '>' | ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let part = inner[start..i].trim();
                if let Some((tr, imp)) = part.split_once('=') {
                    bindings.push((tr.trim(), imp.trim()));
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if let Some((tr, imp)) = tail.split_once('=') {
        bindings.push((tr.trim(), imp.trim()));
    }
    (base, bindings)
}

/// Expands a file's models across all implementations of unpinned `any Trait` fields in `file`
/// and any modules it `use`s under `root`. Falls back to single-file expansion if a `use`d file
/// cannot be read (so lowering reports the `use` diagnostic per model as usual).
pub(crate) fn expand_models_graph(
    file: &ast::File,
    path: &str,
    root: &SourceRoot,
    files: &dyn Files,
) -> Vec<String> {
    let Ok(graph) = crate::files::read_graph(file, path, root, files) else {
        return expand_models(file);
    };
    let Ok(units) = super::units(file, path, &graph) else {
        return expand_models(file);
    };
    expand_models_units(&units)
}

/// Expands a file's models across all in-file implementations of any unpinned `any Trait` fields
/// referenced by each model's state struct.
pub(crate) fn expand_models(file: &ast::File) -> Vec<String> {
    let single = Unit {
        file,
        path: String::new(),
        index: 0,
        prefix: String::new(),
        used: None,
        uses: HashMap::new(),
        imported_items: HashMap::new(),
        active_impls: ActiveImpls::All,
    };
    expand_models_units(&[single])
}

fn qualify_in_units(units: &[Unit<'_>], start: usize, path: &ast::Path) -> String {
    let mut unit = start;
    let mut rest = path.segments.as_slice();
    while rest.len() > 1
        && let Some(&child) = units[unit].uses.get(&rest[0].text)
    {
        unit = child;
        rest = &rest[1..];
    }
    if let Some((first, tail)) = rest.split_first()
        && let Some((target, orig)) = units[unit].imported_items.get(&first.text)
    {
        let mut segs = Vec::with_capacity(1 + tail.len());
        segs.push(orig.as_str());
        segs.extend(tail.iter().map(|s| s.text.as_str()));
        return format!("{}{}", units[*target].prefix, segs.join("::"));
    }
    let text: Vec<&str> = rest.iter().map(|s| s.text.as_str()).collect();
    format!("{}{}", units[unit].prefix, text.join("::"))
}

pub(super) fn ast_type_label(units: &[Unit<'_>], unit: usize, t: &TypeExpr) -> String {
    match &t.kind {
        TypeExprKind::Path(path, args) => {
            let base = if path.segments.len() == 1
                && matches!(
                    path.last().text.as_str(),
                    "Bool" | "Int" | "Nat" | "Set" | "Seq" | "Option" | "Map"
                ) {
                path.last().text.clone()
            } else {
                qualify_in_units(units, unit, path)
            };
            if args.is_empty() {
                base
            } else {
                let inner: Vec<String> =
                    args.iter().map(|a| ast_type_label(units, unit, a)).collect();
                format!("{base}<{}>", inner.join(", "))
            }
        }
        TypeExprKind::AnyTrait(path, args) => {
            let base = qualify_in_units(units, unit, path);
            if args.is_empty() {
                format!("any {base}")
            } else {
                let inner: Vec<String> =
                    args.iter().map(|a| ast_type_label(units, unit, a)).collect();
                format!("any {base}<{}>", inner.join(", "))
            }
        }
        TypeExprKind::Tuple(items) => {
            let inner: Vec<String> = items.iter().map(|a| ast_type_label(units, unit, a)).collect();
            format!("({})", inner.join(", "))
        }
        TypeExprKind::Range { .. } => "Range".to_owned(),
        TypeExprKind::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(|p| ast_type_label(units, unit, p)).collect();
            format!("fn({}) -> {}", ps.join(", "), ast_type_label(units, unit, ret))
        }
    }
}

fn expand_models_units(units: &[Unit<'_>]) -> Vec<String> {
    // base_trait_key -> list of (imp_unit, impl_item, short_ty_key)
    let mut impls_by_trait: HashMap<String, Vec<(usize, &ast::ImplItem, String)>> = HashMap::new();
    let mut structs: HashMap<String, (usize, &ast::StructItem)> = HashMap::new();
    let mut specs: HashMap<String, (usize, &ast::SpecItem)> = HashMap::new();
    let mut fn_rets: HashMap<String, (usize, &TypeExpr)> = HashMap::new();
    let mut model_map: HashMap<&str, &ast::ModelItem> = HashMap::new();
    let mut model_list: Vec<&ast::ModelItem> = Vec::new();

    for (u_idx, unit) in units.iter().enumerate() {
        let q = |name: &str| format!("{}{name}", unit.prefix);
        for item in &unit.file.items {
            match item {
                Item::Struct(s) => {
                    structs.insert(q(&s.name.text), (u_idx, s));
                }
                Item::Spec(s) => {
                    specs.insert(q(&s.name.text), (u_idx, s));
                }
                Item::Model(m) if u_idx == 0 => {
                    model_map.insert(m.name.text.as_str(), m);
                    model_list.push(m);
                }
                Item::Fn(f) => {
                    fn_rets.insert(q(&f.name.text), (u_idx, &f.ret));
                }
                Item::Impl(i) => {
                    if let Some(tr) = &i.trait_path {
                        if unit.active_impls.allows(&i.ty.text) {
                            let tr_key = qualify_in_units(units, u_idx, tr);
                            impls_by_trait.entry(tr_key).or_default().push((
                                u_idx,
                                i,
                                q(&i.ty.text),
                            ));
                        }
                    } else {
                        for f in &i.items {
                            fn_rets.insert(
                                q(&format!("{}::{}", i.ty.text, f.name.text)),
                                (u_idx, &f.ret),
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    if impls_by_trait.is_empty() {
        return model_list.into_iter().map(|m| m.name.text.clone()).collect();
    }

    let mut out = Vec::new();
    for m in model_list {
        let (init_expr, pinned) = resolve_model_traits(units, m, &model_map, &specs);
        // Each entry is `(display_key, base_key, arg_labels)`.
        let mut used_traits: Vec<(String, String, Vec<String>)> = Vec::new();
        if let Some((init_unit, init_expr)) = init_expr {
            let root_struct = match &init_expr.kind {
                ast::ExprKind::Path(path) => {
                    let qpath = qualify_in_units(units, init_unit, path);
                    fn_rets
                        .get(&qpath)
                        .and_then(|(ru, ret)| match &ret.kind {
                            TypeExprKind::Path(p, _) => Some(qualify_in_units(units, *ru, p)),
                            _ => None,
                        })
                        .or_else(|| qpath.rsplit_once("::").map(|(prefix, _)| prefix.to_owned()))
                }
                ast::ExprKind::GenericPath { path, .. } => {
                    Some(qualify_in_units(units, init_unit, path))
                }
                _ => None,
            };
            if let Some(name) = root_struct {
                let mut seen_structs = HashSet::new();
                collect_struct_traits(units, &name, &structs, &mut seen_structs, &mut used_traits);
            }
        }
        let unpinned: Vec<(String, Vec<String>)> = used_traits
            .into_iter()
            .filter(|(disp, base, _)| !pinned.contains(disp) && !pinned.contains(base))
            .map(|(disp, base, arg_labels)| {
                let matching: Vec<String> = impls_by_trait
                    .get(&base)
                    .map(|list| {
                        list.iter()
                            .filter(|(iu, imp, _)| impl_matches_ast(units, *iu, imp, &arg_labels))
                            .map(|(_, _, ty_key)| ty_key.clone())
                            .collect()
                    })
                    .unwrap_or_default();
                (disp, matching)
            })
            .collect();
        if unpinned.is_empty() || unpinned.iter().any(|(_, list)| list.is_empty()) {
            out.push(m.name.text.clone());
            continue;
        }
        let mut combos: Vec<Vec<(String, String)>> = vec![Vec::new()];
        for (tr, impls) in unpinned {
            let mut next = Vec::with_capacity(combos.len() * impls.len());
            for combo in &combos {
                for imp in &impls {
                    let mut c = combo.clone();
                    c.push((tr.clone(), imp.clone()));
                    next.push(c);
                }
            }
            combos = next;
        }
        for combo in combos {
            let suffix: Vec<String> = combo.into_iter().map(|(t, i)| format!("{t}={i}")).collect();
            out.push(format!("{}[{}]", m.name.text, suffix.join(", ")));
        }
    }
    out
}

fn impl_matches_ast(
    units: &[Unit<'_>],
    imp_unit: usize,
    imp: &ast::ImplItem,
    arg_labels: &[String],
) -> bool {
    if imp.trait_args.len() != arg_labels.len() {
        return false;
    }
    let params: HashSet<&str> = imp.type_params.iter().map(|p| p.text.as_str()).collect();
    let mut bound: HashMap<&str, &str> = HashMap::new();
    for (pat, actual) in imp.trait_args.iter().zip(arg_labels.iter()) {
        if let TypeExprKind::Path(p, pargs) = &pat.kind
            && p.segments.len() == 1
            && pargs.is_empty()
            && params.contains(p.last().text.as_str())
        {
            let name = p.last().text.as_str();
            if let Some(&prev) = bound.get(name)
                && prev != actual.as_str()
            {
                return false;
            }
            bound.insert(name, actual.as_str());
        } else {
            let pat_label = ast_type_label(units, imp_unit, pat);
            if pat_label != *actual {
                return false;
            }
        }
    }
    true
}

fn resolve_model_traits<'a>(
    units: &[Unit<'a>],
    model: &'a ast::ModelItem,
    models: &HashMap<&'a str, &'a ast::ModelItem>,
    specs: &HashMap<String, (usize, &'a ast::SpecItem)>,
) -> (Option<(usize, &'a ast::Expr)>, HashSet<String>) {
    let mut chain = Vec::new();
    let mut seen = HashSet::new();
    let mut cur = Some(model);
    while let Some(m) = cur {
        if !seen.insert(m.name.text.as_str()) {
            break;
        }
        chain.push(m);
        cur = m.base.as_ref().and_then(|b| models.get(b.text.as_str()).copied());
    }
    chain.reverse();
    let mut init_expr: Option<(usize, &'a ast::Expr)> = None;
    let mut pinned: HashSet<String> = HashSet::new();
    for m in chain {
        for entry in &m.entries {
            match entry {
                ast::ModelEntry::Type { ty, ty_args, .. } => {
                    let base = qualify_in_units(units, 0, ty);
                    if ty_args.is_empty() {
                        pinned.insert(base);
                    } else {
                        let args: Vec<String> =
                            ty_args.iter().map(|a| ast_type_label(units, 0, a)).collect();
                        pinned.insert(format!("{base}<{}>", args.join(", ")));
                    }
                }
                ast::ModelEntry::Set { key, value, .. } if key.text == "init" => {
                    init_expr = Some((0, value));
                }
                ast::ModelEntry::Spec { spec, .. } => {
                    let qspec = qualify_in_units(units, 0, spec);
                    if let Some((su, sp)) = specs.get(&qspec) {
                        for se in &sp.entries {
                            if let ast::ModelEntry::Set { key, value, .. } = se
                                && key.text == "init"
                            {
                                init_expr = Some((*su, value));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    (init_expr, pinned)
}

fn collect_struct_traits<'a>(
    units: &[Unit<'a>],
    name: &str,
    structs: &HashMap<String, (usize, &'a ast::StructItem)>,
    seen: &mut HashSet<String>,
    out: &mut Vec<(String, String, Vec<String>)>,
) {
    if !seen.insert(name.to_owned()) {
        return;
    }
    let Some((u_idx, s)) = structs.get(name) else { return };
    for f in &s.fields {
        collect_type_traits(units, *u_idx, &f.ty, structs, seen, out);
    }
}

fn collect_type_traits<'a>(
    units: &[Unit<'a>],
    unit: usize,
    ty: &'a TypeExpr,
    structs: &HashMap<String, (usize, &'a ast::StructItem)>,
    seen: &mut HashSet<String>,
    out: &mut Vec<(String, String, Vec<String>)>,
) {
    match &ty.kind {
        TypeExprKind::AnyTrait(path, args) => {
            let base = qualify_in_units(units, unit, path);
            let arg_labels: Vec<String> =
                args.iter().map(|a| ast_type_label(units, unit, a)).collect();
            let disp = if arg_labels.is_empty() {
                base.clone()
            } else {
                format!("{base}<{}>", arg_labels.join(", "))
            };
            if !out.iter().any(|(d, _, _)| d == &disp) {
                out.push((disp, base, arg_labels));
            }
        }
        TypeExprKind::Path(path, args) => {
            let qname = qualify_in_units(units, unit, path);
            collect_struct_traits(units, &qname, structs, seen, out);
            for a in args {
                collect_type_traits(units, unit, a, structs, seen, out);
            }
        }
        TypeExprKind::Tuple(items) => {
            for i in items {
                collect_type_traits(units, unit, i, structs, seen, out);
            }
        }
        TypeExprKind::Range { .. } => {}
        TypeExprKind::Fn { params, ret } => {
            for p in params {
                collect_type_traits(units, unit, p, structs, seen, out);
            }
            collect_type_traits(units, unit, ret, structs, seen, out);
        }
    }
}

pub(super) fn trait_impl_key(ty_key: &str, trait_key: &str, method: &str) -> String {
    format!("<{ty_key} as {trait_key}>::{method}")
}

impl<'a> Lowerer<'a> {
    /// Registers every `trait` item across all units (generic traits go to `generic_traits`).
    pub(super) fn declare_traits(&mut self) -> R<()> {
        for unit in 0..self.units.len() {
            self.in_unit(unit, |this| {
                let file = this.unit().file;
                for item in &file.items {
                    let Item::Trait(tr) = item else { continue };
                    let key = this.q(&tr.name.text);
                    if this.traits.contains_key(&key)
                        || this.generic_traits.contains_key(&key)
                        || this.types.contains_key(&key)
                        || this.generic_types.contains_key(&key)
                        || this.generic_structs.contains_key(&key)
                    {
                        return err(tr.name.span, format!("{key} is declared twice"));
                    }
                    let mut seen_methods = HashSet::new();
                    for m in &tr.items {
                        if !seen_methods.insert(m.name.text.as_str()) {
                            return err(
                                m.name.span,
                                format!("trait {} declares {} twice", tr.name.text, m.name.text),
                            );
                        }
                    }
                    if !tr.type_params.is_empty() {
                        let mut seen_params = HashSet::new();
                        for p in &tr.type_params {
                            if !seen_params.insert(p.text.as_str()) {
                                return err(
                                    p.span,
                                    format!("type parameter {} is declared twice", p.text),
                                );
                            }
                        }
                        this.generic_traits.insert(key, (tr, unit));
                    } else {
                        this.traits.insert(
                            key,
                            TraitDef {
                                unit,
                                item: tr,
                                impls: Vec::new(),
                                bound: None,
                                bound_key: None,
                                methods: HashMap::new(),
                            },
                        );
                    }
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    /// Collects all `impl Trait for Struct` items across all units and binds each trait to the
    /// concrete struct chosen by the model (pinned `type Trait = Concrete;`, expanded
    /// `[Trait=Concrete]`, sole implementation, or an abstract placeholder when checking
    /// declarations without a model).
    pub(super) fn bind_traits(&mut self) -> R<()> {
        // 1. Collect all `impl Trait for Type` blocks (and register generic trait impl templates).
        for unit in 0..self.units.len() {
            self.in_unit(unit, |this| {
                let file = this.unit().file;
                for item in &file.items {
                    let Item::Impl(imp) = item else { continue };
                    let Some(trait_path) = &imp.trait_path else { continue };
                    let trait_key = this.qualify(trait_path);
                    if this.generic_traits.contains_key(&trait_key) {
                        this.generic_trait_impls.entry(trait_key).or_default().push((unit, imp));
                        continue;
                    }
                    if !imp.type_params.is_empty() || !imp.trait_args.is_empty() {
                        return err(
                            trait_path.span,
                            format!("trait {} takes no type arguments", trait_path.text()),
                        );
                    }
                    if !this.traits.contains_key(&trait_key) {
                        return err(
                            trait_path.span,
                            format!("there's no trait {}", trait_path.text()),
                        );
                    }
                    let ty_key = this.q(&imp.ty.text);
                    let Some(TypeName::Def(ty_id)) = this.types.get(&ty_key).copied() else {
                        return err(imp.ty.span, format!("there's no struct {}", imp.ty.text));
                    };
                    if !matches!(this.program.def(ty_id).kind, TypeDefKind::Struct(_)) {
                        return err(
                            imp.ty.span,
                            format!("only structs can implement a trait, not {}", imp.ty.text),
                        );
                    }
                    let def = this.traits.get_mut(&trait_key).expect("trait exists");
                    if def.impls.iter().any(|existing| existing.ty_id == ty_id) {
                        return err(
                            imp.span,
                            format!("{} already implements {}", imp.ty.text, trait_path.text()),
                        );
                    }
                    def.impls.push(TraitImpl { unit, ty_key, ty_id, item: imp });
                }
                Ok(())
            })?;
        }

        // 2. Validate model `type Trait = Target;` pins.
        let entries = self.model.as_ref().map(|m| m.entries.clone()).unwrap_or_default();
        let mut pins: HashMap<String, (&'a TypeExpr, Span)> = HashMap::new();
        for entry in entries {
            if let ast::ModelEntry::Type { ty, ty_args, target, span } = entry {
                let key = self.in_unit(0, |this| Ok(this.qualify(ty)))?;
                if self.generic_traits.contains_key(&key) {
                    // Validated and applied when each generic trait instance is instantiated.
                    continue;
                }
                if !ty_args.is_empty() || !self.traits.contains_key(&key) {
                    return err(
                        ty.span,
                        format!(
                            "{} isn't a trait (to give an abstract type atoms, write `type {} = {{..}};`)",
                            ty.text(),
                            ty.text()
                        ),
                    );
                }
                pins.insert(key, (target, *span));
            }
        }

        // 3. Validate `[Trait=Impl]` model-name bindings.
        let name_bindings = self.trait_bindings.clone();
        for tr_name in name_bindings.keys() {
            let base = tr_name.split_once('<').map(|(b, _)| b).unwrap_or(tr_name.as_str());
            if !self.traits.contains_key(tr_name) && !self.generic_traits.contains_key(base) {
                return err(Span::default(), format!("there's no trait {tr_name}"));
            }
        }

        // 4. Bind each trait to its selected concrete struct (if resolvable).
        let trait_keys: Vec<String> = self.traits.keys().cloned().collect();
        for key in trait_keys {
            if let Some((target, span)) = pins.get(&key).copied() {
                let target_ty = self.in_unit(0, |this| this.ty(target))?;
                let Type::Def(ty_id) = *self.program.ty(target_ty) else {
                    return err(
                        span,
                        format!("{} must be a struct implementing {key}", self.show(target_ty)),
                    );
                };
                let def = self.traits.get_mut(&key).expect("trait");
                let Some(found) = def.impls.iter().find(|i| i.ty_id == ty_id) else {
                    return err(
                        span,
                        format!("{} does not implement trait {key}", self.program.def(ty_id).name),
                    );
                };
                def.bound = Some(ty_id);
                def.bound_key = Some(found.ty_key.clone());
            } else if let Some(impl_name) = name_bindings.get(&key) {
                let def = self.traits.get_mut(&key).expect("trait");
                let Some(found) = def.impls.iter().find(|i| i.ty_key == *impl_name) else {
                    let avail: Vec<&str> = def.impls.iter().map(|i| i.ty_key.as_str()).collect();
                    return err(
                        Span::default(),
                        format!(
                            "{impl_name} does not implement trait {key}; implementations are {}",
                            avail.join(", ")
                        ),
                    );
                };
                def.bound = Some(found.ty_id);
                def.bound_key = Some(found.ty_key.clone());
            } else {
                let active: Vec<TraitImpl<'a>> = self.traits[&key]
                    .impls
                    .iter()
                    .filter(|i| self.units[i.unit].active_impls.allows(&i.item.ty.text))
                    .cloned()
                    .collect();
                if active.len() == 1 {
                    let only = active[0].clone();
                    let def = self.traits.get_mut(&key).expect("trait");
                    def.bound = Some(only.ty_id);
                    def.bound_key = Some(only.ty_key);
                } else if self.allow_abstract && active.is_empty() {
                    // Authoring without a model: synthesize an abstract placeholder so trait
                    // callers typecheck cleanly even before any `impl` is written.
                    let span = self.traits[&key].item.span;
                    let id = TypeId(self.program.types.len() as u32);
                    self.program.types.push(ir::TypeDef {
                        name: format!("any {key}"),
                        kind: TypeDefKind::Abstract,
                        span: self.sp(span),
                    });
                    let def = self.traits.get_mut(&key).expect("trait");
                    def.bound = Some(id);
                } else if self.allow_abstract && !active.is_empty() {
                    let first = active[0].clone();
                    let def = self.traits.get_mut(&key).expect("trait");
                    def.bound = Some(first.ty_id);
                    def.bound_key = Some(first.ty_key);
                }
            }
        }
        Ok(())
    }

    /// Resolves `any Trait` or `any Trait<..>` in type position to the concrete bound struct's `Ty`.
    pub(super) fn resolve_any_trait(
        &mut self,
        path: &ast::Path,
        args: &[TypeExpr],
        span: Span,
    ) -> R<Ty> {
        let key = self.qualify(path);
        if !args.is_empty() || self.generic_traits.contains_key(&key) {
            let (_, ty) = self.instantiate_generic_trait(path, args, span)?;
            return Ok(ty);
        }
        let Some(def) = self.traits.get(&key) else {
            return err(path.span, format!("there's no trait {}", path.text()));
        };
        if let Some(id) = def.bound {
            return Ok(self.intern(Type::Def(id)));
        }
        let active: Vec<&TraitImpl<'a>> = def
            .impls
            .iter()
            .filter(|i| self.units[i.unit].active_impls.allows(&i.item.ty.text))
            .collect();
        if active.is_empty() {
            return err(span, format!("trait {} has no implementations in scope", path.text()));
        }
        let choices: Vec<String> = active.iter().map(|i| format!("{key}={}", i.ty_key)).collect();
        let model_name = self.model.as_ref().map(|m| m.name.text.as_str()).unwrap_or("model");
        err(
            span,
            format!(
                "trait {} has multiple implementations; choose one with `--model {model_name}[{}]` or pin `type {key} = ..;`",
                path.text(),
                choices.join("` / `")
            ),
        )
    }

    /// Computes the abstract `Opaque` shape of a `TypeExpr`, treating `Self` as `self_opaque`.
    pub(super) fn type_expr_opaque(&mut self, t: &TypeExpr, self_opaque: Option<&str>) -> Opaque {
        match &t.kind {
            TypeExprKind::AnyTrait(path, args) => {
                if args.is_empty() {
                    Opaque::Trait(self.qualify(path))
                } else if let Ok((inst_key, _)) = self.instantiate_generic_trait(path, args, t.span)
                {
                    Opaque::Trait(inst_key)
                } else {
                    Opaque::Trait(self.qualify(path))
                }
            }
            TypeExprKind::Path(path, args)
                if path.segments.len() == 1 && args.is_empty() && path.last().text == "Self" =>
            {
                match self_opaque {
                    Some(tr) => Opaque::Trait(tr.to_owned()),
                    None => Opaque::None,
                }
            }
            TypeExprKind::Tuple(items) => {
                let parts: Vec<Opaque> =
                    items.iter().map(|i| self.type_expr_opaque(i, self_opaque)).collect();
                if parts.iter().any(Opaque::is_opaque) {
                    Opaque::Tuple(parts)
                } else {
                    Opaque::None
                }
            }
            _ => Opaque::None,
        }
    }

    /// Rejects `any Trait` inside containers (`Set`, `Map`, `Seq`, `Option`) or variant payloads
    /// where linear/opaque values could be duplicated or inspected.
    pub(super) fn forbid_any_trait_nested(&self, t: &TypeExpr, where_ctx: &str) -> R<()> {
        if self.traits.is_empty() && self.generic_traits.is_empty() {
            return Ok(());
        }
        let mut stack = vec![t];
        while let Some(cur) = stack.pop() {
            match &cur.kind {
                TypeExprKind::AnyTrait(path, _) => {
                    return err(
                        cur.span,
                        format!(
                            "`any {}` cannot appear inside {where_ctx}; store it directly in a struct field",
                            path.text()
                        ),
                    );
                }
                TypeExprKind::Path(_, args) | TypeExprKind::Tuple(args) => {
                    stack.extend(args.iter());
                }
                TypeExprKind::Range { .. } => {}
                TypeExprKind::Fn { params, ret } => {
                    stack.extend(params.iter());
                    stack.push(ret);
                }
            }
        }
        Ok(())
    }

    /// Declares trait method signatures and verifies every `impl Trait for Struct` conforms to
    /// its trait (even non-selected impls, so broken impls are always caught).
    pub(super) fn check_trait_impls(&mut self) -> R<()> {
        let trait_keys: Vec<String> = self.traits.keys().cloned().collect();
        for trait_key in trait_keys {
            let (trait_unit, trait_item, impls, bound_id, bound_key) = {
                let def = &self.traits[&trait_key];
                if !def.item.type_params.is_empty() {
                    // Generic trait instances are checked and populated during instantiation.
                    continue;
                }
                (def.unit, def.item, def.impls.clone(), def.bound, def.bound_key.clone())
            };

            // Verify every `impl Trait for Concrete` against `trait_item`.
            for imp in &impls {
                let impl_ty = self.intern(Type::Def(imp.ty_id));
                // Lower expected trait method signatures with `Self = impl_ty`.
                struct ExpectedMethod {
                    kind: FnKind,
                    is_spec: bool,
                    self_mode: Option<SelfMode>,
                    params: Vec<Ty>,
                    ret: Ty,
                }
                let mut expected: HashMap<String, ExpectedMethod> = HashMap::new();
                self.in_unit(trait_unit, |this| {
                    let prev_self = this.self_ty.replace(impl_ty);
                    let res = (|| {
                        for m in &trait_item.items {
                            let mut params = Vec::new();
                            if m.self_param.is_some() {
                                params.push(impl_ty);
                            }
                            for p in &m.params {
                                params.push(this.ty(&p.ty)?);
                            }
                            let ret = this.ty(&m.ret)?;
                            expected.insert(
                                m.name.text.clone(),
                                ExpectedMethod {
                                    kind: m.kind,
                                    is_spec: m.is_spec,
                                    self_mode: m.self_param.map(|s| s.mode),
                                    params,
                                    ret,
                                },
                            );
                        }
                        Ok(())
                    })();
                    this.self_ty = prev_self;
                    res
                })?;

                let mut implemented = HashSet::new();
                self.in_unit(imp.unit, |this| {
                    for f in &imp.item.items {
                        let mname = &f.name.text;
                        let Some(exp) = expected.get(mname) else {
                            return err(
                                f.name.span,
                                format!("`{mname}` is not a member of trait `{trait_key}`"),
                            );
                        };
                        implemented.insert(mname.clone());
                        if f.kind != exp.kind {
                            let want = if exp.kind == FnKind::Action { "action" } else { "fn" };
                            return err(
                                f.name.span,
                                format!(
                                    "`{mname}` in `impl {trait_key} for {}` must be `{want}`",
                                    imp.ty_key
                                ),
                            );
                        }
                        if f.is_spec != exp.is_spec {
                            let msg = if exp.is_spec {
                                format!(
                                    "`{mname}` in `impl {trait_key} for {}` must be `spec fn`",
                                    imp.ty_key
                                )
                            } else {
                                format!(
                                    "`{mname}` is not a `spec fn` in trait `{trait_key}`"
                                )
                            };
                            return err(f.name.span, msg);
                        }
                        let got_self = f.self_param.map(|s| s.mode);
                        if got_self != exp.self_mode {
                            let desc = |m: Option<SelfMode>| match m {
                                None => "no `self`",
                                Some(SelfMode::Move) => "`self`",
                                Some(SelfMode::Borrow) => "`&self`",
                            };
                            return err(
                                f.name.span,
                                format!(
                                    "`{mname}` in `impl {trait_key} for {}` expects {}, found {}",
                                    imp.ty_key,
                                    desc(exp.self_mode),
                                    desc(got_self)
                                ),
                            );
                        }
                        let key = trait_impl_key(&imp.ty_key, &trait_key, mname);
                        let (got_params, got_ret) = match this.callables.get(&key) {
                            Some(Callable::Fn { params, ret, .. })
                            | Some(Callable::Action { params, ret, .. }) => {
                                (params.clone(), *ret)
                            }
                            _ => {
                                return err(
                                    f.name.span,
                                    format!("`{mname}` in `impl {trait_key}` cannot return a formula"),
                                );
                            }
                        };
                        if got_params.len() != exp.params.len() {
                            return err(
                                f.name.span,
                                format!(
                                    "`{mname}` in `impl {trait_key} for {}` takes {} parameters, trait expects {}",
                                    imp.ty_key,
                                    got_params.len(),
                                    exp.params.len()
                                ),
                            );
                        }
                        for (gp, ep) in got_params.iter().zip(exp.params.iter()) {
                            if gp != ep {
                                return err(
                                    f.name.span,
                                    format!(
                                        "parameter type mismatch in `{mname}`: trait `{trait_key}` expects {}, found {}",
                                        this.show(*ep),
                                        this.show(*gp)
                                    ),
                                );
                            }
                        }
                        if got_ret != exp.ret {
                            return err(
                                f.ret.span,
                                format!(
                                    "return type mismatch in `{mname}`: trait `{trait_key}` expects {}, found {}",
                                    this.show(exp.ret),
                                    this.show(got_ret)
                                ),
                            );
                        }
                    }
                    for m in &trait_item.items {
                        if !implemented.contains(&m.name.text) {
                            return err(
                                imp.item.span,
                                format!(
                                    "`impl {trait_key} for {}` is missing `{}`",
                                    imp.ty_key, m.name.text
                                ),
                            );
                        }
                    }
                    Ok(())
                })?;
            }

            // Populate `methods` table for the bound implementation (used for dispatch & opacity).
            if let Some(bound_id) = bound_id {
                let bound_ty = self.intern(Type::Def(bound_id));
                let mut methods = HashMap::new();
                self.in_unit(trait_unit, |this| {
                    let prev_self = this.self_ty.replace(bound_ty);
                    let res = (|| {
                        for m in &trait_item.items {
                            let mut params = Vec::new();
                            if m.self_param.is_some() {
                                params.push(bound_ty);
                            }
                            for p in &m.params {
                                params.push(this.ty(&p.ty)?);
                            }
                            let ret = this.ty(&m.ret)?;
                            let ret_opaque = this.type_expr_opaque(&m.ret, Some(&trait_key));
                            let impl_key = bound_key
                                .as_deref()
                                .map(|bk| trait_impl_key(bk, &trait_key, &m.name.text))
                                .unwrap_or_default();
                            methods.insert(
                                m.name.text.clone(),
                                TraitMethodSig {
                                    is_spec: m.is_spec,
                                    kind: m.kind,
                                    self_mode: m.self_param.map(|s| s.mode),
                                    params,
                                    ret,
                                    ret_opaque,
                                    impl_key,
                                },
                            );
                        }
                        Ok(())
                    })();
                    this.self_ty = prev_self;
                    res
                })?;
                self.traits.get_mut(&trait_key).expect("trait").methods = methods;
            }
        }
        Ok(())
    }

    /// Resolves `ConcreteStruct::method` or `concrete_val.method(...)` against trait
    /// implementations of `ty_key` when no inherent method exists.
    pub(super) fn concrete_trait_callable(
        &self,
        ty_key: &str,
        method: &str,
        span: Span,
    ) -> R<Option<Callable<'a>>> {
        let mut found: Vec<(&str, Callable<'a>)> = Vec::new();
        for (trait_key, def) in &self.traits {
            if !def.impls.iter().any(|imp| imp.ty_key == ty_key) {
                continue;
            }
            let key = trait_impl_key(ty_key, trait_key, method);
            if let Some(c) = self.callables.get(&key) {
                found.push((trait_key.as_str(), c.clone()));
            }
        }
        match found.len() {
            0 => Ok(None),
            1 => Ok(Some(found.into_iter().next().expect("one").1)),
            _ => {
                let names: Vec<&str> = found.into_iter().map(|(t, _)| t).collect();
                err(
                    span,
                    format!(
                        "`{ty_key}::{method}` is implemented by multiple traits ({})",
                        names.join(", ")
                    ),
                )
            }
        }
    }

    /// Computes the `Opaque` shape of a lowered expression in `b`.
    pub(super) fn expr_opaque(&self, b: &Body, e: &ir::Expr) -> Opaque {
        if self.field_opaque.is_empty()
            && b.local_opaque.is_empty()
            && self.fn_ret_opaque.is_empty()
        {
            return Opaque::None;
        }
        crate::grow_stack(|| match &e.kind {
            ir::ExprKind::Local(id) => b.local_opaque.get(id).cloned().unwrap_or(Opaque::None),
            ir::ExprKind::Field(base, field_idx) => {
                if let Type::Def(struct_id) = *self.program.ty(base.ty)
                    && let Some(tr) = self.field_opaque.get(&(struct_id, *field_idx))
                {
                    return Opaque::Trait(tr.clone());
                }
                Opaque::None
            }
            ir::ExprKind::Component(base, idx) => match self.expr_opaque(b, base) {
                Opaque::Tuple(mut items) if (*idx as usize) < items.len() => {
                    items.swap_remove(*idx as usize)
                }
                _ => Opaque::None,
            },
            ir::ExprKind::Tuple(items) => {
                let parts: Vec<Opaque> = items.iter().map(|i| self.expr_opaque(b, i)).collect();
                if parts.iter().any(Opaque::is_opaque) {
                    Opaque::Tuple(parts)
                } else {
                    Opaque::None
                }
            }
            ir::ExprKind::Call(fn_id, _) => {
                self.fn_ret_opaque.get(fn_id).cloned().unwrap_or(Opaque::None)
            }
            ir::ExprKind::If { then, .. } => self.expr_opaque(b, then),
            ir::ExprKind::Match { arms, .. } => {
                arms.first().map(|(_, arm)| self.expr_opaque(b, arm)).unwrap_or(Opaque::None)
            }
            _ => Opaque::None,
        })
    }

    /// Propagates `spec fn` usage across the function call graph (including defunctionalized
    /// closure and fn-ref arms) and rejects any `action` that calls or constructs one.
    pub(super) fn check_spec_fn_isolation(&self) -> R<()> {
        if self.spec_fns.is_empty() {
            return Ok(());
        }
        let mut reaches_spec = self.spec_fns.clone();
        let mut spec_ctors: HashSet<(TypeId, u32)> = HashSet::new();
        loop {
            let mut changed = false;
            for (idx, f) in self.program.fns.iter().enumerate() {
                let id = FnId(idx as u32);
                if f.name.starts_with("__apply_") {
                    let mut check_arm = |tid: TypeId, ci: u32, arm_body: &ir::Expr| {
                        if spec_ctors.contains(&(tid, ci)) {
                            return;
                        }
                        let mut uses_spec = false;
                        arm_body.visit(&mut |e| match e.kind {
                            ir::ExprKind::Call(callee, _)
                                if reaches_spec.contains(&callee) =>
                            {
                                uses_spec = true;
                            }
                            ir::ExprKind::Ctor(t, c, _)
                                if spec_ctors.contains(&(t, c)) =>
                            {
                                uses_spec = true;
                            }
                            _ => {}
                        });
                        if uses_spec {
                            spec_ctors.insert((tid, ci));
                            changed = true;
                        }
                    };
                    if let ir::ExprKind::Match { arms, .. } = &f.body.kind {
                        for (pat, arm_body) in arms {
                            if let ir::Pattern::Ctor(tid, ci, _) = pat {
                                check_arm(*tid, *ci, arm_body);
                            }
                        }
                    } else if let Some(fn_param) = f.locals.first()
                        && let Type::Def(tid) = *self.program.ty(fn_param.ty)
                    {
                        // Single-arm 0-capture collapsed `__apply_N`: its lone constructor is `(tid, 0)`.
                        check_arm(tid, 0, &f.body);
                    }
                    continue;
                }
                if reaches_spec.contains(&id) {
                    continue;
                }
                let mut calls_spec = false;
                f.body.visit(&mut |e| match e.kind {
                    ir::ExprKind::Call(callee, _) if reaches_spec.contains(&callee) => {
                        calls_spec = true;
                    }
                    ir::ExprKind::Ctor(t, c, _) if spec_ctors.contains(&(t, c)) => {
                        calls_spec = true;
                    }
                    _ => {}
                });
                if calls_spec {
                    reaches_spec.insert(id);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for action in &self.program.actions {
            let mut violation: Option<(ir::Span, String)> = None;
            action.body.visit(
                &mut |e| {
                    if violation.is_some() {
                        return;
                    }
                    match e.kind {
                        ir::ExprKind::Call(callee, _) if reaches_spec.contains(&callee) => {
                            let fname = &self.program.fns[callee.index()].name;
                            violation = Some((
                                e.span,
                                format!(
                                    "`{fname}` uses a `spec fn` and cannot be called in action `{}`",
                                    action.name
                                ),
                            ));
                        }
                        ir::ExprKind::Ctor(t, c, _) if spec_ctors.contains(&(t, c)) => {
                            violation = Some((
                                e.span,
                                format!(
                                    "a closure or function value that calls a `spec fn` cannot be used in action `{}`",
                                    action.name
                                ),
                            ));
                        }
                        _ => {}
                    }
                },
                &mut |_| {},
            );
            if let Some((span, msg)) = violation {
                let file = &self.program.files[span.file as usize];
                return Err(Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg).in_file(file));
            }
        }
        Ok(())
    }

    /// Rejects any trait constructor (`Net::init()`) reachable from a model's `next` action.
    pub(super) fn check_trait_ctors_init_only(&self, next: ActionId) -> R<()> {
        if self.trait_ctor_actions.is_empty() {
            return Ok(());
        }
        let mut visited = vec![false; self.program.actions.len()];
        let mut stack = vec![next];
        while let Some(id) = stack.pop() {
            if std::mem::replace(&mut visited[id.index()], true) {
                continue;
            }
            if let Some(span) = self.trait_ctor_actions.get(&id) {
                let name = &self.program.actions[id.index()].name;
                let file = &self.program.files[span.file as usize];
                return Err(Diagnostic::new(
                    Span { lo: span.lo, hi: span.hi },
                    format!(
                        "trait constructor called in `{name}` is only allowed during `init`, not `next`"
                    ),
                )
                .in_file(file));
            }
            self.program.actions[id.index()].body.visit(&mut |_| {}, &mut |callee| {
                if !visited[callee.index()] {
                    stack.push(callee);
                }
            });
        }
        Ok(())
    }

    /// Checks linear use-once and must-use discipline on `any Trait` values inside an action body,
    /// and records every direct consuming opaque trait call for inter-procedural commit-rule checking.
    pub(super) fn check_action_linearity(
        &mut self,
        action_id: ActionId,
        action_name: &str,
        self_mode: Option<SelfMode>,
        body: &Body,
        step: &Step,
    ) -> R<()> {
        if self.field_opaque.is_empty() && body.local_opaque.is_empty() {
            return Ok(());
        }
        let mut state = LinState::default();
        // Register linear handles carried by parameters.
        let param_count = body.param_count;
        for i in 0..param_count {
            let id = LocalId(i as u32);
            let is_borrowed = i == 0 && self_mode == Some(SelfMode::Borrow);
            self.register_local_linearity(id, body, is_borrowed, &mut state);
        }
        self.check_step_lin(action_id, action_name, body, step, &mut state)
    }

    /// Enforces the inter-procedural commit rule across all lowered actions: once a path executes
    /// a `self`-consuming opaque trait action (directly or via a helper action), no subsequent
    /// step on that path may fail (`require`, `require let`, `one_of(set)`, empty `any {}`, or
    /// calling any helper/trait action that can itself fail).
    pub(super) fn check_commit_rules(&self) -> R<()> {
        if self.opaque_effect_binds.is_empty() {
            return Ok(());
        }
        let n = self.program.actions.len();

        // 1. Fixed-point: which actions perform a consuming opaque trait effect?
        let mut performs_effect = vec![false; n];
        for &(caller, _) in &self.opaque_effect_binds {
            performs_effect[caller.index()] = true;
        }
        loop {
            let mut changed = false;
            for i in 0..n {
                if performs_effect[i] {
                    continue;
                }
                let mut found = false;
                self.program.actions[i].body.visit(&mut |_| {}, &mut |callee| {
                    if performs_effect[callee.index()] {
                        found = true;
                    }
                });
                if found {
                    performs_effect[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // 2. Fixed-point: which actions can yield zero successors (stop/block)?
        let mut can_stop = vec![false; n];
        for (i, action) in self.program.actions.iter().enumerate() {
            if step_directly_can_stop(&action.body) {
                can_stop[i] = true;
            }
        }
        loop {
            let mut changed = false;
            for i in 0..n {
                if can_stop[i] {
                    continue;
                }
                let mut found = false;
                self.program.actions[i].body.visit(&mut |_| {}, &mut |callee| {
                    if can_stop[callee.index()] {
                        found = true;
                    }
                });
                if found {
                    can_stop[i] = true;
                    changed = true;
                }
            }
            // If any active impl of a trait method can stop, treat every impl of that method as
            // potentially stopping so callers cannot rely on one impl being total.
            for (tr_key, def) in &self.traits {
                for m in &def.item.items {
                    if m.kind != FnKind::Action {
                        continue;
                    }
                    let mut ids = Vec::new();
                    let mut any_stops = false;
                    for imp in &def.impls {
                        if !self.units[imp.unit].active_impls.allows(&imp.item.ty.text) {
                            continue;
                        }
                        let key = trait_impl_key(&imp.ty_key, tr_key, &m.name.text);
                        if let Some(Callable::Action { id, .. }) = self.callables.get(&key) {
                            ids.push(*id);
                            if can_stop[id.index()] {
                                any_stops = true;
                            }
                        }
                    }
                    if any_stops {
                        for id in ids {
                            if !can_stop[id.index()] {
                                can_stop[id.index()] = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // 3. Walk every action body and reject any potentially-failing step after commit.
        for (i, action) in self.program.actions.iter().enumerate() {
            let caller = ActionId(i as u32);
            self.check_commit_step(caller, &action.body, None, &performs_effect, &can_stop)?;
        }
        Ok(())
    }

    fn check_commit_step(
        &self,
        caller: ActionId,
        step: &Step,
        committed: Option<(&str, ir::Span)>,
        performs_effect: &[bool],
        can_stop: &[bool],
    ) -> R<()> {
        let fail_at = |span: ir::Span, msg: String| {
            let file = &self.program.files[span.file as usize];
            Err(Diagnostic::new(Span { lo: span.lo, hi: span.hi }, msg).in_file(file))
        };
        match step {
            Step::Yield(_) => Ok(()),
            Step::Stop => {
                if let Some((op, span)) = committed {
                    return fail_at(
                        span,
                        format!(
                            "cannot guard with `require` after consuming trait action `{op}`; handle its result explicitly with `match` or `if`"
                        ),
                    );
                }
                Ok(())
            }
            Step::Let { then, .. } => {
                self.check_commit_step(caller, then, committed, performs_effect, can_stop)
            }
            Step::OneOf { domain, then, .. } => {
                if let ir::Domain::Set(set_expr) = domain
                    && let Some((op, _)) = committed
                {
                    return fail_at(
                        set_expr.span,
                        format!(
                            "cannot choose from a set (`one_of`) after consuming trait action `{op}`: an empty set would discard the effect"
                        ),
                    );
                }
                self.check_commit_step(caller, then, committed, performs_effect, can_stop)
            }
            Step::Random { domain, .. } => {
                if let ir::Domain::Set(set_expr) = domain
                    && let Some((op, _)) = committed
                {
                    return fail_at(
                        set_expr.span,
                        format!(
                            "cannot choose from a set (`random`) after consuming trait action `{op}`: an empty set would discard the effect"
                        ),
                    );
                }
                Ok(())
            }
            Step::Any(branches) => {
                if branches.is_empty()
                    && let Some((op, span)) = committed
                {
                    return fail_at(
                        span,
                        format!(
                            "cannot use an empty `any` after consuming trait action `{op}`: it would discard the effect"
                        ),
                    );
                }
                for branch in branches {
                    self.check_commit_step(caller, branch, committed, performs_effect, can_stop)?;
                }
                Ok(())
            }
            Step::If { then, otherwise, .. } => {
                self.check_commit_step(caller, then, committed, performs_effect, can_stop)?;
                self.check_commit_step(caller, otherwise, committed, performs_effect, can_stop)
            }
            Step::Match { arms, .. } => {
                for (_, arm) in arms {
                    self.check_commit_step(caller, arm, committed, performs_effect, can_stop)?;
                }
                Ok(())
            }
            Step::Bind { action, args, then, .. } => {
                let callee_name = self.program.actions[action.index()].name.as_str();
                let call_span = args
                    .first()
                    .map(|a| a.span)
                    .unwrap_or(self.program.actions[caller.index()].span);
                if let Some((op, _)) = committed
                    && can_stop[action.index()]
                {
                    return fail_at(
                        call_span,
                        format!(
                            "cannot call `{callee_name}` after consuming trait action `{op}`: `{callee_name}` may fail (`require` or `one_of`) and discard the effect"
                        ),
                    );
                }
                let next_committed = if committed.is_some() {
                    committed
                } else if self.opaque_effect_binds.contains(&(caller, *action))
                    || performs_effect[action.index()]
                {
                    Some((callee_name, call_span))
                } else {
                    None
                };
                self.check_commit_step(caller, then, next_committed, performs_effect, can_stop)
            }
        }
    }

    fn register_local_linearity(
        &self,
        id: LocalId,
        body: &Body,
        borrowed: bool,
        state: &mut LinState,
    ) {
        let local = &body.locals[id.index()];
        let name = local.name.clone();
        let span = local.span;
        if let Some(op) = body.local_opaque.get(&id) {
            match op {
                Opaque::Trait(_) => {
                    if borrowed {
                        state.borrowed.insert(LinKey::Local(id), (name, span));
                    } else {
                        state.live.insert(LinKey::Local(id), (name, span));
                    }
                    return;
                }
                Opaque::Tuple(items) => {
                    for (idx, item) in items.iter().enumerate() {
                        if matches!(item, Opaque::Trait(_)) {
                            let label = format!("{name}.{idx}");
                            if borrowed {
                                state.borrowed.insert(LinKey::Comp(id, idx as u32), (label, span));
                            } else {
                                state.live.insert(LinKey::Comp(id, idx as u32), (label, span));
                            }
                        }
                    }
                    return;
                }
                Opaque::None => {}
            }
        }
        if let Type::Def(struct_id) = *self.program.ty(local.ty)
            && let Some(fields) = self.carrier_fields.get(&struct_id)
        {
            for (fidx, fname, _) in fields {
                let label = format!("{name}.{fname}");
                if borrowed {
                    state.borrowed.insert(LinKey::Field(id, *fidx), (label, span));
                } else {
                    state.live.insert(LinKey::Field(id, *fidx), (label, span));
                }
            }
        }
    }

    fn check_step_lin(
        &mut self,
        action_id: ActionId,
        action_name: &str,
        body: &Body,
        step: &Step,
        state: &mut LinState,
    ) -> R<()> {
        match step {
            Step::Stop => {
                if let Some((op_name, span)) = &state.committed {
                    return err(
                        Span { lo: span.lo, hi: span.hi },
                        format!(
                            "cannot guard with `require` after consuming trait action `{op_name}`; handle its result explicitly with `match` or `if`"
                        ),
                    );
                }
                Ok(())
            }
            Step::Yield(e) => {
                self.check_expr_lin(body, e, LinUse::Move, state)?;
                if let Some((_, (name, span))) = state.live.iter().min_by_key(|(_, (_, s))| s.lo) {
                    return err(
                        Span { lo: span.lo, hi: span.hi },
                        format!(
                            "linear value `{name}` is dropped in `{action_name}`; consume it or return it in the state"
                        ),
                    );
                }
                Ok(())
            }
            Step::Let { local, value, then } => {
                self.check_expr_lin(body, value, LinUse::Move, state)?;
                self.register_local_linearity(*local, body, false, state);
                self.check_step_lin(action_id, action_name, body, then, state)
            }
            Step::Bind { local, action, args, then } => {
                let recv_mode =
                    self.action_self_mode.get(action).copied().unwrap_or(SelfMode::Move);
                let commits = self.trait_actions.contains(action)
                    && recv_mode == SelfMode::Move
                    && args.first().is_some_and(|a| self.expr_opaque(body, a).is_opaque());
                let commit_span = args.first().map(|a| a.span).unwrap_or_default();
                for (i, arg) in args.iter().enumerate() {
                    let mode = if i == 0 && recv_mode == SelfMode::Borrow {
                        LinUse::Borrow
                    } else {
                        LinUse::Move
                    };
                    self.check_expr_lin(body, arg, mode, state)?;
                }
                if commits {
                    self.opaque_effect_binds.insert((action_id, *action));
                    if state.committed.is_none() {
                        let op_name = self.program.actions[action.index()].name.clone();
                        state.committed = Some((op_name, commit_span));
                    }
                }
                self.register_local_linearity(*local, body, false, state);
                self.check_step_lin(action_id, action_name, body, then, state)
            }
            Step::OneOf { domain, then, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_step_lin(action_id, action_name, body, then, state)
            }
            Step::Random { domain, outcome, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_expr_lin(body, outcome, LinUse::Move, state)?;
                if let Some((_, (name, span))) = state.live.iter().min_by_key(|(_, (_, s))| s.lo) {
                    return err(
                        Span { lo: span.lo, hi: span.hi },
                        format!(
                            "linear value `{name}` is dropped in `{action_name}`; consume it or return it in the state"
                        ),
                    );
                }
                Ok(())
            }
            Step::If { cond, then, otherwise } => {
                self.check_expr_lin(body, cond, LinUse::Borrow, state)?;
                let mut then_state = state.clone();
                self.check_step_lin(action_id, action_name, body, then, &mut then_state)?;
                self.check_step_lin(action_id, action_name, body, otherwise, state)
            }
            Step::Match { scrutinee, arms } => {
                self.check_expr_lin(body, scrutinee, LinUse::Borrow, state)?;
                for (_, arm) in arms {
                    let mut arm_state = state.clone();
                    self.check_step_lin(action_id, action_name, body, arm, &mut arm_state)?;
                }
                Ok(())
            }
            Step::Any(branches) => {
                for branch in branches {
                    let mut br_state = state.clone();
                    self.check_step_lin(action_id, action_name, body, branch, &mut br_state)?;
                }
                Ok(())
            }
        }
    }

    fn use_key(
        &self,
        key: LinKey,
        label: &str,
        span: ir::Span,
        mode: LinUse,
        state: &mut LinState,
    ) -> R<()> {
        let syn_span = Span { lo: span.lo, hi: span.hi };
        if state.moved.contains_key(&key) {
            return err(syn_span, format!("use of moved value `{label}`"));
        }
        match mode {
            LinUse::Borrow => Ok(()),
            LinUse::Move => {
                if state.borrowed.contains_key(&key) {
                    return err(syn_span, format!("cannot move `{label}`: borrowed via `&self`"));
                }
                if state.live.remove(&key).is_some() {
                    state.moved.insert(key, span);
                }
                Ok(())
            }
        }
    }

    fn check_expr_lin(
        &self,
        body: &Body,
        e: &ir::Expr,
        mode: LinUse,
        state: &mut LinState,
    ) -> R<()> {
        use ir::ExprKind as K;
        match &e.kind {
            K::Local(id) => {
                let lname = &body.locals[id.index()].name;
                if let Some(op) = body.local_opaque.get(id) {
                    match op {
                        Opaque::Trait(_) => {
                            return self.use_key(LinKey::Local(*id), lname, e.span, mode, state);
                        }
                        Opaque::Tuple(items) => {
                            for (idx, item) in items.iter().enumerate() {
                                if matches!(item, Opaque::Trait(_)) {
                                    self.use_key(
                                        LinKey::Comp(*id, idx as u32),
                                        &format!("{lname}.{idx}"),
                                        e.span,
                                        mode,
                                        state,
                                    )?;
                                }
                            }
                            return Ok(());
                        }
                        Opaque::None => {}
                    }
                }
                if let Type::Def(struct_id) = *self.program.ty(e.ty)
                    && let Some(fields) = self.carrier_fields.get(&struct_id)
                {
                    for (fidx, fname, _) in fields {
                        self.use_key(
                            LinKey::Field(*id, *fidx),
                            &format!("{lname}.{fname}"),
                            e.span,
                            mode,
                            state,
                        )?;
                    }
                }
                Ok(())
            }
            K::Field(base, fidx) => {
                if let K::Local(id) = base.kind
                    && let Type::Def(struct_id) = *self.program.ty(base.ty)
                {
                    if self.field_opaque.contains_key(&(struct_id, *fidx)) {
                        let lname = &body.locals[id.index()].name;
                        let fname = match &self.program.def(struct_id).kind {
                            TypeDefKind::Struct(fs) => fs[*fidx as usize].name.as_str(),
                            _ => "",
                        };
                        return self.use_key(
                            LinKey::Field(id, *fidx),
                            &format!("{lname}.{fname}"),
                            e.span,
                            mode,
                            state,
                        );
                    }
                    // Accessing a non-trait field of a carrier local does not touch its trait
                    // fields (partial moves on `self.net` still allow reading `self.has`).
                    return Ok(());
                }
                self.check_expr_lin(body, base, LinUse::Borrow, state)
            }
            K::Component(base, cidx) => {
                if let K::Local(id) = base.kind
                    && let Some(Opaque::Tuple(items)) = body.local_opaque.get(&id)
                {
                    if matches!(items.get(*cidx as usize), Some(Opaque::Trait(_))) {
                        let lname = &body.locals[id.index()].name;
                        return self.use_key(
                            LinKey::Comp(id, *cidx),
                            &format!("{lname}.{cidx}"),
                            e.span,
                            mode,
                            state,
                        );
                    }
                    // Reading a non-opaque sibling component (e.g. `res` in `(net2, res)`)
                    // does not touch the opaque component.
                    return Ok(());
                }
                self.check_expr_lin(body, base, mode, state)
            }
            K::Call(fn_id, args) => {
                let recv_mode = self.fn_self_mode.get(fn_id).copied().unwrap_or(SelfMode::Borrow);
                for (i, arg) in args.iter().enumerate() {
                    let arg_mode = if i == 0 && recv_mode == SelfMode::Move {
                        LinUse::Move
                    } else {
                        LinUse::Borrow
                    };
                    self.check_expr_lin(body, arg, arg_mode, state)?;
                }
                Ok(())
            }
            K::Struct(_, fields) | K::Tuple(fields) => {
                for f in fields {
                    self.check_expr_lin(body, f, LinUse::Move, state)?;
                }
                Ok(())
            }
            K::Update { base, updates } => {
                let mut overwritten: HashSet<u32> = HashSet::new();
                for (path, val) in updates {
                    for step in path {
                        if let ir::PathStep::Index(idx) = step {
                            self.check_expr_lin(body, idx, LinUse::Borrow, state)?;
                        }
                    }
                    if let [ir::PathStep::Field(fidx)] = path.as_slice() {
                        overwritten.insert(*fidx);
                    }
                    self.check_expr_lin(body, val, LinUse::Move, state)?;
                }
                if let K::Local(id) = base.kind
                    && let Type::Def(struct_id) = *self.program.ty(base.ty)
                    && let Some(fields) = self.carrier_fields.get(&struct_id)
                {
                    let lname = &body.locals[id.index()].name;
                    for (fidx, fname, _) in fields {
                        if !overwritten.contains(fidx) {
                            self.use_key(
                                LinKey::Field(id, *fidx),
                                &format!("{lname}.{fname}"),
                                e.span,
                                mode,
                                state,
                            )?;
                        }
                    }
                    return Ok(());
                }
                self.check_expr_lin(body, base, mode, state)
            }
            K::Enabled(action_id, args) => {
                if self.trait_actions.contains(action_id) {
                    return err(
                        Span { lo: e.span.lo, hi: e.span.hi },
                        "`enabled(..)` cannot inspect an opaque trait action inside an action",
                    );
                }
                for a in args {
                    self.check_expr_lin(body, a, LinUse::Borrow, state)?;
                }
                Ok(())
            }
            K::If { cond, then, otherwise } => {
                self.check_expr_lin(body, cond, LinUse::Borrow, state)?;
                let mut s1 = state.clone();
                self.check_expr_lin(body, then, mode, &mut s1)?;
                let mut s2 = state.clone();
                self.check_expr_lin(body, otherwise, mode, &mut s2)?;
                s1.merge_branch(&s2);
                *state = s1;
                Ok(())
            }
            K::Match { scrutinee, arms } => {
                self.check_expr_lin(body, scrutinee, LinUse::Borrow, state)?;
                let mut merged: Option<LinState> = None;
                for (_, arm) in arms {
                    let mut s = state.clone();
                    self.check_expr_lin(body, arm, mode, &mut s)?;
                    match &mut merged {
                        None => merged = Some(s),
                        Some(m) => m.merge_branch(&s),
                    }
                }
                if let Some(s) = merged {
                    *state = s;
                }
                Ok(())
            }
            K::Let { local, value, body: then } => {
                self.check_expr_lin(body, value, LinUse::Move, state)?;
                self.register_local_linearity(*local, body, false, state);
                self.check_expr_lin(body, then, mode, state)
            }
            K::Unary(_, x) => self.check_expr_lin(body, x, LinUse::Borrow, state),
            K::Binary(_, a, b) | K::Index(a, b) => {
                self.check_expr_lin(body, a, LinUse::Borrow, state)?;
                self.check_expr_lin(body, b, LinUse::Borrow, state)
            }
            K::Set(xs) | K::Seq(xs) | K::Ctor(_, _, xs) | K::Builtin(_, xs) => {
                for x in xs {
                    self.check_expr_lin(body, x, LinUse::Borrow, state)?;
                }
                Ok(())
            }
            K::Map(pairs) => {
                for (k, v) in pairs {
                    self.check_expr_lin(body, k, LinUse::Borrow, state)?;
                    self.check_expr_lin(body, v, LinUse::Borrow, state)?;
                }
                Ok(())
            }
            K::SetOf { binders, filter, value } => {
                for (_, dom) in binders {
                    self.check_domain_lin(body, dom, state)?;
                }
                if let Some(f) = filter {
                    self.check_expr_lin(body, f, LinUse::Borrow, state)?;
                }
                self.check_expr_lin(body, value, LinUse::Borrow, state)
            }
            K::MapOf { domain, value, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_expr_lin(body, value, LinUse::Borrow, state)
            }
            K::Quant { binders, body: qbody, .. } => {
                for (_, dom) in binders {
                    self.check_domain_lin(body, dom, state)?;
                }
                self.check_expr_lin(body, qbody, LinUse::Borrow, state)
            }
            K::Choose { domain, body: pred, .. } => {
                self.check_domain_lin(body, domain, state)?;
                self.check_expr_lin(body, pred, LinUse::Borrow, state)
            }
            K::Bool(_)
            | K::Int(_)
            | K::BitVec(_)
            | K::Float(_)
            | K::Rational(_)
            | K::Char(_)
            | K::Str(_)
            | K::Atom(_, _)
            | K::Const(_) => Ok(()),
        }
    }

    fn check_domain_lin(&self, body: &Body, dom: &ir::Domain, state: &mut LinState) -> R<()> {
        match dom {
            ir::Domain::Set(e) => self.check_expr_lin(body, e, LinUse::Borrow, state),
            ir::Domain::Type(_) => Ok(()),
        }
    }

    /// Populates `Program::{traits, opaque_fields, total_actions}` after lowering and recursion
    /// checks finish so backends can exploit trait opacity, linearity, and commit-rule totality.
    pub(super) fn populate_trait_metadata(&mut self) {
        self.program.traits.clear();
        self.program.opaque_fields.clear();

        let mut trait_keys: Vec<String> = self
            .traits
            .iter()
            .filter(|(_, def)| def.item.type_params.is_empty() && def.bound.is_some())
            .map(|(k, _)| k.clone())
            .collect();
        trait_keys.sort();

        let mut key_to_idx: HashMap<String, u32> = HashMap::new();
        for key in trait_keys {
            let def = &self.traits[&key];
            let Some(impl_type) = def.bound else { continue };
            let mut actions = Vec::new();
            let mut fns = Vec::new();
            let mut spec_fns = Vec::new();
            let mut method_names: Vec<&String> = def.methods.keys().collect();
            method_names.sort();
            for mname in method_names {
                let sig = &def.methods[mname];
                match self.callables.get(&sig.impl_key) {
                    Some(Callable::Action { id, .. }) => {
                        let mode = match sig.self_mode {
                            Some(SelfMode::Borrow) => ir::SelfMode::Borrow,
                            Some(SelfMode::Move) | None => ir::SelfMode::Move,
                        };
                        actions.push((*id, mode));
                    }
                    Some(Callable::Fn { id, .. }) => {
                        if sig.is_spec {
                            spec_fns.push(*id);
                        } else {
                            fns.push(*id);
                        }
                    }
                    Some(Callable::Formula { .. }) | None => {}
                }
            }
            let idx = self.program.traits.len() as u32;
            key_to_idx.insert(key.clone(), idx);
            self.program.traits.push(ir::TraitMeta {
                name: key,
                impl_type,
                actions,
                fns,
                spec_fns,
            });
        }

        let state_id = self.program.state;
        if state_id.index() < self.program.types.len() {
            let state_field_count = self.program.state_fields().len();
            for fidx in 0..state_field_count {
                if let Some(tr_key) = self.field_opaque.get(&(state_id, fidx as u32))
                    && let Some(&tidx) = key_to_idx.get(tr_key)
                {
                    self.program.opaque_fields.push((fidx as u32, tidx));
                }
            }
        }

        self.program.total_actions = self.program.compute_total_actions();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinUse {
    Move,
    Borrow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LinKey {
    Local(LocalId),
    Field(LocalId, u32),
    Comp(LocalId, u32),
}

#[derive(Clone, Default)]
struct LinState {
    live: HashMap<LinKey, (String, ir::Span)>,
    borrowed: HashMap<LinKey, (String, ir::Span)>,
    moved: HashMap<LinKey, ir::Span>,
    /// Set once a `self`-consuming opaque trait action runs on this path (forbids later `require`).
    committed: Option<(String, ir::Span)>,
}

impl LinState {
    fn merge_branch(&mut self, other: &LinState) {
        for (k, v) in &other.moved {
            self.moved.entry(*k).or_insert(*v);
        }
        for (k, v) in &other.live {
            self.live.entry(*k).or_insert_with(|| v.clone());
        }
        if self.committed.is_none() {
            self.committed = other.committed.clone();
        }
    }
}

/// Whether `step` can directly yield zero successors without calling another action.
fn step_directly_can_stop(root: &Step) -> bool {
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        match step {
            Step::Stop => return true,
            Step::OneOf { domain: ir::Domain::Set(_), .. }
            | Step::Random { domain: ir::Domain::Set(_), .. } => return true,
            Step::Any(branches) if branches.is_empty() => return true,
            Step::Yield(_) | Step::Random { .. } => {}
            Step::Let { then, .. } | Step::OneOf { then, .. } | Step::Bind { then, .. } => {
                stack.push(then);
            }
            Step::If { then, otherwise, .. } => {
                stack.push(then);
                stack.push(otherwise);
            }
            Step::Match { arms, .. } => {
                for (_, arm) in arms {
                    stack.push(arm);
                }
            }
            Step::Any(branches) => {
                for b in branches {
                    stack.push(b);
                }
            }
        }
    }
    false
}
