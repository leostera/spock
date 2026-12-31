//! ASSUME tests can call the same helper on entirely different records
//! from the model. Infer their pure operators in a separate scope. The
//! resulting program still checks every declaration at model startup.
use super::*;
use spock_syntax::ast::{Item, ModelEntry};
use spock_syntax::lexer::{Punct, Tok, lex};

pub(super) fn separate(
    mut module: TlaModule,
    cfg: &TlcConfig,
    opts: &EmitOptions,
) -> Option<EmitOutput> {
    if module.variables.is_empty()
        || module
            .assumes
            .iter()
            .any(|a| a.name.is_some() || matches!(a.expr.kind, ExprKind::ModuleRef { .. }))
    {
        return None;
    }
    let mut pure = module.clone();
    let inputs = TlcConfig { constants: cfg.constants.clone(), ..Default::default() };
    retain_used(&mut pure, &inputs);
    let mut used = HashSet::new();
    for e in pure.defs.iter().map(|d| &d.body).chain(pure.assumes.iter().map(|a| &a.expr)) {
        free_idents(e, &mut used);
        if expr_has_prime(e) {
            return None;
        }
    }
    if module.variables.iter().any(|v| used.contains(v)) {
        return None;
    }
    pure.variables.clear();
    module.assumes.clear();
    retain_used(&mut module, cfg);
    let model = check(&module, cfg, opts)?;
    let library = check(&pure, &inputs, opts)?;
    if !library.optimizations_applied.is_empty() {
        return None;
    }
    combine(model, &library.code, pure.assumes.len())
}

// Require identical declarations and bindings for all shared constants
// and model-value domains. Copy only the pure functions and their private
// records. Never copy the stateless model's dummy state or its actions.
fn combine(mut model: EmitOutput, lib: &str, count: usize) -> Option<EmitOutput> {
    let text = |span: spock_syntax::Span| &lib[span.lo as usize..span.hi as usize];
    let parsed = spock_syntax::parse(lib).ok()?;
    let program = spock_syntax::parse(&model.code).ok()?;
    let main = program.items.iter().find_map(|item| match item {
        Item::Model(m) => Some(m),
        _ => None,
    })?;
    let expected: Vec<_> = (1..=count).map(|i| format!("assumption_{i}")).collect();
    let mut names = HashMap::new();
    let mut declarations = String::new();
    let mut bindings = None;
    for item in &parsed.items {
        let decl = text(item.span());
        match item {
            Item::Type(_) | Item::Const(_) => {
                if !program.items.iter().any(|i| {
                    let span = i.span();
                    &model.code[span.lo as usize..span.hi as usize] == decl
                }) {
                    return None;
                }
                continue;
            }
            Item::Impl(_) => continue,
            Item::Struct(r) if r.name.text == "State" => continue,
            Item::Struct(r) => {
                // Only fresh anonymous record names. Named source types
                // can have references in model entries and constructors.
                if !r.name.text.strip_prefix("Rec").is_some_and(|n| n.parse::<usize>().is_ok()) {
                    return None;
                }
                names.insert(&r.name.text, (format!("Assume{}", r.name.text), false));
            }
            Item::Fn(f) => {
                if f.self_param.is_some() {
                    return None;
                }
                if !expected.contains(&f.name.text) {
                    names.insert(&f.name.text, (format!("_assume_{}", f.name.text), true));
                }
            }
            Item::Model(m) => {
                for entry in &m.entries {
                    match entry {
                        ModelEntry::Set { key, value, .. } if key.text == "assumptions" => {
                            if bindings.replace(text(value.span)).is_some() {
                                return None;
                            }
                        }
                        ModelEntry::Set { key, .. }
                            if matches!(key.text.as_str(), "init" | "next" | "deadlock") => {}
                        ModelEntry::Const { span, .. } | ModelEntry::Atoms { span, .. } => {
                            if !main.entries.iter().any(|e| {
                                matches!(e,ModelEntry::Const{span:s,..}|ModelEntry::Atoms{span:s,..}
                                if &model.code[s.lo as usize..s.hi as usize]==text(*span))
                            }) {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }
                continue;
            }
            _ => return None,
        }
        declarations.push_str(decl);
        declarations.push_str("\n\n");
    }
    let list = bindings?.trim().strip_prefix('[')?.strip_suffix(']')?.trim().trim_end_matches(',');
    if !list.split(',').map(str::trim).eq(expected.iter().map(String::as_str)) {
        return None;
    }
    // Identifiers only: preserve quoted labels, constant values, and fields.
    if names.values().any(|(new, _)| lib.contains(new) || model.code.contains(new)) {
        return None;
    }
    let tokens = lex(&declarations).ok()?;
    for pair in tokens.windows(2).rev() {
        if let Tok::Ident(name) = &pair[0].tok
            && let Some((new, is_call)) = names.get(name)
        {
            if *is_call && pair[1].tok != Tok::Punct(Punct::LParen) {
                return None;
            }
            let span = pair[0].span;
            declarations.replace_range(span.lo as usize..span.hi as usize, new);
        }
    }
    let end = main.span.hi as usize - 1;
    if model.code.as_bytes().get(end) != Some(&b'}') {
        return None;
    }
    model.code.insert_str(end, &format!("assumptions = [{}];\n", expected.join(", ")));
    model.code.insert_str(main.span.lo as usize, &declarations);
    model.code = spock_syntax::format(&model.code).ok()?;
    model.formatted = true;
    spock_types::load_all("migrated.spock", &model.code, None).ok()?;
    Some(model)
}
