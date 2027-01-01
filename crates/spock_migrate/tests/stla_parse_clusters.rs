//! Regressions for sTLA+ import clusters owned by the parser / higher-order inliner.

use std::sync::atomic::{AtomicUsize, Ordering};

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_file, migrate_str};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_spec_dir(tag: &str) -> std::path::PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir =
        std::env::temp_dir().join(format!("spock-stla-parse-{tag}-{}-{n}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn check_clean(code: &str, name: &str) {
    let program = spock_types::load(name, code, None)
        .unwrap_or_else(|diags| panic!("load failed for {name}: {diags:?}\n{code}"));
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert_eq!(report.outcome, Outcome::Ok, "{:?}\n{code}", report.outcome);
}

#[test]
fn let_bound_aliased_instance_expands_and_preserves_scope() {
    let dir = temp_spec_dir("let-inst");
    std::fs::write(
        dir.join("ModA.tla"),
        r#"
---- MODULE ModA ----
EXTENDS Naturals
VARIABLE x
xplus1 == x + 1
Double(n) == xplus1 + n
UnusedAction == x' = x + 1
====
"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("ModB.tla"),
        r#"
---- MODULE ModB ----
EXTENDS Naturals
VARIABLE x
xplus1 == x + 10
====
"#,
    )
    .unwrap();
    let main_path = dir.join("Test59.tla");
    std::fs::write(
        &main_path,
        r#"
---- MODULE Test59 ----
EXTENDS Naturals
VARIABLE s
WithCapture(a) ==
    LET M == INSTANCE ModA WITH x <- a
        y == M!xplus1
    IN y + M!Double(2)
ImplicitCapture ==
    LET x == 4
        M == INSTANCE ModA
    IN M!xplus1
ParamInst ==
    LET M(v) == INSTANCE ModA WITH x <- v
    IN M(3)!xplus1
Shadowed ==
    LET M == INSTANCE ModA WITH x <- 1
    IN M!xplus1 + (LET M == INSTANCE ModB WITH x <- 1 IN M!xplus1)
Init == s = 0
Next == s' = s
Inv == /\ WithCapture(5) = 14
       /\ ImplicitCapture = 5
       /\ ParamInst = 4
       /\ Shadowed = 13
====
"#,
    )
    .unwrap();
    let cfg_path = dir.join("Test59.cfg");
    std::fs::write(&cfg_path, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    let res = migrate_file(&main_path, Some(&cfg_path), &MigrateOptions::default())
        .unwrap_or_else(|e| panic!("migrate_file failed: {e}"));
    let _ = std::fs::remove_dir_all(&dir);

    assert!(res.typecheck_errors.is_empty(), "{:?}\n{}", res.typecheck_errors, res.code);
    assert!(!res.code.contains("unresolved module reference"), "{}", res.code);
    assert!(!res.code.contains("!instance!"), "{}", res.code);
    check_clean(&res.code, "test59.spock");
}

#[test]
fn unexpanded_let_instance_in_migrate_str_reports_unresolved_ref() {
    let tla = r#"
---- MODULE UnresolvedLetInst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == LET M == INSTANCE MissingMod IN M!xplus1 = 1
====
"#;
    let err =
        migrate_str(tla, Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"), &MigrateOptions::default())
            .unwrap_err();
    assert!(err.contains("MissingMod") && err.contains("UnresolvedLetInst"), "{err}");
}

#[test]
fn prefixed_operator_symbols_resolve_instance_definitions() {
    let dir = temp_spec_dir("prefixed-ops");
    std::fs::write(
        dir.join("Test204.tla"),
        r#"
---- MODULE Test204 ----
z - y == <<1, z, y>>
z + y == <<2, z, y>>
z * y == <<3, z, y>>
z / y == <<4, z, y>>
z ^ y == <<5, z, y>>
z < y == <<6, z, y>>
z > y == <<7, z, y>>
z .. y == <<8, z, y>>
z ... y == <<9, z, y>>
z | y == <<10, z, y>>
z || y == <<11, z, y>>
z & y == <<12, z, y>>
z && y == <<13, z, y>>
z $ y == <<14, z, y>>
z $$ y == <<15, z, y>>
z ?? y == <<16, z, y>>
-. z == <<17, z>>
z ^+ == <<18, z>>
====
"#,
    )
    .unwrap();
    let main_path = dir.join("Test205.tla");
    std::fs::write(
        &main_path,
        r#"
---- MODULE Test205 ----
F == INSTANCE Test204
ASSUME F!-(4, 6) = <<1, 4, 6>>
ASSUME F!+(4, 6) = <<2, 4, 6>>
ASSUME F!*(4, 6) = <<3, 4, 6>>
ASSUME F!/(4, 6) = <<4, 4, 6>>
ASSUME F!^(4, 6) = <<5, 4, 6>>
ASSUME F!<(4, 6) = <<6, 4, 6>>
ASSUME F!>(4, 6) = <<7, 4, 6>>
ASSUME F!..(4, 6) = <<8, 4, 6>>
ASSUME F!...(4, 6) = <<9, 4, 6>>
ASSUME F!|(4, 6) = <<10, 4, 6>>
ASSUME F!||(4, 6) = <<11, 4, 6>>
ASSUME F!&(4, 6) = <<12, 4, 6>>
ASSUME F!&&(4, 6) = <<13, 4, 6>>
ASSUME F!$(4, 6) = <<14, 4, 6>>
ASSUME F!$$(4, 6) = <<15, 4, 6>>
ASSUME F!??(4, 6) = <<16, 4, 6>>
ASSUME F!-.(4) = <<17, 4>>
ASSUME F!^+(4) = <<18, 4>>
ASSUME LET G == INSTANCE Test204 IN G!-(4, 6) = <<1, 4, 6>> /\ G!+(1, 2) = <<2, 1, 2>>
====
"#,
    )
    .unwrap();

    let res = migrate_file(&main_path, None, &MigrateOptions::default())
        .unwrap_or_else(|e| panic!("migrate_file failed: {e}"));
    let _ = std::fs::remove_dir_all(&dir);

    assert!(res.typecheck_errors.is_empty(), "{:?}\n{}", res.typecheck_errors, res.code);
    assert!(!res.code.contains("unresolved module reference"), "{}", res.code);
    assert!(res.code.contains("f_op_minus(4, 6)"), "{}", res.code);
    assert!(res.code.contains("f_op_plus(4, 6)"), "{}", res.code);
    check_clean(&res.code, "test205.spock");
}

#[test]
fn chained_higher_order_defs_inline_to_fixpoint_and_keep_recursive_calls() {
    use spock_migrate::ast::ExprKind;

    // Deep chain (> 8) of HO-to-HO definitions plus an Apalache-style non-recursive
    // MkSeq wrapper and a non-recursive wrapper over recursive FoldSet.
    let tla = r#"
---- MODULE ChainedHo ----
EXTENDS Integers, FiniteSets
RECURSIVE FoldSet(_, _, _)
FoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET x == CHOOSE y \in S : TRUE
         IN FoldSet(Op, Op(v, x), S \ {x})
H0(F(_), x) == F(x)
H1(F(_), x) == H0(F, x + 1)
H2(F(_), x) == H1(F, x + 1)
H3(F(_), x) == H2(F, x + 1)
H4(F(_), x) == H3(F, x + 1)
H5(F(_), x) == H4(F, x + 1)
H6(F(_), x) == H5(F, x + 1)
H7(F(_), x) == H6(F, x + 1)
H8(F(_), x) == H7(F, x + 1)
H9(F(_), x) == H8(F, x + 1)
H10(F(_), x) == H9(F, x + 1)
MkSeq(n, F(_)) == [i \in 1..n |-> F(i)]
MkSeqPlus1(n, F(_)) == MkSeq(n, LAMBDA i : F(i) + 1)
WrapFold(Op(_, _), base, S) == FoldSet(Op, base, S)
VARIABLE s
Init == s = 0
Next == s' = s
Inv == /\ H10(LAMBDA k : k * 2, 0) = 20
       /\ MkSeqPlus1(3, LAMBDA k : k * 2)[1] = 3
       /\ MkSeqPlus1(3, LAMBDA k : k * 2)[2] = 5
       /\ MkSeqPlus1(3, LAMBDA k : k * 2)[3] = 7
       /\ WrapFold(LAMBDA a, b : a + b, 0, {1, 2, 3}) = 6
====
"#;
    let res =
        migrate_str(tla, Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"), &MigrateOptions::default())
            .unwrap();
    assert!(res.typecheck_errors.is_empty(), "{:?}\n{}", res.typecheck_errors, res.code);
    assert!(!res.code.contains("_unresolved_tla_expression"), "{}", res.code);
    check_clean(&res.code, "chained_ho.spock");

    // Pin the exact AST shape left for recursive Apalache-style HO operators
    // (and mutually recursive HO defs) so emit.rs can lower them by name.
    let apa_tla = r#"
---- MODULE ApaHoAst ----
EXTENDS Integers, Sequences
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), base, seq) ==
    IF seq = <<>> THEN base
    ELSE ApaFoldSeqLeft(Op, Op(base, Head(seq)), Tail(seq))
WrapApa(F(_, _), b, s) == ApaFoldSeqLeft(F, b, s)
MutA(F(_), x) == MutB(F, x)
MutB(F(_), x) == MutA(F, x)
SumLambda(s) == WrapApa(LAMBDA a, b : a + b, 0, s)
SumOp(s) == WrapApa(+, 0, s)
Loop(x) == MutA(LAMBDA k : k + 1, x)
====
"#;
    let mut m = spock_migrate::parse::parse_tla(apa_tla).unwrap();
    spock_migrate::parse::inline_higher_order_ops(&mut m);
    assert!(
        !m.defs
            .iter()
            .any(|d| matches!(d.name.as_str(), "ApaFoldSeqLeft" | "WrapApa" | "MutA" | "MutB"))
    );
    let sum_lambda = m.defs.iter().find(|d| d.name == "SumLambda").unwrap();
    match &sum_lambda.body.kind {
        ExprKind::Apply { callee, args } => {
            assert!(matches!(&callee.kind, ExprKind::Ident(n) if n == "ApaFoldSeqLeft"));
            assert_eq!(args.len(), 3);
            assert!(matches!(&args[0].kind, ExprKind::Lambda { params, .. } if params.len() == 2));
        }
        other => panic!("expected Apply(ApaFoldSeqLeft, [Lambda, base, seq]), got {other:?}"),
    }
    let sum_op = m.defs.iter().find(|d| d.name == "SumOp").unwrap();
    match &sum_op.body.kind {
        ExprKind::Apply { callee, args } => {
            assert!(matches!(&callee.kind, ExprKind::Ident(n) if n == "ApaFoldSeqLeft"));
            assert_eq!(args.len(), 3);
            assert!(matches!(&args[0].kind, ExprKind::Lambda { params, .. } if params.len() == 2));
        }
        other => panic!("expected Apply(ApaFoldSeqLeft, [Lambda, base, seq]), got {other:?}"),
    }
    let loop_def = m.defs.iter().find(|d| d.name == "Loop").unwrap();
    assert!(
        matches!(&loop_def.body.kind, ExprKind::Apply { callee, .. } if matches!(&callee.kind, ExprKind::Ident(n) if n == "MutA")),
        "mutually recursive HO def should stay Apply without Unsupported: {:?}",
        loop_def.body.kind
    );
}

#[test]
fn higher_order_inlining_keeps_captured_state_outside_local_binders() {
    let src = r"---- MODULE Binding ----
EXTENDS Integers
Repeated(F(_), a) == LET y == F(a) IN F(y)
Test(F(_), a) == \A y \in {0, 1} : F(a) # y
VARIABLES x, y
Init == x = 1 /\ y = 4
Next == x' = 3 - x /\ UNCHANGED y
Safe == /\ Repeated(LAMBDA z : y - z, x) = x
        /\ Repeated(LAMBDA z : z + 1, y) = y + 2
        /\ Test(LAMBDA z : z + y, x)
====";
    for optimize in [false, true] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let result = migrate_str(src, Some("INIT Init NEXT Next INVARIANT Safe"), &opts).unwrap();
        check_clean(&result.code, "binding.spock");
    }
}
