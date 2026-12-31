//! Percolator configures the same primary key for every client.
//! The literal keys are interchangeable, but a separate reference to
//! one client must still prevent that permutation.

use spock_engine::{Backend, Options, Outcome, check_on};
use spock_migrate::{MigrateOptions, migrate_str};

const MODEL: &str = r"---- MODULE Primary ----
EXTENDS Integers, TLC
CONSTANTS CLIENT, F, c1, c2, c3
VARIABLE x
Clients == {c1, c2, c3}
Primary == c1 :> 1 @@ c2 :> 1 @@ c3 :> 1
Symmetry == Permutations(Clients)
Init == x \in CLIENT
Next == UNCHANGED x
Inv == F[x] = 1
====";

const CFG: &str = "CONSTANTS c1 = c1 c2 = c2 c3 = c3 CLIENT <- Clients F <- Primary
SYMMETRY Symmetry
INIT Init
NEXT Next
INVARIANT Inv
";

fn check(src: &str, cfg: &str, optimize: bool) -> (String, Outcome) {
    let opts = MigrateOptions { optimize, ..Default::default() };
    let m = migrate_str(src, Some(cfg), &opts).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let program = spock_types::load("primary.spock", &m.code, None).unwrap();
    let opts = Options { workers: 1, ..Options::exact() };
    let vm = check_on(&program, &opts, Backend::Vm);
    let native = check_on(&program, &opts, Backend::MachineCode);
    assert_eq!(native.outcome, vm.outcome);
    assert_eq!(native.distinct, vm.distinct);
    assert_eq!(native.unchecked, vm.unchecked);
    if vm.outcome == Outcome::Ok {
        assert!(vm.unchecked.is_empty());
        assert_eq!(vm.distinct, if cfg.contains("SYMMETRY") { 1 } else { 3 });
    }
    (m.code, vm.outcome)
}

#[test]
fn literal_map_keys_do_not_pin_clients_under_symmetry() {
    for opt in [false, true] {
        let (code, outcome) = check(MODEL, CFG, opt);
        assert!(code.contains("symmetry = [CLIENT]"), "{code}");
        assert!(code.contains("const F = {c1 -> 1, c2 -> 1, c3 -> 1}"), "{code}");
        assert!(!code.contains("const C1"), "{code}");
        assert_eq!(outcome, Outcome::Ok);
        // The map itself must be invariant, even with no other client uses.
        let asym = MODEL.replace("c3 :> 1", "c3 :> 2");
        let (_, outcome) = check(&asym, CFG, opt);
        assert!(
            matches!(outcome, Outcome::Error { message, .. } if message.contains("constant F"))
        );
        // A property naming one client still pins that client.
        let pinned = MODEL.replace("F[x] = 1", "F[x] = 1 /\\ x # c1");
        let (code, outcome) = check(&pinned, CFG, opt);
        assert!(code.contains("const C1: CLIENT"), "{code}");
        assert!(
            matches!(outcome, Outcome::Error { message, .. } if message.contains("constant C1"))
        );
    }
}

#[test]
fn singleton_and_repeated_keys_keep_their_constant_dependencies() {
    let cfg = CFG.replace("SYMMETRY Symmetry\n", "");
    for opt in [false, true] {
        for (map, inv) in
            [("c1 :> 1", "DOMAIN F # {}"), ("c1 :> 1 @@ c1 :> 2 @@ c2 :> 1 @@ c3 :> 1", "F[x] = 1")]
        {
            let src = MODEL.replace("c1 :> 1 @@ c2 :> 1 @@ c3 :> 1", map).replace("F[x] = 1", inv);
            let (code, outcome) = check(&src, &cfg, opt);
            assert!(code.contains("const C1: CLIENT"), "{code}");
            assert_eq!(outcome, Outcome::Ok);
        }
    }
}
