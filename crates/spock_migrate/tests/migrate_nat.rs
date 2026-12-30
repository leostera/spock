//! Unsupported primes and unbounded choices must never produce placeholder values.
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn model(body: &str) -> String {
    format!("---- MODULE Infinite ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n")
}

fn refuses(body: &str, cfg: &str) {
    for optimize in [true, false] {
        let r = migrate_str(
            &model(body),
            Some(cfg),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(!r.typecheck_errors.is_empty(), "{body}, optimize={optimize}\n{}", r.code);
    }
}

#[test]
fn unsupported_prime_is_not_false() {
    refuses(
        "CONSTANT C\nInit == x = FALSE\nNext == x' = C'\nInv == ~x",
        &format!("{CFG}CONSTANT C = TRUE\n"),
    );
}

#[test]
fn unsupported_choose_has_no_fabricated_domain() {
    refuses("Init == x = 1\nNext == UNCHANGED x\nInv == x = (CHOOSE y : y = 1)", CFG);
}
