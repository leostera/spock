use super::*;
use crate::parse::parse_tla;

const MODEL: &str = r#"---- MODULE Driver ----
EXTENDS Naturals, Sequences
VARIABLE pos, value
StreamEvent(i) == CHOOSE ev: TRUE
Init == /\ pos = 1 /\ value = 0
Sweep == /\ value = 5 /\ value' = 0 /\ UNCHANGED pos
Consume ==
    /\ value # 5
    /\ LET ev == StreamEvent(pos)
           n == ev.amount
       IN /\ ev.e # "End"
          /\ n >= 0
          /\ value' = n
    /\ pos' = pos + 1
Next == Sweep \/ Consume
Safe == value < 10
===="#;
const CONFIG: &str="INIT Init\nNEXT Next\nINVARIANT Safe\nCHECK_DEADLOCK FALSE";

fn rejected(from: &str, to: &str) {
    assert!(from != to, "vacuous mutation {from}");
    let source = MODEL.replace(from, to);
    assert!(source != MODEL, "mutation did not apply: {from}");
    let mut m = parse_tla(&source).unwrap();
    let mut cfg = crate::cfg::parse_cfg(CONFIG).unwrap();
    assert!(binding::instrument(&mut m, &mut cfg).is_err(), "{to}");
}

#[test]
fn refuses_nonlocal_reads_and_non_sequential_models() {
    // The only read is StreamEvent(cursor) on the cursor variable itself.
    rejected("StreamEvent(pos)", "StreamEvent(1)");
    rejected("StreamEvent(pos)", "StreamEvent(pos - 1)");
    rejected("StreamEvent(pos)", "StreamEvent(pos + 1)");
    rejected("StreamEvent(pos)", "StreamEvent(pos + pos)");
    // One read, one advance by exactly one.
    rejected("pos + 1", "pos + 2");
    rejected("pos + 1", "pos");
    rejected("pos + 1", "pos - 1");
    rejected("pos = 1", "pos = 2");
    // The frame/GC arm neither reads nor advances the cursor.
    rejected("UNCHANGED pos", "pos' = pos + 1");
    rejected("UNCHANGED pos", "UNCHANGED pos /\\ StreamEvent(pos).e # \"End\"");
    // A second reading arm, a duplicated read in one step, and a read in a
    // separate operator or safety check are all refused.
    rejected("Next == Sweep \\/ Consume", "Next == Sweep \\/ Consume \\/ Consume");
    rejected(
        "LET ev == StreamEvent(pos)",
        "LET ev == StreamEvent(pos) dup == StreamEvent(pos)",
    );
    rejected("Safe == value < 10", "Safe == value < 10 /\\ StreamEvent(pos).e # \"End\"");
    rejected("Safe == value < 10", "Safe == StreamEvent(pos).e # \"Stop\"");
    rejected("ev.e # \"End\"", "TRUE");
    // No assumption may read the stream either.
    let mut m = parse_tla(&format!("{}\nASSUME StreamEvent(pos).e # \"End\"\n====", MODEL.trim_end_matches("===="))).unwrap();
    let mut cfg = crate::cfg::parse_cfg(CONFIG).unwrap();
    assert!(binding::instrument(&mut m, &mut cfg).is_err(), "assumption read");
    // A second arm that advances the cursor without reading is not a frame.
    rejected(
        "Sweep == /\\ value = 5 /\\ value' = 0 /\\ UNCHANGED pos",
        "Sweep == /\\ value = 5 /\\ value' = 0 /\\ pos' = pos + 1",
    );
    rejected(
        "Sweep == /\\ value = 5 /\\ value' = 0 /\\ UNCHANGED pos",
        "Sweep == /\\ value = 5 /\\ value' = 0 /\\ UNCHANGED pos /\\ StreamEvent(pos).e # \"End\"",
    );
}

#[test]
fn refuses_empty_or_colliding_tags_and_in_band_end() {
    let row=|tag:&str|expr(ExprKind::RecordLit(vec![("e".into(),expr(ExprKind::Str(tag.into())))]));
    let end=row("End");
    for (rows,message) in [
        (vec![row("")], "recording contains an empty event tag"),
        (vec![row("log.store"),row("log_store")], "recording tags collide on one event constructor"),
        (vec![row("End"),row("Amount")], "recording contains a premature End"),
    ] {
        let mut m=parse_tla(MODEL).unwrap();
        assert_eq!(table::install_rows(&mut m,rows),Err(message.into()));
    }
    // The appended row is the only place End may appear.
    let mut m=parse_tla(MODEL).unwrap();
    assert!(table::install_rows(&mut m,vec![row("Amount"),end]).is_ok());
}

#[test]
fn matches_and_observes_end_only_after_gc_without_demanding_end_payload() {
    let mut m=parse_tla(MODEL).unwrap();
    let mut cfg=crate::cfg::parse_cfg(CONFIG).unwrap();
    let cursor=binding::instrument(&mut m,&mut cfg).unwrap();
    crate::parse::inline_primed_arg_calls(&mut m,&cfg);
    crate::action::prepare_spec(&mut m,&cfg).unwrap();
    let mut rows:Vec<Expr>=[5,3].into_iter().map(|x|expr(ExprKind::RecordLit(vec![("amount".into(),expr(ExprKind::Int(x))),("e".into(),expr(ExprKind::Str("Amount".into())))]))).collect();
    rows.push(expr(ExprKind::RecordLit(vec![("e".into(),expr(ExprKind::Str("End".into())))])));
    table::install_rows(&mut m,rows).unwrap();
    let out=crate::emit::emit_configured(&m,&cfg,&MigrateOptions{optimize:false,keep_typeok:true,..Default::default()});
    assert!(out.typecheck_errors.is_empty(),"{:?}\n{}",out.typecheck_errors,out.code);
    let program=spock_types::load("example.spock",&out.code,None).unwrap();
    assert_eq!(program.model.invariants.len(),2);
    for backend in [spock_engine::Backend::Vm,spock_engine::Backend::MachineCode]{
        let graph=spock_engine::explore_graph(&program,&spock_engine::GraphOptions{backend,..Default::default()}).unwrap_or_else(|e|panic!("{e}\n{}",out.code));
        assert!(!graph.truncated,"{:?}\n{}",graph.stopped_reason,out.code);
        let field=graph.field_names().iter().position(|name|name==&cursor).unwrap();
        let positions:Vec<_>=(0..graph.state_count()).map(|i|graph.decode_field(i,field).unwrap()).collect();
        assert_eq!(positions,[1,2,2,3].map(spock_ir::Value::Int));
        assert_eq!(graph.invariant_violations.get("State::tracekit_not_end"),Some(&3));
    }
}

#[test]
fn replaces_only_the_reviewed_placeholder_and_keeps_other_unbounded_choose() {
    // A different StreamEvent body is not the reviewed placeholder: installing
    // rows must refuse it rather than silently overriding whatever it means.
    let mut changed = parse_tla(&MODEL.replace("CHOOSE ev: TRUE", "CHOOSE ev \\in {1, 2}: TRUE")).unwrap();
    let row = |n: i64| expr(ExprKind::RecordLit(vec![
        ("amount".into(), expr(ExprKind::Int(n))),
        ("e".into(), expr(ExprKind::Str("Amount".into()))),
    ]));
    assert_eq!(table::install_rows(&mut changed, vec![row(5)]), Err("not the TraceKit placeholder".into()));
    let mut bounded_body = parse_tla(&MODEL.replace("CHOOSE ev: TRUE", "ev")).unwrap();
    assert_eq!(table::install_rows(&mut bounded_body, vec![row(5)]), Err("not the TraceKit placeholder".into()));

    // With the placeholder installed, any *other* unbounded CHOOSE still reaches
    // the importer and is diagnosed; the binding never resolves it for the model.
    let other = MODEL.replace("Safe == value < 10", "Safe == value < (CHOOSE y : y > 10)");
    assert!(other != MODEL);
    let mut m = parse_tla(&other).unwrap();
    let mut cfg = crate::cfg::parse_cfg(CONFIG).unwrap();
    let cursor = binding::instrument(&mut m, &mut cfg).unwrap();
    assert_eq!(cursor, "pos");
    crate::parse::inline_primed_arg_calls(&mut m, &cfg);
    crate::action::prepare_spec(&mut m, &cfg).unwrap();
    table::install_rows(&mut m, vec![row(5)]).unwrap();
    let out = crate::emit::emit_configured(&m, &cfg, &MigrateOptions { optimize: false, keep_typeok: true, ..Default::default() });
    assert!(
        out.typecheck_errors.iter().any(|e| e == "cannot evaluate unbounded CHOOSE"),
        "{:?}",
        out.typecheck_errors
    );
}
