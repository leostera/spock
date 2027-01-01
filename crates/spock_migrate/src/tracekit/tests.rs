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

#[test]
fn refuses_nonlocal_reads_and_non_sequential_models() {
    for (from,to) in [
        ("pos + 1","pos + 2"),
        ("StreamEvent(pos)","StreamEvent(1)"),
        ("UNCHANGED pos","pos' = pos + 1"),
        ("ev.e # \"End\"","TRUE"),
        ("Safe == value < 10","Safe == StreamEvent(pos).e # \"Stop\""),
        ("pos = 1","pos = 2"),
    ] {
        let mut m=parse_tla(&MODEL.replace(from,to)).unwrap();
        let mut cfg=crate::cfg::parse_cfg(CONFIG).unwrap();
        assert!(binding::instrument(&mut m,&mut cfg).is_err(),"{from}");
    }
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
