//! Build an immutable, one-based table and an exact record-layout hint. Never
//! widen a missing field into a key: both Has and DOMAIN can observe absence.
use super::*;
use crate::infer::to_variant_name;
use crate::tracekit::recording::Value;
use std::collections::BTreeMap;

const BAD:&str="unsupported TraceKit event shape";

fn seq(domain:Expr)->Expr {
    expr(ExprKind::Apply {callee:Box::new(ident("Seq")),args:vec![domain]})
}

fn literal(value:&Value)->Result<Expr,String>{
    Ok(match value {
        Value::Bool(b)=>expr(ExprKind::Bool(*b)),
        Value::Int(i)=>expr(ExprKind::Int(i64::from(*i))),
        Value::String(s)=>expr(ExprKind::Str(s.clone())),
        Value::Tuple(items)=>expr(ExprKind::TupleLit(items.iter().map(literal).collect::<Result<_,_>>()?)),
        Value::Record(fields)=>{
            let mut out=Vec::new();
            let mut seen=BTreeSet::new();
            for (name,val) in fields {
                if !name.starts_with(|c:char| c.is_ascii_alphabetic()) || !name.chars().all(|c|c.is_ascii_alphanumeric()||c=='_') || !seen.insert(to_snake(name)) {return Err(BAD.into())}
                out.push((name.clone(),literal(val)?));
            }
            expr(ExprKind::RecordLit(out))
        }
    })
}

// Empty arrays provide no element evidence; refine their type from a
// nonempty array at the same path. Never guess a value or a missing key.
fn merge(a:&mut Expr,b:Expr)->Result<(),String>{
    if *a==b || matches!(&b.kind,ExprKind::SetLit(v) if v.is_empty()){return Ok(())}
    match (&mut a.kind,b.kind) {
        (ExprKind::SetLit(v),other) if v.is_empty()=>a.kind=other,
        (ExprKind::Apply{args,..},ExprKind::Apply{args:mut other,..})=>merge(&mut args[0],other.remove(0))?,
        (ExprKind::RecordSet(xs),ExprKind::RecordSet(ys)) if xs.len()==ys.len()=>{
            for ((k,x),(key,y)) in xs.iter_mut().zip(ys) {
                if *k!=key {return Err(BAD.into())}
                merge(x,y)?;
            }
        }
        _=>return Err("incompatible field types or nested layouts within one TraceKit variant".into()),
    }
    Ok(())
}

// Singleton tuples are sequences in the importer. Emit the whole table as one
// tuple literal: a balanced tree of `\o` concatenations makes emission of a
// long recording quadratic (76s for 4096 events, 0.2s as one literal).
fn sequence(rows:&[Expr])->Expr{
    expr(ExprKind::TupleLit(rows.to_vec()))
}

/// Replace the reviewed `StreamEvent` placeholder with an immutable table of the
/// completed recording plus a trailing `End` row. This is sound only under the
/// protocol invariant `binding::instrument` enforces (sole `StreamEvent(cursor)`
/// read, cursor starts at 1 and advances by one per read, non-reading GC arm,
/// no other `StreamEvent` anywhere): it makes every read index equal the state's
/// own cursor, which is nondecreasing, so the 4096-entry FIFO can never evict a
/// value before the model reads it. The verdict consumer re-proves that window
/// over the explored graph before reporting `Accepted`.
pub(super) fn install(module:&mut TlaModule,recording:&recording::CompletedRecording)->Result<(),String>{
    let mut rows=recording.events().iter().map(literal).collect::<Result<Vec<_>,_>>()?;
    rows.push(literal(&Value::Record(BTreeMap::from([("e".into(),Value::String("End".into()))])))?);
    install_rows(module,rows)
}

pub(super) fn install_rows(module:&mut TlaModule,rows:Vec<Expr>)->Result<(),String>{
    let mut variants=BTreeMap::new();
    // Two tags that differ only in punctuation would name one constructor and
    // silently merge distinct events. Require one tag per constructor name.
    let mut ctors:BTreeMap<String,String>=BTreeMap::new();
    for (index,row) in rows.iter().enumerate(){
        let ExprKind::RecordLit(fields)=&row.kind else{return Err(BAD.into())};
        let Some((_,tag))=fields.iter().find(|(k,_)|k=="e") else{return Err(BAD.into())};
        let ExprKind::Str(name)=&tag.kind else{return Err(BAD.into())};
        if name.is_empty(){return Err("recording contains an empty event tag".into())}
        if name=="End" && index+1!=rows.len(){return Err("recording contains a premature End".into())}
        if ctors.insert(to_variant_name(name),name.clone()).is_some_and(|old|old!=*name){return Err("recording tags collide on one event constructor".into())}
        let keys=fields.iter().map(|(k,_)|k.clone()).collect::<Vec<_>>();
        let mut layout=shape_row(row)?;
        let ExprKind::RecordSet(domains)=&mut layout.kind else{return Err(BAD.into())};
        let Some((_,domain))=domains.iter_mut().find(|(k,_)|k=="e") else{return Err(BAD.into())};
        *domain=expr(ExprKind::SetLit(vec![tag.clone()]));
        let old=variants.entry((name.clone(),keys)).or_insert_with(||layout.clone());
        merge(old,layout).map_err(|e|format!("event {}: {e}",index+1))?;
    }
    let hint=variants.into_values().reduce(|a,b|binary(InfixOp::Cup,a,b)).ok_or(BAD)?;
    let op=module.defs.iter_mut().find(|d|d.name==METHOD).ok_or(BAD)?;
    let [param]=&op.params[..] else{return Err(BAD.into())};
    if !matches!(&op.body.kind,ExprKind::Choose{domain:None,body,..} if matches!(body.kind,ExprKind::Bool(true))){return Err("not the TraceKit placeholder".into())}
    op.body=expr(ExprKind::FuncApply{base:Box::new(ident(ROWS)),args:vec![ident(&param.name)]});
    module.defs.push(definition(SHAPE,hint));
    module.defs.push(definition(ROWS,sequence(&rows)));
    Ok(())
}

fn shape_row(row:&Expr)->Result<Expr,String>{
    let ExprKind::RecordLit(fields)=&row.kind else{return Err(BAD.into())};
    let mut domains=Vec::new();
    for (name,val) in fields {
        domains.push((name.clone(),shape_expr(val)?));
    }
    Ok(expr(ExprKind::RecordSet(domains)))
}

fn shape_expr(value:&Expr)->Result<Expr,String>{
    Ok(match &value.kind {
        ExprKind::Bool(_)=>expr(ExprKind::BoolSet),
        ExprKind::Int(_)=>expr(ExprKind::IntSet),
        ExprKind::Str(_)=>expr(ExprKind::StrSet),
        ExprKind::TupleLit(items)=>{
            let mut elem=expr(ExprKind::SetLit(vec![]));
            for item in items {merge(&mut elem,shape_expr(item)?)?;}
            seq(elem)
        }
        ExprKind::RecordLit(fields)=>{
            let mut domains=Vec::new();
            for (name,val) in fields {
                domains.push((name.clone(),shape_expr(val)?));
            }
            expr(ExprKind::RecordSet(domains))
        }
        _=>return Err(BAD.into()),
    })
}
