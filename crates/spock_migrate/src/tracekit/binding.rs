//! Prove the shape of a cursor-driven trace before specializing the placeholder.
use super::*;
use crate::{action::unpack_spec,infer::{split_conjuncts,split_disjuncts}};

const BAD:&str="unsupported recording protocol: expected one guarded StreamEvent(cursor) and a single matched advance";

fn named<'a>(m:&'a TlaModule,name:&str)->Result<&'a Expr,String>{
    m.defs.iter().find(|d|d.name==name && d.params.is_empty()).map(|d|&d.body).ok_or_else(||BAD.into())
}

fn occurrences(e:&Expr, name:&str)->usize{
    let mut n=usize::from(matches!(&e.kind,ExprKind::Ident(id) if id==name));
    if let ExprKind::Let{defs,..}=&e.kind {n+=defs.iter().filter(|d|d.name==name).count();}
    crate::parse::map_expr_children_mut(e,&mut |child|{n+=occurrences(child,name);expr(ExprKind::Bool(false))});
    n
}

fn unchanged(e:&Expr,cursor:&str)->bool {
    let ExprKind::Prefix(PrefixOp::Unchanged,x)=&e.kind else{return false};
    **x==ident(cursor)||matches!(&x.kind,ExprKind::TupleLit(items) if items.contains(&ident(cursor)))
}

/// Only the first conjunct may select the action. Any other conjunct of
/// Next must be a frame (e.g. UNCHANGED read), never an extra enabling test.
fn transitions<'a>(m:&'a TlaModule,next:&Expr)->Result<(&'a Expr,Option<&'a Expr>),String>{
    let parts=split_conjuncts(next);
    let [choice,frames @ ..]=parts.as_slice() else{return Err(BAD.into())};
    if !frames.iter().all(|c|matches!(&c.kind,ExprKind::Prefix(PrefixOp::Unchanged,_))){return Err(BAD.into())}
    let mut read=None;
    let mut other=None;
    for arm in split_disjuncts(choice){
        let ExprKind::Ident(name)=&arm.kind else{return Err(BAD.into())};
        let body=named(m,name)?;
        let slot=if occurrences(body,METHOD)>0{&mut read}else{&mut other};
        if slot.replace(body).is_some(){return Err(BAD.into())}
    }
    Ok((read.ok_or(BAD)?,other))
}

fn protocol(step:&Expr)->Result<(String,Expr),String>{
    let parts=split_conjuncts(step);
    let [guards @ ..,read,advance]=parts.as_slice() else{return Err(BAD.into())};
    let ExprKind::Let{defs,body}=&read.kind else{return Err(BAD.into())};
    let Some(event)=defs.first() else{return Err(BAD.into())};
    let ExprKind::Apply{callee,args}=&event.body.kind else{return Err(BAD.into())};
    let [Expr {kind:ExprKind::Ident(cursor),..}]=args.as_slice() else{return Err(BAD.into())};
    if **callee!=ident(METHOD) || !event.params.is_empty() || defs.iter().skip(1).any(|d| d.name==event.name || d.name==*cursor){return Err(BAD.into())}
    let expected=binary(InfixOp::Eq,expr(ExprKind::Postfix(PostfixOp::Prime,Box::new(ident(cursor)))),binary(InfixOp::Add,ident(cursor),expr(ExprKind::Int(1))));
    let not_end=|value|binary(InfixOp::Neq,expr(ExprKind::FieldAccess(Box::new(value),"e".into())),expr(ExprKind::Str("End".into())));
    let tests=split_conjuncts(body);
    if tests.len()<2 || tests[0]!=&not_end(ident(&event.name)) || **advance!=expected {return Err(BAD.into())}
    let probe=not_end(event.body.clone());
    let observer=if guards.is_empty(){probe}else{
        let guard=expr(ExprKind::ConjList(guards.iter().map(|g|(**g).clone()).collect()));
        binary(InfixOp::Implies,guard,probe)
    };
    Ok((cursor.clone(),observer))
}

pub(super) fn instrument(m:&mut TlaModule,cfg:&mut TlcConfig)->Result<String,String>{
    if cfg.check_deadlock!=Some(false) || cfg.invariants.is_empty() || !cfg.properties.is_empty() || cfg.postcondition.is_some() || cfg.symmetry.is_some() || cfg.view.is_some() || !cfg.constraints.is_empty() || !cfg.action_constraints.is_empty(){return Err("replay requires an unfiltered safety model with CHECK_DEADLOCK FALSE".into())}
    let spec=unpack_spec(m,cfg);
    if !spec.fairness.is_empty() || spec.next_expr.is_some(){return Err(BAD.into())}
    let init=named(m,spec.init_op.as_deref().ok_or(BAD)?)?;
    let next=named(m,spec.next_op.as_deref().ok_or(BAD)?)?;
    let (step,other)=if occurrences(next,METHOD)==1 {(next,None)}else{transitions(m,next)?};
    let (cursor,observer)=protocol(step)?;
    let start=binary(InfixOp::Eq,ident(&cursor),expr(ExprKind::Int(1)));
    if !m.variables.contains(&cursor)|| !split_conjuncts(init).contains(&&start) ||other.is_some_and(|gc|!split_conjuncts(gc).iter().any(|c|unchanged(c,&cursor))) {return Err(BAD.into())}
    let names=[ROWS,SHAPE,OBSERVER];
    if m.defs.iter().map(|d|&d.name).chain(&m.variables).chain(m.constants.iter().map(|c|&c.name)).any(|n|names.iter().any(|s|to_snake(n)==to_snake(s))) ||m.defs.iter().map(|d|occurrences(&d.body,METHOD)).sum::<usize>()!=1 || m.assumes.iter().any(|a|occurrences(&a.expr,METHOD)!=0){return Err(BAD.into())}
    m.defs.push(definition(OBSERVER,observer));
    cfg.invariants.push(OBSERVER.into());
    Ok(cursor)
}
