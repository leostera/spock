use rustc_hash::FxHashMap;
use spock_ir::{FnId, PastFormula, Program, Type};

use super::{MonitorPlan, Node, NodeId};
use crate::rt::Error;

#[derive(Default)]
pub(crate) struct Properties {
    pub plan: Option<MonitorPlan<u32>>,
    /// Names in the same order as the plan's roots.
    pub names: Vec<String>,
    /// State predicates in evaluation order, with the first property using each.
    pub predicates: Vec<(FnId, String)>,
}

impl Properties {
    /// Validate every past formula before the engine clones the Program.
    pub fn lower(program: &Program) -> Result<Self, Error> {
        let mut past = Self::default();
        let mut nodes = Vec::new();
        let mut interned = FxHashMap::default();
        let mut roots = Vec::new();
        let mut atoms = FxHashMap::default();
        for property in &program.model.properties {
            let Some(tree) = property.formula.past_safety() else {
                if property.formula.contains_past() {
                    return Err(Error::new(
                        "past formulas require a whole property of the form always(pure-past)",
                    )
                    .at(property.span));
                }
                continue;
            };
            tree.check_depth().map_err(|why| Error::new(why).at(property.span))?;
            for (node, _) in tree.nodes() {
                let PastFormula::State(f) = *node else { continue };
                if !is_state_predicate(program, f) {
                    return Err(Error::new("a past predicate must take one state and return Bool")
                        .at(property.span));
                }
            }
            let mut atom = |f| {
                *atoms.entry(f).or_insert_with(|| {
                    let index = past.predicates.len() as u32;
                    past.predicates.push((f, property.name.clone()));
                    index
                })
            };
            roots.push(lower(tree, &mut nodes, &mut interned, &mut atom));
            past.names.push(property.name.clone());
        }
        if !roots.is_empty() {
            past.plan = Some(MonitorPlan::new(nodes, &roots).map_err(|err| {
                Error::new(format!("invalid past monitor plan: {err:?}")).at(program.model.span)
            })?);
        }
        Ok(past)
    }
}

fn is_state_predicate(program: &Program, f: FnId) -> bool {
    program.fns.get(f.index()).is_some_and(|pred| {
        pred.params == 1
            && pred.locals.first().is_some_and(|local| {
                program.tys.get(local.ty.index()) == Some(&Type::Def(program.state))
            })
            && program.tys.get(pred.ret.index()) == Some(&Type::Bool)
    })
}

fn lower(
    tree: &PastFormula,
    nodes: &mut Vec<Node<u32>>,
    interned: &mut FxHashMap<Node<u32>, NodeId>,
    atom: &mut impl FnMut(FnId) -> u32,
) -> NodeId {
    let mut child = |p| lower(p, nodes, interned, atom);
    let node = match tree {
        PastFormula::State(f) => Node::Atom(atom(*f)),
        PastFormula::Not(p) => Node::Not(child(p)),
        PastFormula::And(p, q) => Node::And(child(p), child(q)),
        PastFormula::Or(p, q) => Node::Or(child(p), child(q)),
        PastFormula::Implies(p, q) => Node::Implies(child(p), child(q)),
        PastFormula::Once(p) => Node::Once(child(p)),
        PastFormula::Historically(p) => Node::Historically(child(p)),
        PastFormula::Since(p, q) => Node::Since(child(p), child(q)),
        PastFormula::Previously(p) => Node::Previously(child(p)),
        PastFormula::WeakPreviously(p) => Node::WeakPreviously(child(p)),
        PastFormula::PrevDistinct(p) => Node::PrevDistinct(child(p)),
    };
    // Structural sharing includes histories across roots. Insertion order is
    // still postorder, so every operand precedes its first use.
    *interned.entry(node).or_insert_with(|| {
        let id = NodeId(nodes.len());
        nodes.push(node);
        id
    })
}

#[test]
fn repeated_histories_share_latches_without_merging_root_labels() {
    use PastFormula::{Not, Once, Previously, State};

    let history = Once(Box::new(Previously(Box::new(State(FnId(0))))));
    let mut nodes = Vec::new();
    let mut interned = FxHashMap::default();
    let mut atom = |f: FnId| f.index() as u32;
    let a = lower(&history, &mut nodes, &mut interned, &mut atom);
    let b = lower(&Not(Box::new(history)), &mut nodes, &mut interned, &mut atom);
    assert_eq!(nodes.len(), 4);
    let plan = MonitorPlan::new(nodes, &[a, b, a]).unwrap();
    assert_eq!(plan.bit_count, 3); // the atom, Once and Not
    let initial = plan.initialize(|_| Ok::<_, ()>(true)).unwrap();
    let next = plan.advance(&initial, super::UserStep::Stutter, |_| Ok::<_, ()>(true)).unwrap();
    let labels = |bits| [0, 1, 2].map(|i| plan.label(bits, i).unwrap());
    assert_eq!(labels(&initial), [false, true, false]);
    assert_eq!(labels(&next), [true, false, true]);
}
