//! Opt-in migration to an in-memory verification model. The model contains private
//! input and a deliberately failing End observer: never write it as a normal import.
mod binding;
mod table;
#[cfg(test)] mod tests;
pub mod recording;

use std::collections::{BTreeSet, HashMap};
use std::path::Path;
use crate::{MigrateObserver, MigrateOptions, TlcConfig, ast::*, cfg::AssignKind, infer::to_snake};
use sha2::{Digest,Sha256};

const METHOD: &str = "StreamEvent";
const OBSERVER: &str = "TracekitNotEnd";
const SHAPE: &str = "TracekitEventShape";
const ROWS: &str = "TracekitRows";
// Contract of the reviewed TraceKit implementation; not an authorization to
// execute a Java override. A changed declaration requires a fresh review.
const TRACEKIT: &str = "1fc391b6d5d06468dc25fdc917aee6300ab4440176d342ed721dd9c237a4db09";

#[derive(Default)]
struct Sources {
    pinned: bool,
    digest: Sha256,
}
impl MigrateObserver for Sources {
    fn on_file_read(&mut self, path:&Path, content:&str) {
        let hash = Sha256::digest(content.as_bytes());
        if path.file_name().is_some_and(|n| n == "TraceKit.tla") {
            self.pinned = format!("{hash:x}") == TRACEKIT;
        }
        self.digest.update(hash);
    }
    fn on_missing_probe(&mut self,_:&Path) {}
}

/// Before merging, accept only the unambiguous EXTENDS form. Never resolve
/// this by searching the flattened module for a matching CHOOSE expression.
pub(super) fn check_origin(root:&TlaModule, modules:&HashMap<String,TlaModule>, cfg:&TlcConfig)->Result<(),String> {
    if !root.extends.iter().any(|d| d=="TraceKit") || !modules.contains_key("TraceKit")
        || cfg.constants.iter().any(|a| a.module.is_some() || matches!(a.kind, AssignKind::Override(_)) || a.name == METHOD)
        || modules.iter().any(|(name,m)| {
            name.contains('!') || !m.instances.is_empty() || m.constants.iter().any(|v|v.name==METHOD)
                || m.variables.iter().any(|v|v==METHOD) || (name!="TraceKit" && m.defs.iter().any(|d|d.name==METHOD))
        }) {
        return Err("recorded replay requires an unshadowed direct EXTENDS TraceKit without overrides".into());
    }
    Ok(())
}

/// The only consumer of this program must classify the End observer and
/// verify cursor edges, complete exploration and FIFO retention together.
///
/// The immutable table installed by [`table::install`] matches the Java reader
/// only under the invariant [`binding::instrument`] enforces: every user
/// `StreamEvent` occurrence is `StreamEvent(cursor)` (plus the observer the
/// builder installs behind the same guard), the cursor starts at 1, a reading
/// step advances it by exactly one, the frame/GC arm is `UNCHANGED cursor` and
/// reads nothing, and no other definition, assumption or configured invariant
/// reads the stream. Under it every model read index equals that state's cursor
/// and the cursor never decreases, so a read can never ask for an index the
/// 4096-entry FIFO already evicted (index == loaded). The consumer still checks
/// this over the explored graph and reports `Incomplete` rather than `Accepted`
/// when its conservative window cannot prove it.
pub struct Replay {
    pub program: spock_ir::Program,
    pub cursor: String,
    pub observer: String,
    pub source_digest: String,
}

pub fn prepare(path:&Path, cfg_path:&Path, recording:&recording::CompletedRecording)->Result<Replay,String>{
    let mut sources=Sources::default();
    let text=std::fs::read_to_string(cfg_path).map_err(|_|"cannot read TraceKit configuration")?;
    sources.on_file_read(cfg_path,&text);
    let mut cfg=crate::cfg::parse_cfg(&text)?;
    let mut module=crate::parse::recorded_module(path,&mut cfg,&mut Some(&mut sources))?;
    if !sources.pinned {return Err("unrecognized TraceKit module: expected the reviewed StreamEvent declaration".into())}
    crate::cfg_checks::apply_overrides(&mut module,&mut cfg)?;
    crate::validate_cfg(&module,&cfg)?;
    let cursor=binding::instrument(&mut module,&mut cfg)?;
    crate::parse::inline_primed_arg_calls(&mut module,&cfg);
    crate::membership::expand_record_membership(&mut module,&cfg);
    crate::action::prepare_spec(&mut module,&cfg)?;
    table::install(&mut module,recording)?;
    let options=MigrateOptions{ optimize:false,keep_typeok:true,..Default::default() };
    let out=crate::emit::emit_configured(&module,&cfg,&options);
    // Do not forward inferred names, source fragments, diagnostics or event data.
    if !out.typecheck_errors.is_empty() || !out.diagnostics.is_empty(){
        return Err(format!("unsupported recording or model layout: {} type errors, {} diagnostics",out.typecheck_errors.len(),out.diagnostics.len()));
    }
    let program=spock_types::load("recorded.spock",&out.code,None).map_err(|_|"recording model failed to load")?;
    let expected=cfg.invariants.iter().map(|n|format!("State::{}",to_snake(n))).collect::<BTreeSet<_>>();
    let actual=program.model.invariants.iter().map(|id|program.fns[id.index()].name.clone()).collect::<BTreeSet<_>>();
    if expected.len()!=cfg.invariants.len() || actual!=expected {return Err("recording lost a configured safety check".into())}
    Ok(Replay{program,cursor:to_snake(&cursor),observer:format!("State::{}",to_snake(OBSERVER)),source_digest:format!("{:x}",sources.digest.finalize())})
}

fn expr(kind:ExprKind)->Expr{Expr::new(kind,Span::default())}
fn ident(name:&str)->Expr{expr(ExprKind::Ident(name.into()))}
fn binary(op:InfixOp,l:Expr,r:Expr)->Expr{expr(ExprKind::Infix(op,Box::new(l),Box::new(r)))}
fn definition(name:&str,body:Expr)->OpDef{OpDef{name:name.into(),params:vec![],body,is_local:false,is_recursive:false,is_theorem:false,span:Span::default()}}
