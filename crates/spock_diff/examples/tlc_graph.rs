//! Compare a migrated model with TLC's independently generated DOT graph.
//! Run through redteam/voiys/graphs.py, which validates the TLC completion log.
#[path = "tlc/split.rs"]
mod split;
#[path = "tlc/values.rs"]
mod values;
use rustc_hash::FxHashMap;
use serde_json::{Value as Json, json};
use spock_diff::canonical::CanonicalValue;
use spock_diff::isomorphism::{IsoResult, check_isomorphism, try_exact_state_isomorphism};
use spock_engine::{ExploredGraph, GraphOptions, explore_graph};
use std::{
    collections::VecDeque,
    env, fs,
    io::{BufRead, BufReader},
};

type Labels = Result<FxHashMap<Vec<CanonicalValue>, u32>, String>;

fn dot(
    input: impl BufRead,
    fields: &[&str],
    expected: usize,
) -> Result<(ExploredGraph, Labels), String> {
    let mut ids = FxHashMap::default();
    let mut edges = Vec::new();
    let mut labels: Labels = Ok(FxHashMap::default());
    let mut initial = 0;
    let mut lines = input.lines();
    for expected in [
        "strict digraph DiskGraph {",
        "node [shape=box,style=rounded]",
        "nodesep=0.35;",
        "subgraph cluster_graph {",
        "color=\"white\";",
    ] {
        if !matches!(lines.next(),Some(Ok(line)) if line==expected) {
            return Err("unexpected DOT header".into());
        }
    }
    let mut closed = 0;
    for line in lines {
        let line = line.map_err(|e| e.to_string())?;
        if line == "}" {
            closed += 1;
            continue;
        }
        if closed != 0 {
            return Err("trailing DOT contents".into());
        }
        if line.starts_with("{rank = same; ") && line.ends_with('}') && !line.contains("->") {
            continue;
        }
        let (id, rest) = line.split_once(' ').ok_or("missing node ID")?;
        let id = id.parse::<i64>().map_err(|_| "invalid node ID")?;
        if let Some(edge) = rest.strip_prefix("-> ") {
            let dest = edge
                .strip_suffix(" [label=\"\",color=\"black\",fontcolor=\"black\"];")
                .ok_or("unknown edge style")?;
            edges.push((id, dest.parse::<i64>().map_err(|_| "invalid edge")?));
            continue;
        }
        let def = rest.strip_prefix("[label=").ok_or("unknown node syntax")?;
        let mut reader = serde_json::Deserializer::from_str(def).into_iter::<String>();
        let label = reader.next().ok_or("missing label")?.map_err(|_| "bad DOT quoting")?;
        let style = &def[reader.byte_offset()..];
        let index = ids.len();
        if style == ",style = filled]" {
            if index != initial {
                return Err("noncontiguous initial nodes".into());
            }
            initial += 1;
        } else if !style.starts_with(",tooltip=\"") || !style.ends_with("\"];") {
            return Err("unknown node style".into());
        }
        if index >= expected || ids.insert(id, index as u32).is_some() {
            return Err("duplicate or excess node".into());
        }
        if let Ok(table) = &mut labels {
            match values::state(&label, fields) {
                Ok(state) => {
                    if table.insert(state, index as u32).is_some() {
                        labels = Err("ambiguous reference labels".into())
                    }
                }
                Err(e) => labels = Err(e),
            }
        }
    }
    if closed != 2 || initial == 0 || ids.len() != expected {
        return Err("incomplete or empty reference".into());
    }
    let mut succs = vec![Vec::new(); expected];
    for (src, dst) in edges {
        let a = ids.get(&src).ok_or("undefined source")?;
        let b = ids.get(&dst).ok_or("undefined successor")?;
        succs[*a as usize].push(*b);
    }
    let mut deadlock_states = vec![];
    let mut state_depth = vec![0; expected];
    state_depth[..initial].fill(1);
    let mut queue: VecDeque<usize> = (0..initial).collect();
    while let Some(i) = queue.pop_front() {
        let out = &mut succs[i];
        out.sort_unstable();
        out.dedup();
        if out.is_empty() {
            deadlock_states.push(i as u32)
        }
        for &k in out.iter() {
            if state_depth[k as usize] == 0 {
                state_depth[k as usize] = state_depth[i] + 1;
                queue.push_back(k as usize);
            }
        }
    }
    if state_depth.contains(&0) {
        return Err("unreachable reference node".into());
    }
    let depth = *state_depth.iter().max().ok_or("no reference nodes")?;
    // Only the rooted topology is consumed by the isomorphism verifier.
    let g = ExploredGraph::from_topology(initial, state_depth, depth, deadlock_states, &succs);
    Ok((g, labels))
}

// TLC's DOT lists retained edges only. The engine also knows whether a raw
// successor was discarded by a constraint when deciding a deadlock. Compare
// sinks on the two retained graphs, leaving actual checker verdicts separate.
fn retained_topology(g: &mut ExploredGraph, reference: &ExploredGraph) -> IsoResult {
    g.deadlock_states =
        (0..g.state_count()).filter(|&i| g.successors(i).is_empty()).map(|i| i as u32).collect();
    g.deadlocks = g.deadlock_states.len() as u64;
    check_isomorphism(g, reference, None)
}

fn compare() -> Result<Json, String> {
    let expected =
        env::args().nth(1).and_then(|x| x.parse::<usize>().ok()).ok_or("missing count")?;
    let limit = env::args().nth(2).and_then(|x| x.parse::<u64>().ok()).ok_or("missing limit")?;
    if expected == 0 || expected as u64 > limit || limit > 1_000_000 {
        return Err("empty or oversized reference".into());
    }
    let source = fs::read_to_string("probe.spock").map_err(|e| e.to_string())?;
    let p =
        spock_types::load("probe.spock", &source, Some("probe")).map_err(|e| format!("{e:?}"))?;
    let log = fs::read_to_string("migration.log").map_err(|e| e.to_string())?;
    let (strings, sentinel, variants) = values::metadata(&log)?;
    values::validate_tags(&variants, || {
        fs::read_to_string("graph.cfg").map_err(|e| e.to_string())
    })?;
    let layout = split::Layout::new(&p, &log, &variants)?;
    let fields = layout.names.iter().map(String::as_str).collect::<Vec<_>>();
    let opts = GraphOptions { max_states: limit, ..GraphOptions::default() };
    let mut g = explore_graph(&p, &opts)?;
    if g.truncated
        || g.stopped_reason.is_some()
        || !g.assumptions_failed.is_empty()
        || g.initial_count == 0
    {
        return Err(g
            .truncation_reason
            .unwrap_or_else(|| "empty or incomplete exploration".into()));
    }
    let input = fs::File::open("graph.dot").map_err(|e| e.to_string())?;
    let (reference, table) = dot(BufReader::new(input), &fields, expected)?;
    let mut names = values::SourceNames::default();
    let labels = table.and_then(|table| {
        const ABSENT: &str = "state absent from reference labels";
        let decode = |names: &mut values::SourceNames| {
            (0..g.state_count())
                .map(|i| {
                    let state = g.decode_state(i);
                    let vals = layout.decode(&state, |v| {
                        values::translated(&p, v, &strings, sentinel, &variants, names)
                    })?;
                    table.get(&vals).copied().ok_or_else(|| ABSENT.to_string())
                })
                .collect::<Result<Vec<_>, _>>()
        };
        // Try literal equality first. Infer a single inverse across every
        // reference state, never one independently for each pair of records.
        let exact = decode(&mut names);
        if matches!(&exact, Err(e) if e == ABSENT) {
            let cfg = fs::read_to_string("graph.cfg").map_err(|e| e.to_string())?;
            names.bind_atoms(&p, &cfg, &strings)?;
            if !names.atoms.is_empty() {
                let atoms = decode(&mut names);
                if !matches!(&atoms, Err(e) if e == ABSENT) {
                    return atoms;
                }
            }
            for value in table.keys().flatten() {
                names.observe(value);
            }
            return decode(&mut names);
        }
        exact
    });
    let identity = (0..expected as u32).collect::<Vec<_>>();
    let verified =
        matches!(&labels,Ok(v) if try_exact_state_isomorphism(&g,&reference,v,&identity).is_some());
    let status = if verified {
        "labelled-isomorphism"
    } else {
        match retained_topology(&mut g, &reference) {
            IsoResult::Isomorphic { .. } => "topology-only",
            IsoResult::NotIsomorphic => "different-graph",
            IsoResult::Unknown(_) => "undecided",
        }
    };
    let stats = |a: &ExploredGraph| json!({"states":a.state_count(),"initial":a.initial_count,"depth":a.depth,"edges":a.edge_count()});
    let mut report = json!({"status":status,"spock":stats(&g),"tlc":stats(&reference),"label_issue":labels.err()});
    if verified && !names.atoms.is_empty() {
        report["model_value_renamings"] = json!(names.atoms);
    }
    if verified && !names.used.is_empty() {
        report["record_field_renamings"] = json!(names.used);
    }
    Ok(report)
}

fn main() {
    let result = compare().unwrap_or_else(|reason| json!({"status":"incomplete","reason":reason}));
    println!("{result}");
}

#[cfg(test)]
mod tests {
    use super::*;
    use spock_diff::canonical::CanonicalValue as V;
    use spock_diff::isomorphism::verify_bijection;
    const HEADER: &str = "strict digraph DiskGraph {\nnode [shape=box,style=rounded]\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n";
    fn graph(edges: &[(i32, i32)]) -> String {
        let mut s = format!(
            "{HEADER}1 [label=\"x = 1\",style = filled]\n2 [label=\"x = 2\",tooltip=\"x = 2\"];\n"
        );
        for (a, b) in edges {
            s.push_str(&format!("{a} -> {b} [label=\"\",color=\"black\",fontcolor=\"black\"];\n"));
        }
        s.push_str("}\n}\n");
        s
    }
    #[test]
    fn equal_counts_cannot_hide_a_changed_edge_or_label() {
        let a = graph(&[(1, 2), (2, 1)]);
        let b = graph(&[(1, 2), (2, 2)]);
        let (a, labels) = dot(a.as_bytes(), &["x"], 2).unwrap();
        let (b, _) = dot(b.as_bytes(), &["x"], 2).unwrap();
        assert_eq!(labels.unwrap()[&vec![V::Int(2)]], 1);
        assert!(verify_bijection(&a, &a, &[0, 1]));
        assert!(try_exact_state_isomorphism(&a, &a, &[0, 1], &[1, 0]).is_none());
        assert!(try_exact_state_isomorphism(&a, &b, &[0, 1], &[0, 1]).is_none());
    }
    #[test]
    fn reject_incomplete_or_disconnected_exports() {
        let full = graph(&[(1, 2)]);
        for text in [
            graph(&[(2, 2)]),
            graph(&[(1, 3)]),
            full[..full.len() - 2].into(),
            full.replace("style = filled", "style = dashed"),
        ] {
            assert!(dot(text.as_bytes(), &["x"], 2).is_err());
        }
        assert!(dot(full.as_bytes(), &["x"], 3).is_err());
        assert!(dot(full.as_bytes(), &["x"], 0).is_err());
    }
    #[test]
    fn enum_decoding_is_injective_within_each_type() {
        let parse = |s: &str| values::metadata(&format!("  - string-set labels: {s}")).map(|v| v.0);
        for invalid in [
            r#"{"T":[["a","Foo"],["a","Bar"]]}"#,
            r#"{"T":[["a","Foo"],["b","Foo"]]}"#,
            r#"{"T":[["a","Foo"],["a","Foo"]]}"#,
            r#"{"T":[["a","Foo"]],"T":[["b","Bar"]]}"#,
            r#"{"T":[]} {}"#,
        ] {
            assert!(parse(invalid).is_err(), "{invalid}");
        }
        let labels = parse(r#"{"T":[["a","Foo"],["b","Bar"]],"U":[["a","Foo"]]}"#).unwrap();
        assert_eq!(labels["T"]["Foo"], "a");
        assert_eq!(labels["T"]["Bar"], "b");
        assert_eq!(labels["U"]["Foo"], "a");
    }

    #[test]
    fn atom_labels_require_a_matching_configured_constant() {
        let source = r#"---- MODULE Status ----
CONSTANTS READY, DONE
VARIABLE x
Init == x = READY
Next == x' = DONE
===="#;
        let cfg = "CONSTANTS READY = READY DONE = DONE\nINIT Init\nNEXT Next";
        let m = spock_migrate::migrate_str(source, Some(cfg), &Default::default()).unwrap();
        let p = spock_types::load("status.spock", &m.code, None).unwrap();
        let empty = values::Strings::new();
        let decode = |cfg: &str| {
            let mut names = values::SourceNames::default();
            names.bind_atoms(&p, cfg, &empty)?;
            let g = explore_graph(&p, &GraphOptions::default()).unwrap();
            let first = g.decode_state(0);
            values::translated(&p, &first[0], &empty, None, &Default::default(), &mut names)
        };
        assert_eq!(decode(cfg).unwrap(), V::Atom("READY".into()));
        assert_eq!(decode("INIT Init\nNEXT Next").unwrap(), V::Atom("ready_atom".into()));
        assert!(decode("CONSTANTS READY = DONE DONE = READY").is_err());
        assert!(decode("CONSTANTS READY = READY READY = ready_atom").is_err());
        assert!(decode("CONSTANTS READY = READY Items = {ready_atom}").is_err());
    }

    #[test]
    fn migration_round_trips_tagged_records_and_transparent_sum_keys() {
        let source = r#"---- MODULE Channel ----
CONSTANT Nodes
VARIABLES inbox, ready
Messages == [type: {"ack!"}, fromPeer: Nodes] \cup [type: {"abort!"}]
All == {"router"} \cup Nodes
Init == /\ inbox = {[type |-> "ack!", fromPeer |-> n] : n \in Nodes} \cup {[type |-> "abort!"]}
        /\ ready = [p \in All |-> TRUE]
Next == UNCHANGED <<inbox, ready>>
TypeOK == /\ inbox \subseteq Messages /\ ready \in [All -> BOOLEAN]
===="#;
        let cfg = "CONSTANT Nodes = {n1}\nINIT Init\nNEXT Next\nINVARIANT TypeOK";
        let m = spock_migrate::migrate_str(
            source,
            Some(cfg),
            &spock_migrate::MigrateOptions { optimize: false, ..Default::default() },
        )
        .unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        let p = spock_types::load("channel.spock", &m.code, None).unwrap();
        let g = explore_graph(&p, &GraphOptions::default()).unwrap();
        assert_eq!(g.state_count(), 1);
        let log =
            m.optimizations_applied.iter().map(|line| format!("  - {line}\n")).collect::<String>();
        let (strings, sentinel, variants) = values::metadata(&log).unwrap();
        assert!(variants.values().any(|v| v.values().any(Option::is_none)), "{log}\n{}", m.code);
        assert!(variants.values().any(|v| v.values().any(Option::is_some)), "{log}\n{}", m.code);
        let decode = |labels: &values::Variants| {
            let mut names = values::SourceNames::default();
            g.decode_state(0)
                .iter()
                .map(|v| values::translated(&p, v, &strings, sentinel, labels, &mut names))
                .collect::<Result<Vec<_>, _>>()
        };
        let expected = values::state(r#"/\ inbox = {[type |-> "ack!", fromPeer |-> n1], [type |-> "abort!"]} /\ ready = ("router" :> TRUE @@ n1 :> TRUE)"#, &["inbox","ready"]).unwrap();
        assert_eq!(decode(&variants).unwrap(), expected);
        assert!(decode(&values::Variants::new()).is_err());
        let mut damaged = variants;
        for record in damaged.values_mut().flat_map(|ctors| ctors.values_mut()).flatten() {
            if !record.2.is_empty() {
                record.2[0] = "wrongField".into();
            }
        }
        assert!(decode(&damaged).is_err());
    }

    #[test]
    fn split_sets_require_a_complete_typed_partition() {
        let source = r#"---- MODULE Channel ----
VARIABLE msgs
Message == [type: {"1a"}, fromPeer: {1}] \cup [type: {"1b"}, seq: {2}]
Init == msgs = {}
Next == \/ msgs' = msgs \cup {[type |-> "1a", fromPeer |-> 1]}
        \/ msgs' = msgs \cup {[type |-> "1b", seq |-> 2]}
TypeOK == msgs \subseteq Message
===="#;
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK";
        let m = spock_migrate::migrate_str(
            source,
            Some(cfg),
            &spock_migrate::MigrateOptions { optimize: true, ..Default::default() },
        )
        .unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        let p = spock_types::load("channel.spock", &m.code, None).unwrap();
        let g = explore_graph(&p, &GraphOptions::default()).unwrap();
        let log =
            m.optimizations_applied.iter().map(|line| format!("  - {line}\n")).collect::<String>();
        assert!(log.contains("tag-set splitting:"), "{log}\n{}", m.code);
        let (strings, sentinel, variants) = values::metadata(&log).unwrap();
        let layout = split::Layout::new(&p, &log, &variants).unwrap();
        assert_eq!(layout.names, ["msgs"]);
        let mut names = values::SourceNames::default();
        let states = (0..g.state_count())
            .map(|i| {
                let state = g.decode_state(i);
                layout
                    .decode(&state, |v| {
                        values::translated(&p, v, &strings, sentinel, &variants, &mut names)
                    })
                    .unwrap()
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(states.len(), 4);
        let both = values::state(
            r#"msgs = {[type |-> "1a",fromPeer |-> 1],[type |-> "1b",seq |-> 2]}"#,
            &["msgs"],
        )
        .unwrap();
        assert!(states.contains(&both));
        assert!(split::Layout::new(&p, &log.replace("into 2", "into 3"), &variants).is_err());
        assert!(split::Layout::new(&p, &log.repeat(2), &variants).is_err());
        assert!(split::Layout::new(&p, &log, &values::Variants::new()).is_err());
    }

    #[test]
    fn variant_labels_require_unique_constructors_tags_and_payload_fields() {
        let parse = |s: &str| values::metadata(&format!("  - variant labels: {s}")).map(|v| v.2);
        for invalid in [
            r#"[["S","A",null],["S","A",null]]"#,
            r#"[["S","A",null],["S","B",["k","a",[]]]]"#,
            r#"[["S","A",["k","a",[]]],["S","B",["type","b",[]]]]"#,
            r#"[["S","A",["k","a",[]]],["S","B",["k","a",[]]]]"#,
            r#"[["S","A",["k","a",["k"]]]]"#,
            r#"[["S","A",["k","a",["fromPeer","from_peer"]]]]"#,
            r#"[["S","A",["type",{},[]]]]"#,
            r#"[["S","A",["type",{"atom":""},[]]]]"#,
            r#"[["S","A",["type",{"atom":"a!"},[]]]]"#,
            r#"[["S","A",["type",{"atom":"A","other":"B"},[]]]]"#,
            r#"[["S","A",["type",{"atom":"A"},[]]],["S","B",["type",{"atom":"A"},[]]]]"#,
            "[] []",
        ] {
            assert!(parse(invalid).is_err(), "{invalid}");
        }
        let v = parse(r#"[["S","A",null],["R","A",["type","a!",["fromPeer"]]]]"#).unwrap();
        assert_eq!(v["S"]["A"], None);
        assert_eq!(v["R"]["A"].as_ref().unwrap().1.value(), CanonicalValue::String("a!".into()));
        let v = parse(r#"[["R","A",["type",{"atom":"Read"},["fromPeer"]]]]"#).unwrap();
        assert_eq!(v["R"]["A"].as_ref().unwrap().1.value(), CanonicalValue::Atom("Read".into()));
        assert!(values::metadata("  - variant labels: []\n  - variant labels: []").is_err());
    }

    #[test]
    fn paired_response_tags_require_distinct_confirmed_payloads() {
        let valid = r#"[["Msg","ReplyWithSize",["mtype",{"atom":"Reply"},["ok","size"]]],["Msg","ReplyWithIndex",["mtype",{"atom":"Reply"},["ok","index"]]]]"#;
        let check = |value: &str| {
            let (_, _, variants) = values::metadata(&format!("  - variant labels: {value}"))?;
            values::validate_tags(&variants, || Ok("CONSTANTS Reply = Reply".into()))
        };
        check(valid).unwrap();
        for bad in [
            valid.replace("mtype", "type"),
            valid.replace("ReplyWithSize", "Reply"),
            valid.replace("ReplyWithIndex", "ReplyWithOther"),
            valid.replace("\"index\"", "\"size\""),
            valid.replace(",\"size\"", ""),
            valid.replace("ReplyWithIndex", "ReplyWithSize"),
        ] {
            assert!(check(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn atom_discriminants_round_trip_without_string_coercion() {
        let source = r#"---- MODULE Tags ----
EXTENDS Sequences
CONSTANTS Read, Write, Batch
VARIABLE log
Entry == LET Flat == [type : {Read}] \cup [type : {Write}, flag : BOOLEAN]
         IN Flat \cup [type : {Batch}, entries : Seq(Flat)]
State == [logs : Seq(Entry)]
Init == log = [logs |-> <<[type |-> Batch, entries |-> <<[type |-> Write, flag |-> TRUE]>>]>>]
Next == UNCHANGED log
TypeInvariant == log \in State
===="#;
        let cfg = "CONSTANTS Read = Read Write = Write Batch = Batch\nINIT Init\nNEXT Next\nINVARIANT TypeInvariant";
        let m = spock_migrate::migrate_str(source, Some(cfg), &Default::default()).unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        let p = spock_types::load("tags.spock", &m.code, None).unwrap();
        let g = explore_graph(&p, &GraphOptions::default()).unwrap();
        assert_eq!(g.states.len(), 1);
        let log = m.optimizations_applied.iter().map(|s| format!("  - {s}\n")).collect::<String>();
        let (strings, sentinel, variants) = values::metadata(&log).unwrap();
        values::validate_tags(&variants, || Ok(cfg.into())).unwrap();
        for bad in [
            cfg.replace("Read = Read", ""),
            cfg.replace("Write = Write", "Write = Read"),
            cfg.replace("Batch = Batch", "Batch = Batch Batch = Batch"),
        ] {
            assert!(values::validate_tags(&variants, || Ok(bad)).is_err());
        }
        let decode = |labels: &values::Variants| {
            let mut names = values::SourceNames::default();
            values::translated(&p, &g.states[0][0], &strings, sentinel, labels, &mut names)
        };
        let expected = r#"/\ log = [logs |-> <<[type |-> Batch, entries |-> <<[type |-> Write, flag |-> TRUE]>>]>>]"#;
        let shape = |s: &str| values::state(s, &["log"]).unwrap().remove(0);
        assert_eq!(decode(&variants).unwrap(), shape(expected));
        assert_ne!(decode(&variants).unwrap(), shape(&expected.replace("Batch", "\"Batch\"")));
        let mut missing = variants;
        for (_, _, fields) in missing.values_mut().flat_map(|ctors| ctors.values_mut()).flatten() {
            fields.clear();
        }
        assert!(decode(&missing).is_err());
    }

    #[test]
    fn metadata_requires_unambiguous_headers() {
        let log = "  - string-set labels: {}\n  - sentinel name: Nil\n";
        assert_eq!(values::metadata(log).unwrap().1, Some("Nil"));
        for extra in
            ["  - string-set labels: {}", "  - sentinel name: Nil", "  - sentinel name: Other"]
        {
            assert!(values::metadata(&format!("{log}{extra}")).is_err());
        }
        assert!(
            values::metadata("  - string-atom labels: {}\n  - string-atom labels: {}").is_err()
        );
        assert!(
            values::metadata(
                "  - string-set labels: {\"T\":[]}\n  - string-atom labels: {\"T\":[]}"
            )
            .is_err()
        );
        assert!(values::metadata("  - sentinel name: ").is_err());
        assert!(values::metadata("").unwrap().0.is_empty());
    }

    #[test]
    fn invert_only_unambiguous_record_fields_across_the_entire_graph() {
        let mut names = values::SourceNames::default();
        let record = |s| values::state(s, &["x"]).unwrap().pop().unwrap();
        names.observe(&record("x = {[onCall |-> 1, type |-> 2]}"));
        assert_eq!(names.resolve("on_call").unwrap(), "onCall");
        assert_eq!(names.resolve("kind").unwrap(), "type");
        assert!(names.resolve("unknown").is_err());
        assert_ne!(record("x = [onCall |-> 1]"), record("x = [onCall |-> 1, type |-> 2]"));
        names.observe(&record("x = [on_call |-> 3, kind |-> 4]"));
        assert!(names.resolve("on_call").is_err());
        assert!(names.resolve("kind").is_err());
    }

    #[test]
    fn discarded_successors_do_not_change_retained_topology() {
        let text = graph(&[(1, 2)]);
        let (reference, _) = dot(text.as_bytes(), &["x"], 2).unwrap();
        let (mut spock, _) = dot(text.as_bytes(), &["x"], 2).unwrap();
        assert_eq!(reference.deadlocks, 1);
        spock.deadlocks = 0;
        spock.deadlock_states.clear();
        assert!(matches!(retained_topology(&mut spock, &reference), IsoResult::Isomorphic { .. }));
        let (mut with_loop, _) = dot(graph(&[(1, 2), (2, 2)]).as_bytes(), &["x"], 2).unwrap();
        assert!(matches!(retained_topology(&mut with_loop, &reference), IsoResult::NotIsomorphic));
    }

    #[test]
    fn full_state_labels_preserve_types_and_field_order() {
        let t = |s| values::state(s, &["x", "other_var"]);
        assert_eq!(
            t(r#"/\ otherVar = 1..2 /\ x = <<a, "b">>"#).unwrap(),
            t(r#"/\ x = (2 :> "b" @@ 1 :> a) /\ otherVar = {2,1}"#).unwrap()
        );
        assert_ne!(
            t(r#"/\ x = "a" /\ otherVar = 2"#).unwrap(),
            t(r"/\ x = a /\ otherVar = 2").unwrap()
        );
        for invalid in
            ["x = TRUE", r"/\ x = {} /\ x = TRUE", r"/\ x = TRUE /\ otherVar = [a |-> 1, a |-> 2]"]
        {
            assert!(t(invalid).is_err())
        }
    }
}
