//! Human-readable rendering of `DiffReport`s.

use std::fmt::Write as _;

use crate::diff::{DiffReport, PropertyStatus, Verdict, Witness};

/// Renders a concise, structured human-readable summary of a `DiffReport`.
pub fn format_human(report: &DiffReport) -> String {
    let mut out = String::new();
    let label_a = match &report.a.model {
        Some(m) => format!("{} ({m})", report.a.path),
        None => report.a.path.clone(),
    };
    let label_b = match &report.b.model {
        Some(m) => format!("{} ({m})", report.b.path),
        None => report.b.path.clone(),
    };
    let _ = writeln!(out, "{label_a}  <->  {label_b}");
    let _ = writeln!(out, "  verdict: {}", report.verdict.as_str());

    if let Some(beh) = &report.behaviour {
        let trunc_a = if beh.a.truncated { " [truncated]" } else { "" };
        let trunc_b = if beh.b.truncated { " [truncated]" } else { "" };
        let _ = writeln!(
            out,
            "  a: {} states, depth {}, {} deadlocks{trunc_a}",
            beh.a.states, beh.a.depth, beh.a.deadlocks
        );
        let _ = writeln!(
            out,
            "  b: {} states, depth {}, {} deadlocks{trunc_b}",
            beh.b.states, beh.b.depth, beh.b.deadlocks
        );
    }

    if !report.structural.is_empty() {
        let s = &report.structural;
        if !s.fields.added.is_empty()
            || !s.fields.removed.is_empty()
            || !s.fields.changed.is_empty()
        {
            let _ = writeln!(
                out,
                "  fields: +[{}] -[{}] ~[{}]",
                s.fields.added.join(", "),
                s.fields.removed.join(", "),
                s.fields.changed.join(", ")
            );
        }
        if !s.consts.added.is_empty()
            || !s.consts.removed.is_empty()
            || !s.consts.changed.is_empty()
        {
            let _ = writeln!(
                out,
                "  consts: +[{}] -[{}] ~[{}]",
                s.consts.added.join(", "),
                s.consts.removed.join(", "),
                s.consts.changed.join(", ")
            );
        }
        if !s.actions.added.is_empty()
            || !s.actions.removed.is_empty()
            || !s.actions.changed.is_empty()
        {
            let changed_names: Vec<&str> =
                s.actions.changed.iter().map(|c| c.name.as_str()).collect();
            let _ = writeln!(
                out,
                "  actions: +[{}] -[{}] ~[{}]",
                s.actions.added.join(", "),
                s.actions.removed.join(", "),
                changed_names.join(", ")
            );
            for ch in &s.actions.changed {
                if !ch.guard_changed.is_empty() {
                    let _ =
                        writeln!(out, "    {} guards: {}", ch.name, ch.guard_changed.join("; "));
                }
                if !ch.arms_added.is_empty() || !ch.arms_removed.is_empty() {
                    let _ = writeln!(
                        out,
                        "    {} arms: +[{}] -[{}]",
                        ch.name,
                        ch.arms_added.join(", "),
                        ch.arms_removed.join(", ")
                    );
                }
            }
        }
        if !s.properties.added.is_empty() || !s.properties.removed.is_empty() {
            let _ = writeln!(
                out,
                "  properties: +[{}] -[{}]",
                s.properties.added.join(", "),
                s.properties.removed.join(", ")
            );
        }
    }

    if !report.properties.is_empty() {
        let _ = writeln!(out, "  property verdicts:");
        for pv in &report.properties {
            let _ = writeln!(
                out,
                "    {} ({}): a={}, b={}",
                pv.name,
                pv.kind,
                fmt_prop_status(pv.a),
                fmt_prop_status(pv.b)
            );
        }
    }

    if let Some(witness) = &report.witness {
        match witness {
            Witness::Trace { side, trace } => {
                let _ = writeln!(out, "  witness (trace on side {side}, {} states):", trace.len());
                for (i, state) in trace.iter().enumerate() {
                    let _ = writeln!(out, "    {i}: {state}");
                }
            }
            Witness::Property { formula, side } => {
                let _ = writeln!(
                    out,
                    "  witness (property holds on side {side}, not on other): {formula}"
                );
            }
        }
    }

    for note in &report.notes {
        let _ = writeln!(out, "  note: {note}");
    }

    if report.verdict == Verdict::Error && report.notes.is_empty() {
        let _ = writeln!(out, "  error: diff failed");
    }

    out
}

fn fmt_prop_status(s: PropertyStatus) -> &'static str {
    match s {
        PropertyStatus::Pass => "pass",
        PropertyStatus::Fail => "fail",
        PropertyStatus::Unknown => "unknown",
        PropertyStatus::Absent => "absent",
    }
}
