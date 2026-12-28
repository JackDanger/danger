//! Execution graphs for exact straight-line MP, SB, LB (2-thread), WRC
//! (3-thread) and IRIW (4-thread) litmus tests, with optional `fence;`,
//! `swap`, `fetch`, and `cas` RMWs.
//! Do not turn a syntactic walk through loops, branches or indexed workers
//! into an execution, or guess values for arbitrary Rust.

use danger_rt::engines::weak_mem_dpor::{
    synthesize_weakest_orderings, verify_under_model, ExtendedMemoryModel,
};
use danger_rt::exec_graph::{
    Event as RtEvent, EventKind as RtKind, MemOrder, MemoryModel as RtModel,
};

use crate::ast::{FetchOp, Op, Ordering, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::{scalar, Finding, MemoryModel, OrderingSuggestion};

fn to_rt_model(m: MemoryModel) -> ExtendedMemoryModel {
    match m {
        MemoryModel::X86Tso => ExtendedMemoryModel::Base(RtModel::X86Tso),
        MemoryModel::Arm64 => ExtendedMemoryModel::Base(RtModel::Arm64),
        MemoryModel::Rc11 => ExtendedMemoryModel::Base(RtModel::Rc11),
    }
}

fn to_rt_order(o: Ordering) -> MemOrder {
    match o {
        Ordering::Relaxed => MemOrder::Relaxed,
        Ordering::Acquire => MemOrder::Acquire,
        Ordering::Release => MemOrder::Release,
        Ordering::AcqRel => MemOrder::AcqRel,
        Ordering::SeqCst => MemOrder::SeqCst,
    }
}

fn from_rt_order(o: MemOrder) -> &'static str {
    match o {
        MemOrder::Relaxed => "relaxed",
        MemOrder::Acquire => "acquire",
        MemOrder::Release => "release",
        MemOrder::AcqRel => "acqrel",
        MemOrder::SeqCst => "seqcst",
    }
}

fn operation(stmt: &Stmt) -> Option<&Op> {
    match &stmt.kind {
        StmtKind::Let {
            rhs: Rhs::Op(op), ..
        }
        | StmtKind::Assign { op, .. }
        | StmtKind::OpStmt(op) => Some(op),
        _ => None,
    }
}

pub(crate) fn collect_orders(stmts: &[Stmt], out: &mut std::collections::HashSet<Ordering>) {
    for stmt in stmts {
        if let Some(op) = operation(stmt) {
            out.extend(op.orderings());
        }
        for child in stmt.children() {
            collect_orders(child, out);
        }
    }
}

fn litmus(program: &Program) -> Option<(Vec<RtEvent>, Vec<u32>)> {
    if !matches!(program.procs.len(), 2..=4)
        || program.shared.len() != 2
        || !program.variants.is_empty()
        || !program.rust_items.is_empty()
        || program.models.iter().any(|m| !m.constraints.is_empty())
    {
        return None;
    }
    let mut events = Vec::new();
    let mut lines = Vec::new();
    for (loc, shared) in program.shared.iter().enumerate() {
        let SharedKind::Atomic { prim } = &shared.kind else {
            return None;
        };
        if shared.havoc {
            return None;
        }
        events.push(RtEvent {
            id: loc,
            thread: 0,
            loc,
            kind: RtKind::Init,
            order: MemOrder::Relaxed,
            val: scalar::literal(prim, &shared.init)?,
        });
        lines.push(0);
    }
    for (index, proc) in program.procs.iter().enumerate() {
        if proc.index.is_some() || proc.dormant || proc.only.is_some() {
            return None;
        }
        let mut mem_ops = 0usize;
        for stmt in &proc.body {
            let op = operation(stmt)?;
            if matches!(op, Op::Fence) {
                events.push(RtEvent {
                    id: events.len(),
                    thread: index + 1,
                    loc: usize::MAX,
                    kind: RtKind::Fence,
                    order: MemOrder::SeqCst,
                    val: 0,
                });
                lines.push(stmt.line);
                continue;
            }
            let place = op.place()?;
            if place.index.is_some() {
                return None;
            }
            let loc = program.shared.iter().position(|s| s.name == place.name)?;
            let SharedKind::Atomic { prim } = &program.shared[loc].kind else {
                return None;
            };
            let (kind, order, val) = match op {
                Op::Store { order, value, .. } => {
                    let val = scalar::literal(prim, value)?;
                    // A read of the same value cannot distinguish the initializer from publication.
                    if val == events[loc].val {
                        return None;
                    }
                    (RtKind::Store, *order, val)
                }
                Op::Swap { order, value, .. } => {
                    let val = scalar::literal(prim, value)?;
                    if val == events[loc].val {
                        return None;
                    }
                    (RtKind::Rmw, *order, val)
                }
                Op::Fetch {
                    order, kind, value, ..
                } => {
                    let rhs = scalar::literal(prim, value)?;
                    let init = events[loc].val;
                    let val = match kind {
                        FetchOp::Add => init.wrapping_add(rhs),
                        FetchOp::Sub => init.wrapping_sub(rhs),
                        FetchOp::And => init & rhs,
                        FetchOp::Or => init | rhs,
                        FetchOp::Xor => init ^ rhs,
                    };
                    if val == init {
                        return None;
                    }
                    (RtKind::Rmw, *order, val)
                }
                Op::Cas {
                    success, old, new, ..
                } => {
                    let expected = scalar::literal(prim, old)?;
                    let desired = scalar::literal(prim, new)?;
                    if expected != events[loc].val || desired == events[loc].val {
                        return None;
                    }
                    (RtKind::Rmw, *success, desired)
                }
                Op::Load {
                    order, until: None, ..
                } => (RtKind::Load, *order, 0),
                _ => return None,
            };
            mem_ops += 1;
            events.push(RtEvent {
                id: events.len(),
                thread: index + 1,
                loc,
                kind,
                order: to_rt_order(order),
                val,
            });
            lines.push(stmt.line);
        }
        if program.procs.len() == 2 && mem_ops != 2 {
            return None;
        }
        if matches!(program.procs.len(), 3 | 4) && !(1..=2).contains(&mem_ops) {
            return None;
        }
    }
    Some((events, lines))
}

pub fn analyze(
    module: &str,
    program: &Program,
    model: MemoryModel,
    synthesize: bool,
) -> (Vec<Finding>, Vec<OrderingSuggestion>) {
    if program.shared.is_empty() || program.procs.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let unsupported = || {
        (vec![Finding::info(module, "weak-mem", None,
        "no execution-graph verdict: expected straight-line MP, SB, LB (2 procs), WRC (3 procs) or IRIW (4 procs) with optional fences/RMWs on two literal-initialized scalar atomics")], Vec::new())
    };
    let Some((events, lines)) = litmus(program) else {
        return unsupported();
    };
    let mem_events: Vec<&RtEvent> = events
        .iter()
        .filter(|e| matches!(e.kind, RtKind::Load | RtKind::Store | RtKind::Rmw))
        .collect();
    use RtKind::{Load, Rmw, Store};
    let (name, tag, reads, forbidden): (&str, &str, Vec<usize>, Vec<u64>) =
        match mem_events.as_slice() {
            [a, b, c, d] if program.procs.len() == 2 => {
                if a.loc == b.loc || a.loc != d.loc || b.loc != c.loc {
                    return unsupported();
                }
                match (a.kind, b.kind, c.kind, d.kind) {
                    (Store | Rmw, Store | Rmw, Load, Load) => (
                        "MP publication",
                        "MP",
                        vec![c.id, d.id],
                        vec![b.val, events[d.loc].val],
                    ),
                    (Load, Load, Store | Rmw, Store | Rmw) => (
                        "MP publication",
                        "MP",
                        vec![a.id, b.id],
                        vec![d.val, events[b.loc].val],
                    ),
                    (Store | Rmw, Load, Store | Rmw, Load) => (
                        "SB exclusion",
                        "SB",
                        vec![b.id, d.id],
                        vec![events[b.loc].val, events[d.loc].val],
                    ),
                    (Load, Store | Rmw, Load, Store | Rmw) => {
                        ("LB exclusion", "LB", vec![a.id, c.id], vec![d.val, b.val])
                    }
                    _ => return unsupported(),
                }
            }
            [w1, r1, w2, r2, r3] if program.procs.len() == 3 => {
                // WRC: W(x) || R(x),W(y) || R(y),R(x)
                if !matches!(w1.kind, Store | Rmw)
                    || r1.kind != Load
                    || !matches!(w2.kind, Store | Rmw)
                    || r2.kind != Load
                    || r3.kind != Load
                    || w1.loc == w2.loc
                    || r1.loc != w1.loc
                    || r2.loc != w2.loc
                    || r3.loc != w1.loc
                {
                    return unsupported();
                }
                (
                    "WRC causality",
                    "WRC",
                    vec![r1.id, r2.id, r3.id],
                    vec![w1.val, w2.val, events[w1.loc].val],
                )
            }
            [w1, w2, r1, r2, r3, r4] if program.procs.len() == 4 => {
                // IRIW: W(x) || W(y) || R(x),R(y) || R(y),R(x)
                if !matches!(w1.kind, Store | Rmw)
                    || !matches!(w2.kind, Store | Rmw)
                    || r1.kind != Load
                    || r2.kind != Load
                    || r3.kind != Load
                    || r4.kind != Load
                    || w1.loc == w2.loc
                    || r1.loc != w1.loc
                    || r2.loc != w2.loc
                    || r3.loc != w2.loc
                    || r4.loc != w1.loc
                {
                    return unsupported();
                }
                (
                    "IRIW multi-copy atomicity",
                    "IRIW",
                    vec![r1.id, r2.id, r3.id, r4.id],
                    vec![w1.val, events[w2.loc].val, w2.val, events[w1.loc].val],
                )
            }
            _ => return unsupported(),
        };
    let predicate = |g: &danger_rt::exec_graph::ExecutionGraph| {
        reads
            .iter()
            .map(|&id| g.read_val(id))
            .ne(forbidden.iter().copied().map(Some))
    };
    let rt_model = to_rt_model(model);
    let mut suggestions = Vec::new();
    let finding = match verify_under_model(&events, rt_model, predicate) {
        Ok(0) => Finding::warn(
            module,
            "weak-mem",
            None,
            "no consistent execution graph; no weak-memory verdict",
        ),
        Ok(count) => {
            if synthesize {
                if let Ok(orders) = synthesize_weakest_orderings(&events, rt_model, predicate) {
                    for (id, order) in orders {
                        let ev = &events[id];
                        let proc = &program.procs[ev.thread - 1];
                        let op = match ev.kind {
                            Store => "store",
                            Rmw => "swap",
                            _ => "load",
                        };
                        suggestions.push(OrderingSuggestion {
                            proc: proc.name.clone(),
                            var: program.shared[ev.loc].name.clone(),
                            op,
                            line: lines[ev.id],
                            current: from_rt_order(ev.order),
                            weakest_sound: from_rt_order(order),
                            reason: format!("preserves {name} in the {} graph model", model.name()),
                        });
                    }
                }
            }
            Finding::pass(module, "weak-mem", None, format!(
                "exec-graph proved {name} across {count} consistent graph(s) under {} (excluded reads {forbidden:?})", model.name()))
        }
        Err(graph) => Finding::error(
            module,
            "weak-mem",
            None,
            format!(
                "exec-graph {tag} violation under {}: {name} fails with reads {:?}",
                model.name(),
                reads
                    .iter()
                    .map(|&id| graph.read_val(id))
                    .collect::<Vec<_>>()
            ),
        ),
    };
    (vec![finding], suggestions)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{lexer, parser};

    #[test]
    fn verifies_a_sleep_wake_fence_pair() {
        let with_fence = r#"
shared job: u8 = 0;
shared sleepers: u8 = 0;

proc injector {
    store @relaxed job = 1;
    fence;
    let s: u8 = load @relaxed sleepers;
}

proc sleeper {
    store @relaxed sleepers = 1;
    fence;
    let j: u8 = load @relaxed job;
}
"#;
        let prog = parser::parse(lexer::lex(with_fence).unwrap()).unwrap();
        for model in [MemoryModel::Rc11, MemoryModel::X86Tso, MemoryModel::Arm64] {
            let (findings, _) = analyze("sleep_sb", &prog, model, false);
            assert_eq!(findings.len(), 1);
            assert_eq!(
                findings[0].severity,
                crate::formal::Severity::Pass,
                "{model:?}: {findings:?}"
            );
        }

        let without_fence = with_fence.replace("fence;\n", "");
        let prog_bad = parser::parse(lexer::lex(&without_fence).unwrap()).unwrap();
        for model in [MemoryModel::Rc11, MemoryModel::X86Tso, MemoryModel::Arm64] {
            let (findings, _) = analyze("sleep_sb_bad", &prog_bad, model, false);
            assert_eq!(findings.len(), 1);
            assert_eq!(
                findings[0].severity,
                crate::formal::Severity::Error,
                "{model:?}: {findings:?}"
            );
        }
    }

    #[test]
    fn verifies_lb_and_swap_rmw_sb() {
        let lb_strong = r#"
shared x: u8 = 0;
shared y: u8 = 0;
proc p1 {
    let a: u8 = load @acquire x;
    store @release y = 1;
}
proc p2 {
    let b: u8 = load @acquire y;
    store @release x = 1;
}
"#;
        let prog_lb = parser::parse(lexer::lex(lb_strong).unwrap()).unwrap();
        let (findings, _) = analyze("lb_strong", &prog_lb, MemoryModel::Arm64, false);
        assert_eq!(
            findings[0].severity,
            crate::formal::Severity::Pass,
            "{findings:?}"
        );

        let rmw_sb = r#"
shared latch: u8 = 0;
shared flag: u8 = 0;
proc worker {
    let prev: u8 = swap @seqcst latch = 3;
    let f: u8 = load @seqcst flag;
}
proc owner {
    store @seqcst flag = 1;
    let l: u8 = load @seqcst latch;
}
"#;
        let prog_rmw = parser::parse(lexer::lex(rmw_sb).unwrap()).unwrap();
        let (findings, _) = analyze("rmw_sb", &prog_rmw, MemoryModel::Rc11, false);
        assert_eq!(
            findings[0].severity,
            crate::formal::Severity::Pass,
            "{findings:?}"
        );
        assert!(findings[0].message.contains("SB exclusion"), "{findings:?}");
    }

    #[test]
    fn verifies_iriw_multi_copy_atomicity() {
        let iriw = r#"
shared x: u8 = 0;
shared y: u8 = 0;
proc w1 { store @seqcst x = 1; }
proc w2 { store @seqcst y = 1; }
proc r1 {
    let a: u8 = load @seqcst x;
    let b: u8 = load @seqcst y;
}
proc r2 {
    let c: u8 = load @seqcst y;
    let d: u8 = load @seqcst x;
}
"#;
        let prog = parser::parse(lexer::lex(iriw).unwrap()).unwrap();
        for model in [MemoryModel::Rc11, MemoryModel::X86Tso, MemoryModel::Arm64] {
            let (findings, _) = analyze("iriw", &prog, model, false);
            assert_eq!(
                findings[0].severity,
                crate::formal::Severity::Pass,
                "{model:?}: {findings:?}"
            );
            assert!(
                findings[0].message.contains("IRIW multi-copy atomicity"),
                "{findings:?}"
            );
        }
    }

    #[test]
    fn verifies_wrc_causality_and_cas_fetch_rmw() {
        let wrc = r#"
shared x: u8 = 0;
shared y: u8 = 0;
proc p1 { store @release x = 1; }
proc p2 {
    let a: u8 = load @acquire x;
    store @release y = 1;
}
proc p3 {
    let b: u8 = load @acquire y;
    let c: u8 = load @relaxed x;
}
"#;
        let prog_wrc = parser::parse(lexer::lex(wrc).unwrap()).unwrap();
        let (findings, _) = analyze("wrc", &prog_wrc, MemoryModel::Arm64, false);
        assert_eq!(
            findings[0].severity,
            crate::formal::Severity::Pass,
            "{findings:?}"
        );
        assert!(
            findings[0].message.contains("WRC causality"),
            "{findings:?}"
        );

        let rmw_mp = r#"
shared data: u8 = 0;
shared ready: u8 = 0;
proc producer {
    let _f: u8 = fetch @relaxed data += 1;
    let _c = cas @release ready: 0 => 1;
}
proc consumer {
    let r: u8 = load @acquire ready;
    let d: u8 = load @relaxed data;
}
"#;
        let prog_mp = parser::parse(lexer::lex(rmw_mp).unwrap()).unwrap();
        let (findings, _) = analyze("rmw_mp", &prog_mp, MemoryModel::Rc11, false);
        assert_eq!(
            findings[0].severity,
            crate::formal::Severity::Pass,
            "{findings:?}"
        );
        assert!(
            findings[0].message.contains("MP publication"),
            "{findings:?}"
        );
    }
}
