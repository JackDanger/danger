//! Execution graphs for exact two-thread message-passing (MP) and store-buffering
//! (SB) litmus tests. Do not turn a syntactic walk through loops, branches or
//! indexed workers into an execution, or guess values for arbitrary Rust.

use danger_rt::engines::weak_mem_dpor::{
    synthesize_weakest_orderings, verify_under_model, ExtendedMemoryModel,
};
use danger_rt::exec_graph::{
    Event as RtEvent, EventKind as RtKind, MemOrder, MemoryModel as RtModel,
};

use crate::ast::{Op, Ordering, Program, Rhs, SharedKind, Stmt, StmtKind};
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

fn litmus(program: &Program) -> Option<Vec<RtEvent>> {
    if program.procs.len() != 2
        || program.shared.len() != 2
        || !program.variants.is_empty()
        || !program.rust_items.is_empty()
        || program.models.iter().any(|m| !m.constraints.is_empty())
    {
        return None;
    }
    let mut events = Vec::new();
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
    }
    for (index, proc) in program.procs.iter().enumerate() {
        if proc.index.is_some() || proc.dormant || proc.only.is_some() || proc.body.len() != 2 {
            return None;
        }
        for stmt in &proc.body {
            let op = operation(stmt)?;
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
                Op::Load {
                    order, until: None, ..
                } => (RtKind::Load, *order, 0),
                _ => return None,
            };
            events.push(RtEvent {
                id: events.len(),
                thread: index + 1,
                loc,
                kind,
                order: to_rt_order(order),
                val,
            });
        }
    }
    Some(events)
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
        "no execution-graph verdict: expected two straight-line MP or SB processes on two literal-initialized scalar atomics")], Vec::new())
    };
    let Some(events) = litmus(program) else {
        return unsupported();
    };
    let [_, _, a, b, c, d] = events.as_slice() else {
        return unsupported();
    };
    // MP: W(x),W(y) || R(y),R(x). SB: W(x),R(y) || W(y),R(x).
    if a.loc == b.loc || a.loc != d.loc || b.loc != c.loc {
        return unsupported();
    }
    use RtKind::{Load, Store};
    let (name, reads, forbidden) = match (a.kind, b.kind, c.kind, d.kind) {
        (Store, Store, Load, Load) => ("MP publication", [c, d], [b.val, events[d.loc].val]),
        (Load, Load, Store, Store) => ("MP publication", [a, b], [d.val, events[b.loc].val]),
        (Store, Load, Store, Load) => (
            "SB exclusion",
            [b, d],
            [events[b.loc].val, events[d.loc].val],
        ),
        _ => return unsupported(),
    };
    let predicate = |g: &danger_rt::exec_graph::ExecutionGraph| {
        reads
            .iter()
            .map(|ev| g.read_val(ev.id))
            .ne(forbidden.map(Some))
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
                        suggestions.push(OrderingSuggestion {
                            proc: proc.name.clone(),
                            var: program.shared[ev.loc].name.clone(),
                            op: if ev.kind == Store { "store" } else { "load" },
                            line: proc.body[(ev.id - 2) % 2].line,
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
                "exec-graph {} violation under {}: {name} fails with reads {:?}",
                if name == "MP publication" { "MP" } else { "SB" },
                model.name(),
                reads.map(|ev| graph.read_val(ev.id))
            ),
        ),
    };
    (vec![finding], suggestions)
}
