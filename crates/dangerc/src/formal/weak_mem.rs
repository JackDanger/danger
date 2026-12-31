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

use crate::ast::{FetchOp, GpuDomain, MemScope, Op, Ordering, Program, Rhs, SharedKind, Stmt, StmtKind};
use crate::formal::{scalar, Finding, MemoryModel, OrderingSuggestion};

fn to_rt_model(m: MemoryModel) -> ExtendedMemoryModel {
    match m {
        MemoryModel::X86Tso => ExtendedMemoryModel::Base(RtModel::X86Tso),
        MemoryModel::Arm64 => ExtendedMemoryModel::Base(RtModel::Arm64),
        MemoryModel::Rc11 | MemoryModel::Ptx | MemoryModel::Spirv => {
            ExtendedMemoryModel::Base(RtModel::Rc11)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ResolvedDomain {
    cta_or_wg: u32,
    queue_family: u32,
    gpu_or_device: u32,
}

fn resolve_domain(proc_idx: usize, dom: Option<GpuDomain>) -> ResolvedDomain {
    let d = dom.unwrap_or_default();
    ResolvedDomain {
        // Without an explicit `#[cta(N)]` / `#[workgroup(N)]`, distinct procs are
        // conservatively assumed to execute in distinct CTAs/workgroups.
        cta_or_wg: d.cta_or_wg.unwrap_or(proc_idx as u32),
        queue_family: d.queue_family.unwrap_or(0),
        gpu_or_device: d.gpu_or_device.unwrap_or(0),
    }
}

fn in_gpu_scope(scope: MemScope, a: ResolvedDomain, b: ResolvedDomain) -> bool {
    match scope {
        MemScope::Cta | MemScope::Workgroup => {
            a.cta_or_wg == b.cta_or_wg
                && a.queue_family == b.queue_family
                && a.gpu_or_device == b.gpu_or_device
        }
        MemScope::QueueFamily => {
            a.queue_family == b.queue_family && a.gpu_or_device == b.gpu_or_device
        }
        MemScope::Gpu | MemScope::Device => a.gpu_or_device == b.gpu_or_device,
        MemScope::Sys => true,
    }
}

fn required_scope_label(model: MemoryModel, a: ResolvedDomain, b: ResolvedDomain) -> &'static str {
    match model {
        MemoryModel::Ptx => {
            if a.gpu_or_device != b.gpu_or_device {
                "@sys"
            } else if a.cta_or_wg != b.cta_or_wg {
                "@gpu"
            } else {
                "@cta"
            }
        }
        MemoryModel::Spirv => {
            if a.gpu_or_device != b.gpu_or_device || a.queue_family != b.queue_family {
                "@device"
            } else if a.cta_or_wg != b.cta_or_wg {
                "@queue_family or @device"
            } else {
                "@workgroup"
            }
        }
        _ => "@sys",
    }
}

fn proof_ref(model: MemoryModel) -> &'static str {
    match model {
        MemoryModel::Ptx => "proofs/src/PtxScopes.antt",
        MemoryModel::Spirv => "proofs/src/SpirvMemory.antt",
        _ => "proofs/src/PtxScopes.antt",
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

type LitmusEvents = (Vec<RtEvent>, Vec<u32>, Vec<Option<MemScope>>);

struct ScopedOpRecord {
    line: u32,
    var: Option<String>,
    scope: Option<MemScope>,
    is_sync: bool,
}

fn litmus(program: &Program) -> Option<LitmusEvents> {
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
    let mut scopes = Vec::new();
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
        scopes.push(None);
    }
    for (index, proc) in program.procs.iter().enumerate() {
        if proc.index.is_some() || proc.dormant || proc.only.is_some() {
            return None;
        }
        let mut mem_ops = 0usize;
        for stmt in &proc.body {
            let op = operation(stmt)?;
            if let Op::Fence { order, scope } = op {
                events.push(RtEvent {
                    id: events.len(),
                    thread: index + 1,
                    loc: usize::MAX,
                    kind: RtKind::Fence,
                    order: to_rt_order(*order),
                    val: 0,
                });
                lines.push(stmt.line);
                scopes.push(*scope);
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
            scopes.push(op.scope());
        }
        if program.procs.len() == 2 && mem_ops != 2 {
            return None;
        }
        if matches!(program.procs.len(), 3 | 4) && !(1..=2).contains(&mem_ops) {
            return None;
        }
    }
    Some((events, lines, scopes))
}

fn collect_scoped_ops(stmts: &[Stmt], out: &mut Vec<ScopedOpRecord>) {
    for stmt in stmts {
        if let Some(op) = operation(stmt) {
            match op {
                Op::Fence { order, scope } => out.push(ScopedOpRecord {
                    line: stmt.line,
                    var: None,
                    scope: *scope,
                    is_sync: *order != Ordering::Relaxed,
                }),
                _ => {
                    let is_sync = op.orderings().iter().any(|o| *o != Ordering::Relaxed);
                    let var = op.place().map(|p| p.name.clone());
                    out.push(ScopedOpRecord {
                        line: stmt.line,
                        var,
                        scope: op.scope(),
                        is_sync,
                    });
                }
            }
        }
        for child in stmt.children() {
            collect_scoped_ops(child, out);
        }
    }
}

/// Checks cross-scope visibility for general (non-litmus) programs under PTX/SPIR-V.
fn audit_general_gpu_scopes(module: &str, program: &Program, model: MemoryModel) -> Vec<Finding> {
    let domains: Vec<ResolvedDomain> = program
        .procs
        .iter()
        .enumerate()
        .map(|(i, p)| resolve_domain(i, p.gpu_domain))
        .collect();
    let per_proc: Vec<Vec<ScopedOpRecord>> = program
        .procs
        .iter()
        .map(|p| {
            let mut ops = Vec::new();
            collect_scoped_ops(&p.body, &mut ops);
            ops
        })
        .collect();

    let mut findings = Vec::new();
    for i in 0..program.procs.len() {
        for j in (i + 1)..program.procs.len() {
            let d1 = domains[i];
            let d2 = domains[j];
            for rec in &per_proc[i] {
                let Some(sc) = rec.scope else { continue };
                if !rec.is_sync {
                    continue;
                }
                let shares_peer = match &rec.var {
                    Some(v) => per_proc[j]
                        .iter()
                        .any(|r2| r2.var.as_deref() == Some(v.as_str())),
                    None => !per_proc[j].is_empty(),
                };
                if shares_peer && !in_gpu_scope(sc, d1, d2) {
                    let needed = required_scope_label(model, d1, d2);
                    findings.push(Finding::error(
                        module,
                        "weak-mem",
                        Some(rec.line),
                        format!(
                            "under-scoped `{}` sync in `{}` does not cover peer `{}` under {} (need {needed}; see {})",
                            sc.word(),
                            program.procs[i].name,
                            program.procs[j].name,
                            model.name(),
                            proof_ref(model),
                        ),
                    ));
                }
            }
            for rec in &per_proc[j] {
                let Some(sc) = rec.scope else { continue };
                if !rec.is_sync {
                    continue;
                }
                let shares_peer = match &rec.var {
                    Some(v) => per_proc[i]
                        .iter()
                        .any(|r1| r1.var.as_deref() == Some(v.as_str())),
                    None => !per_proc[i].is_empty(),
                };
                if shares_peer && !in_gpu_scope(sc, d2, d1) {
                    let needed = required_scope_label(model, d2, d1);
                    findings.push(Finding::error(
                        module,
                        "weak-mem",
                        Some(rec.line),
                        format!(
                            "under-scoped `{}` sync in `{}` does not cover peer `{}` under {} (need {needed}; see {})",
                            sc.word(),
                            program.procs[j].name,
                            program.procs[i].name,
                            model.name(),
                            proof_ref(model),
                        ),
                    ));
                }
            }
        }
    }
    if findings.is_empty() {
        findings.push(Finding::pass(
            module,
            "weak-mem",
            None,
            format!(
                "all GPU synchronization scopes include their communicating peer processes under {} ({})",
                model.name(),
                proof_ref(model),
            ),
        ));
    }
    findings
}

/// Applies PTX/SPIR-V mutual scope-inclusion rules (`PtxScopes.antt::scoped_rf_is_observed`,
/// `membar_rf_is_observed`; `SpirvMemory.antt::scoped_barrier_sync`) to a litmus event list:
/// any fence or release/acquire whose scope fails to include a communicating peer thread
/// cannot synchronize across that boundary and is lowered accordingly.
fn apply_gpu_scopes(
    program: &Program,
    model: MemoryModel,
    events: &[RtEvent],
    lines: &[u32],
    scopes: &[Option<MemScope>],
) -> (Vec<RtEvent>, Vec<u32>, Vec<String>) {
    let domains: Vec<ResolvedDomain> = program
        .procs
        .iter()
        .enumerate()
        .map(|(i, p)| resolve_domain(i, p.gpu_domain))
        .collect();
    let default_scope = match model {
        MemoryModel::Ptx => MemScope::Sys,
        MemoryModel::Spirv => MemScope::Device,
        _ => MemScope::Sys,
    };

    let mut under_scoped_notes = Vec::new();
    let mut effective = Vec::with_capacity(events.len());
    let mut effective_lines = Vec::with_capacity(lines.len());
    for (idx, ev) in events.iter().enumerate() {
        if ev.thread == 0 {
            effective.push(ev.clone());
            effective_lines.push(lines[idx]);
            continue;
        }
        let my_proc = ev.thread - 1;
        let my_dom = domains[my_proc];
        let scope = scopes[idx].unwrap_or(default_scope);

        // Determine peer threads that communicate with this event.
        let mut covers_all_peers = true;
        for (peer_idx, peer_dom) in domains.iter().enumerate() {
            if peer_idx == my_proc {
                continue;
            }
            let communicates = match ev.kind {
                RtKind::Fence => true,
                RtKind::Load | RtKind::Store | RtKind::Rmw => events.iter().any(|other| {
                    other.thread == peer_idx + 1
                        && other.loc == ev.loc
                        && matches!(other.kind, RtKind::Load | RtKind::Store | RtKind::Rmw)
                }),
                RtKind::Init => false,
            };
            if communicates && !in_gpu_scope(scope, my_dom, *peer_dom) {
                covers_all_peers = false;
                let needed = required_scope_label(model, my_dom, *peer_dom);
                under_scoped_notes.push(format!(
                    "`{}` uses scope `@{}` which does not include `{}` (need {needed}; {})",
                    program.procs[my_proc].name,
                    scope.word(),
                    program.procs[peer_idx].name,
                    proof_ref(model),
                ));
            }
        }

        match ev.kind {
            RtKind::Fence => {
                if covers_all_peers {
                    effective.push(ev.clone());
                    effective_lines.push(lines[idx]);
                }
            }
            RtKind::Load | RtKind::Store | RtKind::Rmw => {
                let mut ev2 = ev.clone();
                if !covers_all_peers && ev2.order != MemOrder::Relaxed {
                    ev2.order = MemOrder::Relaxed;
                }
                effective.push(ev2);
                effective_lines.push(lines[idx]);
            }
            RtKind::Init => {
                effective.push(ev.clone());
                effective_lines.push(lines[idx]);
            }
        }
    }
    // Re-index event IDs densely if any under-scoped fences were dropped.
    for (new_id, ev) in effective.iter_mut().enumerate() {
        ev.id = new_id;
    }
    (effective, effective_lines, under_scoped_notes)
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
    let is_gpu = matches!(model, MemoryModel::Ptx | MemoryModel::Spirv);
    let unsupported = || {
        if is_gpu {
            return (audit_general_gpu_scopes(module, program, model), Vec::new());
        }
        (vec![Finding::info(module, "weak-mem", None,
        "no execution-graph verdict: expected straight-line MP, SB, LB (2 procs), WRC (3 procs) or IRIW (4 procs) with optional fences/RMWs on two literal-initialized scalar atomics")], Vec::new())
    };
    let Some((raw_events, raw_lines, scopes)) = litmus(program) else {
        return unsupported();
    };
    let (events, lines, under_scoped_notes) = if is_gpu {
        apply_gpu_scopes(program, model, &raw_events, &raw_lines, &scopes)
    } else {
        (raw_events, raw_lines, Vec::new())
    };
    let mem_events: Vec<&RtEvent> = events
        .iter()
        .filter(|e| matches!(e.kind, RtKind::Load | RtKind::Store | RtKind::Rmw))
        .collect();
    use RtKind::{Load, Rmw, Store};
    let (name, tag, reads, forbidden): (&str, &str, Vec<usize>, Vec<u64>) = match mem_events.as_slice() {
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
                (Load, Store | Rmw, Load, Store | Rmw) => (
                    "LB exclusion",
                    "LB",
                    vec![a.id, c.id],
                    vec![d.val, b.val],
                ),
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
        Err(graph) => {
            let scope_detail = if under_scoped_notes.is_empty() {
                String::new()
            } else {
                format!("; {}", under_scoped_notes.join("; "))
            };
            Finding::error(
                module,
                "weak-mem",
                None,
                format!(
                    "exec-graph {tag} violation under {}: {name} fails with reads {:?}{scope_detail}",
                    model.name(),
                    reads.iter().map(|&id| graph.read_val(id)).collect::<Vec<_>>()
                ),
            )
        }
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
            assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{model:?}: {findings:?}");
        }

        let without_fence = with_fence.replace("fence;\n", "");
        let prog_bad = parser::parse(lexer::lex(&without_fence).unwrap()).unwrap();
        for model in [MemoryModel::Rc11, MemoryModel::X86Tso, MemoryModel::Arm64] {
            let (findings, _) = analyze("sleep_sb_bad", &prog_bad, model, false);
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].severity, crate::formal::Severity::Error, "{model:?}: {findings:?}");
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
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");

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
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");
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
            assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{model:?}: {findings:?}");
            assert!(findings[0].message.contains("IRIW multi-copy atomicity"), "{findings:?}");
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
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");
        assert!(findings[0].message.contains("WRC causality"), "{findings:?}");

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
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");
        assert!(findings[0].message.contains("MP publication"), "{findings:?}");
    }

    #[test]
    fn ptx_same_cta_passes_and_cross_cta_under_scoped_is_flagged() {
        // Same CTA: `fence@seqcst.cta;` orders MP within CTA 0 (`PtxScopes.antt::cta_fence_orders_within_cta`).
        let same_cta_fence = r#"
shared data: u8 = 0;
shared flag: u8 = 0;
#[cta(0)]
proc producer {
    store @relaxed data = 1;
    fence@seqcst.cta;
    store @relaxed flag = 1;
}
#[cta(0)]
proc consumer {
    let f: u8 = load @relaxed flag;
    fence@seqcst.cta;
    let d: u8 = load @relaxed data;
}
"#;
        let prog = parser::parse(lexer::lex(same_cta_fence).unwrap()).unwrap();
        let (findings, _) = analyze("ptx_same_cta", &prog, MemoryModel::Ptx, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");

        let legacy_fence = same_cta_fence.replace("fence@seqcst.cta;", "fence @cta;");
        let prog_legacy = parser::parse(lexer::lex(&legacy_fence).unwrap()).unwrap();
        assert!(!prog_legacy.deprecations.is_empty(), "legacy fence @cta must record deprecation");
        let (findings_legacy, _) = analyze("ptx_same_cta_legacy", &prog_legacy, MemoryModel::Ptx, false);
        assert_eq!(findings_legacy[0].severity, crate::formal::Severity::Pass, "{findings_legacy:?}");

        // Cross CTA with `fence@seqcst.cta;` MUST fail (`PtxScopes.antt::cta_fence_does_not_order_across_ctas`).
        let cross_cta_fence_bad = same_cta_fence.replace("#[cta(0)]\nproc consumer", "#[cta(1)]\nproc consumer");
        let prog_bad = parser::parse(lexer::lex(&cross_cta_fence_bad).unwrap()).unwrap();
        let (findings, _) = analyze("ptx_cross_cta_bad", &prog_bad, MemoryModel::Ptx, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Error, "{findings:?}");
        assert!(findings[0].message.contains("@cta"), "{findings:?}");
        assert!(findings[0].message.contains("@gpu"), "{findings:?}");
        assert!(findings[0].message.contains("PtxScopes.antt"), "{findings:?}");

        // Upgrading to `fence@seqcst.gpu;` orders across CTAs (`PtxScopes.antt::gpu_fence_orders_across_ctas`).
        let cross_cta_fence_gpu = cross_cta_fence_bad.replace("fence@seqcst.cta;", "fence@seqcst.gpu;");
        let prog_gpu = parser::parse(lexer::lex(&cross_cta_fence_gpu).unwrap()).unwrap();
        let (findings, _) = analyze("ptx_cross_cta_gpu", &prog_gpu, MemoryModel::Ptx, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");

        // Cross-GPU with `@gpu` scope fails; upgrading to `@sys` passes.
        let cross_gpu_bad = r#"
shared data: u8 = 0;
shared flag: u8 = 0;
#[gpu(0)]
proc producer {
    store @relaxed data = 1;
    store @release.gpu flag = 1;
}
#[gpu(1)]
proc consumer {
    let f: u8 = load @acquire.gpu flag;
    let d: u8 = load @relaxed data;
}
"#;
        let prog_cross_gpu_bad = parser::parse(lexer::lex(cross_gpu_bad).unwrap()).unwrap();
        let (findings, _) = analyze("ptx_cross_gpu_bad", &prog_cross_gpu_bad, MemoryModel::Ptx, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Error, "{findings:?}");
        assert!(findings[0].message.contains("@sys"), "{findings:?}");

        let cross_gpu_sys = cross_gpu_bad.replace(".gpu", ".sys");
        let prog_cross_gpu_sys = parser::parse(lexer::lex(&cross_gpu_sys).unwrap()).unwrap();
        let (findings, _) = analyze("ptx_cross_gpu_sys", &prog_cross_gpu_sys, MemoryModel::Ptx, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");
    }

    #[test]
    fn spirv_workgroup_vs_device_scope_and_visibility() {
        // Same workgroup with release/acquire (available + visible) passes.
        let same_wg = r#"
shared data: u8 = 0;
shared flag: u8 = 0;
#[workgroup(0)]
proc producer {
    store @relaxed data = 1;
    store @release.workgroup flag = 1;
}
#[workgroup(0)]
proc consumer {
    let f: u8 = load @acquire.workgroup flag;
    let d: u8 = load @relaxed data;
}
"#;
        let prog = parser::parse(lexer::lex(same_wg).unwrap()).unwrap();
        let (findings, _) = analyze("spirv_same_wg", &prog, MemoryModel::Spirv, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");

        // Cross-workgroup with `@workgroup` scope is flagged.
        let cross_wg_bad = same_wg.replace("#[workgroup(0)]\nproc consumer", "#[workgroup(1)]\nproc consumer");
        let prog_bad = parser::parse(lexer::lex(&cross_wg_bad).unwrap()).unwrap();
        let (findings, _) = analyze("spirv_cross_wg_bad", &prog_bad, MemoryModel::Spirv, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Error, "{findings:?}");
        assert!(findings[0].message.contains("@workgroup"), "{findings:?}");
        assert!(findings[0].message.contains("SpirvMemory.antt"), "{findings:?}");

        // Upgrading to `@device` scope passes across workgroups.
        let cross_wg_dev = cross_wg_bad.replace(".workgroup", ".device");
        let prog_dev = parser::parse(lexer::lex(&cross_wg_dev).unwrap()).unwrap();
        let (findings, _) = analyze("spirv_cross_wg_dev", &prog_dev, MemoryModel::Spirv, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Pass, "{findings:?}");

        // Missing visibility (relaxed load on consumer) fails even within the same workgroup
        // (`SpirvMemory.antt::missing_visibility_allows_stale_read`).
        let missing_vis = same_wg.replace("@acquire.workgroup", "@relaxed.workgroup");
        let prog_missing_vis = parser::parse(lexer::lex(&missing_vis).unwrap()).unwrap();
        let (findings, _) = analyze("spirv_missing_vis", &prog_missing_vis, MemoryModel::Spirv, false);
        assert_eq!(findings[0].severity, crate::formal::Severity::Error, "{findings:?}");
    }
}
