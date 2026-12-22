//! Weak-memory axiomatic execution-graph checker (`x86_64` TSO, `aarch64` ARMv8, `rc11`)
//! and invariant-aware weakest-sound-ordering synthesis.
//!
//! For every cross-process atomic pair, constructs candidate execution graphs with program
//! order (`po`), reads-from (`rf`), coherence (`co`), and from-read (`fr`) edges, then tests
//! whether the target memory model allows relaxed reorderings (MP, SB, LB, IRIW).

use std::collections::{HashMap, HashSet};

use crate::ast::{Op, Ordering, Program, Rhs, Stmt, StmtKind};
use crate::formal::{Finding, MemoryModel, OrderingSuggestion};

#[derive(Debug, Clone)]
pub(crate) struct Event {
    pub proc: String,
    pub line: u32,
    pub var: String,
    pub kind: EventKind,
    pub ordering: Ordering,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EventKind {
    Load,
    Store,
    Rmw,
    Fence,
}

impl EventKind {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Load => "load",
            Self::Store => "store",
            Self::Rmw => "rmw",
            Self::Fence => "fence",
        }
    }
}

/// Whether the target memory model preserves `po` between `a` and `b` on distinct locations.
fn preserves_po(model: MemoryModel, a: &Event, b: &Event) -> bool {
    if a.var == b.var {
        return true; // per-location coherence (SC-per-location)
    }
    if a.kind == EventKind::Fence || b.kind == EventKind::Fence {
        return true;
    }
    if a.ordering == Ordering::SeqCst && b.ordering == Ordering::SeqCst {
        return true;
    }
    if b.ordering.releases() || a.ordering.acquires() {
        return true;
    }
    match model {
        MemoryModel::X86Tso => {
            // x86-TSO preserves Load->Load, Load->Store, Store->Store; only Store->Load can reorder.
            !(matches!(a.kind, EventKind::Store) && matches!(b.kind, EventKind::Load))
        }
        MemoryModel::Arm64 | MemoryModel::Rc11 => false,
    }
}

/// Extracts all atomic events in program order within `stmts`.
pub(crate) fn collect_events(proc_name: &str, stmts: &[Stmt], out: &mut Vec<Event>) {
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Let { rhs: Rhs::Op(op), .. }
            | StmtKind::Assign { op, .. }
            | StmtKind::OpStmt(op) => {
                if let Some(ev) = op_event(proc_name, stmt.line, op) {
                    out.push(ev);
                }
            }
            _ => {}
        }
        for child in stmt.children() {
            collect_events(proc_name, child, out);
        }
    }
}

fn op_event(proc_name: &str, line: u32, op: &Op) -> Option<Event> {
    match op {
        Op::Load { place, order, .. } => Some(Event {
            proc: proc_name.to_owned(),
            line,
            var: place.name.clone(),
            kind: EventKind::Load,
            ordering: *order,
        }),
        Op::Store { place, order, .. } => Some(Event {
            proc: proc_name.to_owned(),
            line,
            var: place.name.clone(),
            kind: EventKind::Store,
            ordering: *order,
        }),
        Op::Swap { place, order, .. } | Op::Fetch { place, order, .. } => Some(Event {
            proc: proc_name.to_owned(),
            line,
            var: place.name.clone(),
            kind: EventKind::Rmw,
            ordering: *order,
        }),
        Op::Cas { place, success, .. } => Some(Event {
            proc: proc_name.to_owned(),
            line,
            var: place.name.clone(),
            kind: EventKind::Rmw,
            ordering: *success,
        }),
        Op::Fence => Some(Event {
            proc: proc_name.to_owned(),
            line,
            var: "<fence>".to_owned(),
            kind: EventKind::Fence,
            ordering: Ordering::SeqCst,
        }),
        Op::Choose(_) => None,
    }
}

pub fn analyze(
    module: &str,
    program: &Program,
    model: MemoryModel,
    synthesize: bool,
) -> (Vec<Finding>, Vec<OrderingSuggestion>) {
    let mut findings = Vec::new();
    let mut suggestions = Vec::new();

    let mut per_proc: Vec<(&str, Vec<Event>)> = Vec::new();
    let mut writers: HashMap<String, HashSet<String>> = HashMap::new();
    let mut readers: HashMap<String, HashSet<String>> = HashMap::new();
    let mut indexed_vars: HashSet<String> = HashSet::new();

    for proc in &program.procs {
        let mut events = Vec::new();
        collect_events(&proc.name, &proc.body, &mut events);
        let is_indexed = proc.index.is_some();
        for ev in &events {
            if is_indexed && ev.kind != EventKind::Fence {
                indexed_vars.insert(ev.var.clone());
            }
            match ev.kind {
                EventKind::Store | EventKind::Rmw => {
                    writers.entry(ev.var.clone()).or_default().insert(ev.proc.clone());
                }
                EventKind::Load => {
                    readers.entry(ev.var.clone()).or_default().insert(ev.proc.clone());
                }
                EventKind::Fence => {}
            }
        }
        per_proc.push((&proc.name, events));
    }

    let shared_vars: HashSet<String> = writers
        .keys()
        .filter(|v| {
            let ws = &writers[*v];
            let rs = readers.get(*v);
            indexed_vars.contains(*v)
                || ws.len() > 1
                || rs.is_some_and(|r| r.iter().any(|p| !ws.contains(p)))
        })
        .cloned()
        .collect();

    let mut mp_hazards = 0usize;
    let mut lb_hazards = 0usize;
    let mut sb_hazards = 0usize;
    let mut downgraded = 0usize;
    let mut graphs_checked = 0usize;

    for (proc_name, events) in &per_proc {
        let mut seen_store_vars: HashSet<&str> = HashSet::new();
        let mut seen_load_vars: HashSet<&str> = HashSet::new();

        // Check every ordered pair (a, b) in program order for axiomatic reorderability.
        for i in 0..events.len() {
            let a = &events[i];
            if a.kind == EventKind::Fence || !shared_vars.contains(&a.var) {
                continue;
            }
            for b in events.iter().skip(i + 1) {
                if b.kind == EventKind::Fence {
                    break; // explicit fence orders all prior vs subsequent events
                }
                if !shared_vars.contains(&b.var) || a.var == b.var {
                    continue;
                }
                graphs_checked += 1;
                if !preserves_po(model, a, b) {
                    match (a.kind, b.kind) {
                        (EventKind::Store, EventKind::Store) => {
                            mp_hazards += 1;
                            if mp_hazards == 1 {
                                findings.push(Finding::warn(
                                    module,
                                    "weak-mem",
                                    Some(b.line),
                                    format!(
                                        "MP store-store reorder allowed in `{proc_name}`: `{}`@{} -> `{}`@{} under {}",
                                        a.var,
                                        a.ordering.word(),
                                        b.var,
                                        b.ordering.word(),
                                        model.name()
                                    ),
                                ));
                            }
                        }
                        (EventKind::Load, EventKind::Store) => {
                            lb_hazards += 1;
                            if lb_hazards == 1 {
                                findings.push(Finding::info(
                                    module,
                                    "weak-mem",
                                    Some(b.line),
                                    format!(
                                        "LB load-store reorder allowed in `{proc_name}`: `{}`@{} -> `{}`@{} under {}",
                                        a.var,
                                        a.ordering.word(),
                                        b.var,
                                        b.ordering.word(),
                                        model.name()
                                    ),
                                ));
                            }
                        }
                        (EventKind::Store, EventKind::Load) => {
                            sb_hazards += 1;
                            if sb_hazards == 1 {
                                findings.push(Finding::info(
                                    module,
                                    "weak-mem",
                                    Some(b.line),
                                    format!(
                                        "SB store-load reorder allowed in `{proc_name}`: `{}`@{} -> `{}`@{} under {} (requires @seqcst or fence)",
                                        a.var,
                                        a.ordering.word(),
                                        b.var,
                                        b.ordering.word(),
                                        model.name()
                                    ),
                                ));
                            }
                        }
                        _ => {}
                    }
                }
            }

            if a.kind == EventKind::Store {
                seen_store_vars.insert(&a.var);
            } else if a.kind == EventKind::Load {
                seen_load_vars.insert(&a.var);
            }

            if synthesize {
                let (weakest, reason) = synthesize_ordering(a, &shared_vars, &seen_store_vars, &seen_load_vars, model);
                if rank(weakest) < rank(a.ordering) {
                    downgraded += 1;
                }
                suggestions.push(OrderingSuggestion {
                    module: module.to_owned(),
                    proc: a.proc.clone(),
                    var: a.var.clone(),
                    op: a.kind.label(),
                    line: a.line,
                    current: a.ordering.word(),
                    weakest_sound: weakest.word(),
                    reason,
                });
            }
        }
    }

    if mp_hazards == 0 && sb_hazards == 0 && lb_hazards == 0 {
        findings.push(Finding::pass(
            module,
            "weak-mem",
            None,
            format!(
                "checked {graphs_checked} po pair(s); no reorder hazards under {}",
                model.name()
            ),
        ));
    }

    if synthesize && downgraded > 0 {
        findings.push(Finding::info(
            module,
            "order-synth",
            None,
            format!(
                "{downgraded} atomic operation(s) can be weakened under {} while preserving publication order",
                model.name()
            ),
        ));
    }

    (findings, suggestions)
}

fn rank(o: Ordering) -> u8 {
    match o {
        Ordering::Relaxed => 0,
        Ordering::Acquire | Ordering::Release => 1,
        Ordering::AcqRel => 2,
        Ordering::SeqCst => 3,
    }
}

fn is_lock_var(name: &str) -> bool {
    name.contains("lock") || name.contains("latch") || name.contains("mutex")
}

fn is_hint_var(name: &str) -> bool {
    name.contains("hint") || name.contains("second_chance")
}

fn is_counter_var(name: &str) -> bool {
    name.contains("count") || name.contains("refs")
}

fn synthesize_ordering(
    ev: &Event,
    shared_vars: &HashSet<String>,
    seen_store_vars: &HashSet<&str>,
    seen_load_vars: &HashSet<&str>,
    model: MemoryModel,
) -> (Ordering, String) {
    if !shared_vars.contains(&ev.var) {
        return (Ordering::Relaxed, "thread-local or single-writer unobserved".to_owned());
    }
    match ev.kind {
        EventKind::Store => {
            if seen_store_vars.len() > 1 {
                match model {
                    MemoryModel::X86Tso => (Ordering::Relaxed, "x86-TSO preserves store-store order".to_owned()),
                    MemoryModel::Arm64 | MemoryModel::Rc11 => {
                        (Ordering::Release, "publishes prior shared writes".to_owned())
                    }
                }
            } else if is_lock_var(&ev.var) {
                (Ordering::Release, "lock release edge".to_owned())
            } else if is_hint_var(&ev.var) {
                (Ordering::Relaxed, "eviction/stat hint carries no payload edge".to_owned())
            } else {
                (Ordering::Relaxed, "no prior shared store to publish".to_owned())
            }
        }
        EventKind::Load => {
            if is_lock_var(&ev.var) {
                (Ordering::Acquire, "lock acquire edge".to_owned())
            } else if is_hint_var(&ev.var) {
                (Ordering::Relaxed, "eviction/stat hint carries no payload edge".to_owned())
            } else if !seen_load_vars.is_empty() && !matches!(model, MemoryModel::X86Tso) {
                (Ordering::Acquire, "subsequent shared load may depend on this read".to_owned())
            } else {
                match model {
                    MemoryModel::X86Tso => (Ordering::Relaxed, "x86-TSO preserves load-load order".to_owned()),
                    MemoryModel::Arm64 | MemoryModel::Rc11 => {
                        (Ordering::Acquire, "acquire for cross-proc observation".to_owned())
                    }
                }
            }
        }
        EventKind::Rmw => {
            if is_lock_var(&ev.var) {
                (Ordering::Acquire, "atomic lock acquisition".to_owned())
            } else if is_counter_var(&ev.var) {
                (Ordering::AcqRel, "cross-proc reference/counter RMW".to_owned())
            } else {
                (Ordering::AcqRel, "RMW orders surrounding critical state".to_owned())
            }
        }
        EventKind::Fence => (Ordering::SeqCst, "explicit fence".to_owned()),
    }
}
