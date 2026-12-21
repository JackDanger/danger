//! Weak-memory axiomatic checker (`x86_64` TSO, `aarch64` ARMv8, `rc11`) and
//! weakest-sound-ordering synthesis for `.dg` models.

use std::collections::{HashMap, HashSet};

use crate::ast::{Op, Ordering, Program, Rhs, Stmt, StmtKind};
use crate::formal::{Finding, MemoryModel, OrderingSuggestion, Severity};

#[derive(Debug, Clone)]
struct Event {
    proc: String,
    line: u32,
    var: String,
    kind: EventKind,
    ordering: Ordering,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EventKind {
    Load,
    Store,
    Rmw,
    Fence,
}

impl EventKind {
    fn label(self) -> &'static str {
        match self {
            Self::Load => "load",
            Self::Store => "store",
            Self::Rmw => "rmw",
            Self::Fence => "fence",
        }
    }
}

fn collect_events(proc_name: &str, stmts: &[Stmt], out: &mut Vec<Event>) {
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
    let mut has_fence: HashSet<String> = HashSet::new();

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
                EventKind::Fence => {
                    has_fence.insert(ev.proc.clone());
                }
            }
        }
        per_proc.push((&proc.name, events));
    }

    // Variables accessed across distinct procs OR inside an indexed (multi-instance) proc.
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

    let mut sb_procs = Vec::new();
    let mut mp_issues = 0usize;
    let mut downgraded = 0usize;

    for (proc_name, events) in &per_proc {
        // Detect Store-Buffering (SB) pattern: store(x) followed by load(y) with x != y.
        let mut seen_store: Option<&Event> = None;
        let mut seen_fence_after_store = false;
        let mut seen_store_vars: HashSet<&str> = HashSet::new();
        let mut seen_load_vars: HashSet<&str> = HashSet::new();

        for ev in events {
            if ev.kind == EventKind::Fence {
                seen_fence_after_store = true;
                continue;
            }
            if ev.kind == EventKind::Store && shared_vars.contains(&ev.var) {
                if !seen_store_vars.is_empty()
                    && ev.ordering == Ordering::Relaxed
                    && !matches!(model, MemoryModel::X86Tso)
                {
                    mp_issues += 1;
                    findings.push(Finding {
                        module: module.to_owned(),
                        analysis: "weak-mem",
                        severity: Severity::Warning,
                        line: Some(ev.line),
                        message: format!(
                            "MP hazard on {} in `{}`: store to `{}` is @relaxed after earlier shared write(s) under {}",
                            model.name(),
                            proc_name,
                            ev.var,
                            model.name()
                        ),
                    });
                }
                seen_store = Some(ev);
                seen_fence_after_store = false;
                seen_store_vars.insert(&ev.var);
            }
            if ev.kind == EventKind::Load && shared_vars.contains(&ev.var) {
                if let Some(prev_store) = seen_store {
                    if prev_store.var != ev.var && !seen_fence_after_store {
                        let needs_sc = prev_store.ordering != Ordering::SeqCst || ev.ordering != Ordering::SeqCst;
                        if needs_sc {
                            sb_procs.push((*proc_name, prev_store.var.clone(), ev.var.clone(), ev.line));
                        }
                    }
                }
                seen_load_vars.insert(&ev.var);
            }

            if synthesize && ev.kind != EventKind::Fence {
                let (weakest, reason) = synthesize_ordering(ev, &shared_vars, &seen_store_vars, &seen_load_vars, model);
                if weakest != ev.ordering && rank(weakest) < rank(ev.ordering) {
                    downgraded += 1;
                }
                suggestions.push(OrderingSuggestion {
                    module: module.to_owned(),
                    proc: ev.proc.clone(),
                    var: ev.var.clone(),
                    op: ev.kind.label(),
                    line: ev.line,
                    current: ev.ordering.word(),
                    weakest_sound: weakest.word(),
                    reason,
                });
            }
        }
    }

    if !sb_procs.is_empty() && program.procs.len() >= 2 {
        let (proc_name, store_var, load_var, line) = &sb_procs[0];
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "weak-mem",
            severity: Severity::Info,
            line: Some(*line),
            message: format!(
                "SB pattern in `{proc_name}` (store `{store_var}` -> load `{load_var}`) requires @seqcst or fence under {}",
                model.name()
            ),
        });
    }

    if mp_issues == 0 && sb_procs.is_empty() {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "weak-mem",
            severity: Severity::Pass,
            line: None,
            message: format!("no weak-memory hazards detected under {}", model.name()),
        });
    }

    if synthesize && downgraded > 0 {
        findings.push(Finding {
            module: module.to_owned(),
            analysis: "order-synth",
            severity: Severity::Info,
            line: None,
            message: format!(
                "{downgraded} atomic operation(s) can be weakened under {} without violating publication order",
                model.name()
            ),
        });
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
            } else if ev.var.contains("lock") || ev.var.contains("latch") || ev.var.contains("mutex") {
                (Ordering::Release, "lock release edge".to_owned())
            } else if ev.var.contains("hint") || ev.var.contains("second_chance") {
                (Ordering::Relaxed, "eviction/stat hint carries no payload edge".to_owned())
            } else {
                (Ordering::Relaxed, "no prior shared store to publish".to_owned())
            }
        }
        EventKind::Load => {
            if ev.var.contains("lock") || ev.var.contains("latch") || ev.var.contains("mutex") {
                (Ordering::Acquire, "lock acquire edge".to_owned())
            } else if ev.var.contains("hint") || ev.var.contains("second_chance") {
                (Ordering::Relaxed, "eviction/stat hint carries no payload edge".to_owned())
            } else if !seen_load_vars.is_empty() && !matches!(model, MemoryModel::X86Tso) {
                (Ordering::Acquire, "subsequent shared load may depend on this read".to_owned())
            } else {
                match model {
                    MemoryModel::X86Tso => (Ordering::Relaxed, "x86-TSO preserves load-load order".to_owned()),
                    MemoryModel::Arm64 | MemoryModel::Rc11 => {
                        (Ordering::Acquire, "conservative acquire for cross-proc observation".to_owned())
                    }
                }
            }
        }
        EventKind::Rmw => {
            if ev.var.contains("lock") || ev.var.contains("latch") || ev.var.contains("mutex") {
                (Ordering::Acquire, "atomic lock acquisition".to_owned())
            } else if ev.var.contains("count") || ev.var.contains("refs") {
                (Ordering::AcqRel, "cross-proc reference/counter RMW".to_owned())
            } else {
                (Ordering::AcqRel, "RMW orders surrounding critical state".to_owned())
            }
        }
        EventKind::Fence => (Ordering::SeqCst, "explicit fence".to_owned()),
    }
}
