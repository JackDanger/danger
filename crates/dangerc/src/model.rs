use std::collections::BTreeSet;
use std::fmt::Write;

use crate::ast::*;
use crate::diag::{Error, Result};
use crate::gen;
use crate::lexer::{line_mark, render, Token};
use crate::messages::{Remembered, Seen};
use crate::positions::Points;
use crate::rename::{arm_parts, binders};
use crate::sema::{free_identifiers, Hoisted, ProcInfo, Symbols};

mod types;

const DONE: &str = "u32::MAX";

enum Term {
    Open,
    Goto(usize),
    Branch(String, usize, usize),
    Done,
}

struct Block {
    line: u32,
    prologue: String,
    describe: String,
    boundary: bool,
    head: String,
    /// Whether the step from here takes a lock.
    locks: bool,
    label: Option<String>,
    /// Whether only a broken program of an audit runs it.
    broken: bool,
    /// Original statement identity before `audit::breaks` injects broken clones.
    origin: Option<u32>,
    retry: Option<Retry>,
    guards: Vec<Guard>,
    code: Vec<String>,
    term: Term,
}

/// A lock held while a block runs: the guard's name, the lock, and which element of an array.
#[derive(Clone)]
struct Guard {
    name: String,
    lock: String,
    index: Option<String>,
    hold: Hold,
}

/// How a region treats its lock. Only an audit's broken programs do anything but own it.
#[derive(Clone, PartialEq)]
enum Hold {
    Owned,
    /// The region works on the lock's value without owning it.
    Ignored,
    /// The region works on a copy that it read a step earlier: the locals holding the copy and
    /// what it was.
    Torn(String, String),
    /// The region never releases the lock.
    Forever,
}

/// For an audit, the outermost loop around a block that only tries again, and the locals it sets.
#[derive(Clone)]
struct Retry {
    number: usize,
    sets: BTreeSet<String>,
}

/// A loop being lowered: where `break` and `continue` go, and how many locks were held outside it.
struct Loop {
    exit: usize,
    again: usize,
    locks_outside: usize,
    matches_outside: usize,
}

struct Lowerer<'a> {
    symbols: &'a Symbols,
    proc: &'a Proc,
    hoisted: &'a [Hoisted],
    prologues: Vec<String>,
    blocks: Vec<Block>,
    guards: Vec<Guard>,
    loops: Vec<Loop>,
    /// The code that forgets the value of each `match` being lowered, innermost last.
    matches: Vec<String>,
    /// How many broken statements of an audit surround the one being lowered.
    broken: usize,
    /// Whether the program tells an audit what its processes read.
    audit: bool,
    retry: Option<Retry>,
    /// Whether a claim reads the messages ever sent, and those ever received.
    remembers: (bool, bool),
    /// The locals to forget when the block that declares them ends.
    forgettable: BTreeSet<String>,
    /// Names referenced in any claim, constraint, or cover (never eliminated or zeroed).
    claimed: &'a BTreeSet<String>,
}

/// Each atomic location and each lock gets a number, for the happens-before tracker.
fn location_module(program: &Program) -> String {
    let mut out = String::from("pub mod loc {\n    use super::*;\n");
    let mut base = String::from("0");
    for s in &program.shared {
        let count = match &s.kind {
            SharedKind::AtomicArray { len, .. } | SharedKind::Mutex { len: Some(len), .. } => format!("({}) as usize", render(len)),
            _ => "1".to_string(),
        };
        writeln!(out, "    pub fn {}(i: usize) -> usize {{ {base} + i }}", s.name).unwrap();
        base = format!("{}(0) + {count}", s.name);
    }
    writeln!(out, "    pub fn __total() -> usize {{ {base} }}\n}}\n").unwrap();
    out
}

pub fn generate(program: &Program, symbols: &Symbols, infos: &[ProcInfo], constraints: &[Tokens], name: &str) -> Result<String> {
    generated(program, symbols, infos, constraints, name, None)
}

/// The checker's source. With `audit`, code that `crate::audit` wrote, the program runs the audit.
pub fn generated(
    program: &Program,
    symbols: &Symbols,
    infos: &[ProcInfo],
    constraints: &[Tokens],
    name: &str,
    audit: Option<&str>,
) -> Result<String> {
    let remembered = Remembered::of(program, &symbols.message_types);
    let remembers = (remembered.any(Seen::Sent), remembered.any(Seen::Received));
    let helpers = remembered.code(program);
    let mut program = crate::messages::expand(program);
    let mut constraints_owned = constraints.to_vec();
    crate::array_ref::rewrite(&mut program, &mut constraints_owned);
    let constraints: &[Tokens] = &constraints_owned;
    let points = Points::take(&mut program);
    let program = &program;
    let tracked = symbols.weak_orderings();
    let has_mail = !symbols.message_types.is_empty();
    let has_locks = !symbols.mutexes.is_empty();
    let mut out = String::from(gen::LINT_ALLOWS);
    // See `quick.rs`: the same search, already compiled in the runtime.
    out.push_str("#![allow(unexpected_cfgs)]\n#[cfg(not(danger_quick))]\nuse danger_rt::check as __check;\n#[cfg(danger_quick)]\nuse danger_rt::check::erased::check as __check;\n");
    out.push_str("use danger_rt::{Invariant as __Invariant, LeadsTo as __LeadsTo, Pid, Refinement as __Refinement, RefinementOf as __RefinementOf, Sender, Status as __Status, Transition as __Transition};\n");
    out.push_str("macro_rules! log { ($($t:tt)*) => {} }\n");
    // What the program prints goes to stderr: the checker's stdout holds only its own answers, which
    // `danger` and scripts read, so no `println!` of a model can write a verdict line.
    out.push_str("macro_rules! println { ($($t:tt)*) => { ::std::eprintln!($($t)*) } }\nmacro_rules! print { ($($t:tt)*) => { ::std::eprint!($($t)*) } }\n\n");
    out.push_str(&gen::rust_items(program, Only::Model));
    let (names, words) = types::of(program);
    out.push_str(&words);
    if has_mail {
        out.push_str(&gen::envelope(program, symbols));
    }
    out.push_str(&gen::pid_module(program));
    if tracked || audit.is_some() {
        out.push_str(&location_module(program));
    }
    writeln!(out, "const __DONE: u32 = {DONE};\n").unwrap();

    let dormant = program.procs.iter().any(|p| p.dormant);
    out.push_str("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct __Globals {\n");
    for s in &program.shared {
        match &s.kind {
            SharedKind::Mutex { inner, len } => {
                let owner = gen::array_of("Option<usize>".into(), len);
                writeln!(out, "    pub {0}: {1},\n    pub {0}__owner: {owner},", s.name, gen::array_of(render(inner), len)).unwrap()
            }
            SharedKind::Atomic { prim } if s.havoc => {
                writeln!(out, "    pub {0}: {1},\n    pub {0}__written: std::collections::BTreeSet<{1}>,", s.name, prim).unwrap()
            }
            SharedKind::AtomicArray { prim, .. } if s.havoc => writeln!(
                out,
                "    pub {0}: {1},\n    pub {0}__written: Vec<std::collections::BTreeSet<{2}>>,",
                s.name,
                render(&s.ty),
                prim
            )
            .unwrap(),
            _ => writeln!(out, "    pub {}: {},", s.name, render(&s.ty)).unwrap(),
        }
    }
    for a in &program.auxes {
        writeln!(out, "    pub {}: {},", a.name, render(&a.ty)).unwrap();
    }
    if dormant {
        out.push_str("    pub __started: Vec<bool>,\n");
    }
    if tracked {
        out.push_str("    pub __hb: danger_rt::hb::Hb,\n");
    }
    out.push_str("}\n\nimpl __Globals {\n    fn new() -> Self {\n        __Globals {\n");
    for s in &program.shared {
        let init = render(&s.init);
        let value = match &s.kind {
            SharedKind::AtomicArray { len, .. } | SharedKind::Mutex { len: Some(len), .. } if s.init_by_index() => {
                format!("std::array::from_fn::<_, {{ {} }}, _>(|__k| ({init})(__k))", render(len))
            }
            _ => init,
        };
        writeln!(out, "            {}: {value},", s.name).unwrap();
        match &s.kind {
            SharedKind::Mutex { len: Some(len), .. } => writeln!(out, "            {}__owner: [None; {}],", s.name, render(len)).unwrap(),
            SharedKind::Mutex { .. } => writeln!(out, "            {}__owner: None,", s.name).unwrap(),
            SharedKind::Atomic { .. } if s.havoc => {
                writeln!(out, "            {}__written: [{}].into_iter().collect(),", s.name, render(&s.init)).unwrap();
            }
            SharedKind::AtomicArray { .. } if s.havoc => {
                writeln!(out, "            {0}__written: Vec::new(),", s.name).unwrap();
            }
            _ => {}
        }
    }
    for a in &program.auxes {
        let init = render(&a.init);
        let by_index = a.init.first().is_some_and(|t| t.is("|")) && a.ty.first().is_some_and(|t| t.is("["));
        let value = if by_index { format!("std::array::from_fn(|__k| ({init})(__k))") } else { init };
        writeln!(out, "            {}: {value},", a.name).unwrap();
    }
    if dormant {
        out.push_str("            __started: vec![false; pid::total()],\n");
    }
    if tracked {
        let weak: Vec<String> = program
            .shared
            .iter()
            .filter(|s| symbols.weak.contains(&s.name) && !s.havoc)
            .map(|s| match &s.kind {
                SharedKind::AtomicArray { len, .. } => format!("for __k in 0..({}) as usize {{ t[loc::{}(__k)] = true; }}", render(len), s.name),
                _ => format!("t[loc::{}(0)] = true;", s.name),
            })
            .collect();
        writeln!(
            out,
            "            __hb: danger_rt::hb::Hb::new(pid::total(), {{ let mut t = vec![false; loc::__total()]; {} t }}),",
            weak.join(" ")
        )
        .unwrap();
    }
    out.push_str("        }\n    }\n}\n\n");
    for s in program.shared.iter().filter(|s| s.havoc) {
        if let SharedKind::AtomicArray { .. } = s.kind {
            writeln!(out, "fn __havoc_init_{0}(g: &mut __Globals) {{ if g.{0}__written.is_empty() {{ g.{0}__written = g.{0}.iter().map(|v| [*v].into_iter().collect()).collect(); }} }}", s.name).unwrap();
        }
    }

    // A lock's number is its position among the locks, plus their count for each element before it.
    if has_locks {
        let locks = symbols.mutexes.len().max(1);
        writeln!(out, "fn __unlock(g: &mut __Globals, lock: usize, __me: usize) {{\n    match lock % {locks} {{").unwrap();
        for (k, name) in symbols.mutexes.keys().enumerate() {
            let (at, element) = if symbols.lock_arrays.contains(name) { (format!("[lock / {locks}]"), format!("lock / {locks}")) } else { (String::new(), "0".into()) };
            let hb = if tracked { format!(" g.__hb.unlock(__me, loc::{name}({element}));") } else { String::new() };
            writeln!(out, "        {k} => {{ g.{name}__owner{at} = None;{hb} }}").unwrap();
        }
        out.push_str("        _ => unreachable!(),\n    }\n}\n\n");
    }

    if has_mail {
        out.push_str("/// The receiver's mailbox discipline: (unordered, lossy, duplicating).\nfn __discipline(pid: usize) -> (bool, bool, bool) {\n");
        for proc in &program.procs {
            let m = proc.mailbox.clone().unwrap_or_default();
            writeln!(
                out,
                "    if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ return ({1}, {2}, {3}); }}",
                proc.name, m.unordered, m.lossy, m.duplicating
            )
            .unwrap();
        }
        out.push_str("    unreachable!(\"no process {pid}\")\n}\n\n");
        out.push_str(
            "fn __deliver(net: &mut danger_rt::Net<__Message>, to: usize, from: usize, message: __Message, o: &mut danger_rt::Oracle) {\n    \
             let (__unordered, __lossy, __duplicating) = __discipline(to);\n    \
             let copies = match (__lossy, __duplicating) { (false, false) => 1, (true, false) => o.choose(2), (false, true) => 1 + o.choose(2), (true, true) => o.choose(3) };\n    \
             for _ in 0..copies { net.send(to, from, message.clone(), __unordered); }\n}\n\n",
        );
    }
    for monitor in &program.monitors {
        out.push_str(&monitor_code(monitor));
    }
    for spec in &program.specs {
        // The specs that refine it: their states bound its search as the program's do.
        let sources: Vec<&str> = program.spec_refinements.iter().filter(|r| r.spec == spec.name).filter_map(|r| r.from.as_deref()).collect();
        out.push_str(&spec_code(spec, &program.refinements, &sources, &crate::vacuity::fixed_names(program), &names)?);
        out.push_str(&spec_refinement_code(spec, program));
    }

    let claimed = crate::scopes::claimed(program, constraints);
    let lowered_procs = program
        .procs
        .iter()
        .zip(infos)
        .map(|(proc, info)| process(audit.is_some(), proc, info, symbols, remembers, &points, &claimed))
        .collect::<Result<Vec<_>>>()?;
    let mut steps = Vec::with_capacity(lowered_procs.len());
    let mut stops = Vec::with_capacity(lowered_procs.len());
    let mut eliminated = Vec::with_capacity(lowered_procs.len());
    for (step, stop, elim) in lowered_procs {
        steps.push(step);
        stops.push(stop);
        eliminated.push(elim);
    }
    if audit.is_none() {
        points.check(&program.procs.iter().map(|p| p.name.as_str()).zip(stops).collect::<Vec<_>>())?;
    }
    out.extend(steps.iter().map(String::as_str));

    // The explorer copies each state over one that it is done with, whose vectors then have the room already.
    let fields: Vec<&str> = ["g"].into_iter().chain(program.procs.iter().map(|proc| proc.name.as_str())).chain(has_mail.then_some("net")).collect();
    let each = |code: &dyn Fn(&str) -> String| fields.iter().map(|field| code(field)).collect::<Vec<_>>().join(" ");
    writeln!(
        out, "impl Clone for __State {{\n    fn clone(&self) -> Self {{ __State {{ {} }} }}\n    fn clone_from(&mut self, from: &Self) {{ {} }}\n}}\n",
        each(&|field| format!("{field}: self.{field}.clone(),")), each(&|field| format!("self.{field}.clone_from(&from.{field});")),
    ).unwrap();
    out.push_str("#[derive(PartialEq, Eq, Hash, Debug)]\npub struct __State {\n    pub g: __Globals,\n");
    for proc in &program.procs {
        writeln!(out, "    pub {0}: Vec<__{0}Locals>,", proc.name).unwrap();
    }
    if has_mail {
        out.push_str("    pub net: danger_rt::Net<__Message>,\n}\n\n");
        out.push_str("danger_rt::model_snapshots!(__Snapshots, __State, __Globals, __Message, {\n");
    } else {
        out.push_str("}\n\n");
        out.push_str("danger_rt::model_snapshots!(__Snapshots, __State, __Globals, {\n");
    }
    for proc in &program.procs {
        writeln!(out, "    {0}: __{0}Locals,", proc.name).unwrap();
    }
    out.push_str("});\n\n");

    if !program.transitions.is_empty() {
        out.push_str(&gen::view_struct(program, symbols));
    }
    out.push_str(&helpers);
    // A bound operation argument observes the process identity. Renaming it can
    // turn the wrong argument into a matching one.
    let indexed_calls = program.refinements.iter().flat_map(|r| &r.linearizable).any(|p| p.argument.is_some());
    let symmetry = if audit.is_some() || indexed_calls { String::new() } else { crate::symmetry::code(program, symbols, infos, &eliminated, constraints, &steps) };
    let rows = rows_code(&out, &symbols.message_types, &names);
    let mut the_model = model_impl(program, symbols, infos, &eliminated, constraints, &symmetry, &remembered);
    if let Some(rows) = rows {
        out.push_str(&rows);
        the_model = the_model.replacen("    type State = __State;\n\n", ROWS_IMPL, 1);
    }
    out.push_str(&the_model);
    out.push_str("fn __is_initial(s: &__State) -> bool {\n    static INITIAL: std::sync::OnceLock<__State> = std::sync::OnceLock::new();\n    s == INITIAL.get_or_init(<__TheModel as danger_rt::Model>::init)\n}\n\n");
    for r in &program.refinements {
        let view = gen::state_view(program, symbols, "__s");
        let fields: Vec<String> = r.fields.iter().map(|(f, e)| format!("{f}: {{ {} }}", render(e))).collect();
        writeln!(out, "fn refmap_{0}(__s: &__State) -> {0} {{\n{view}{0} {{ {1} }}\n}}", r.spec, fields.join(", ")).unwrap();
        writeln!(out, "fn refinit_{0}(a: &{0}) -> bool {{ *a == {0}::init() }}", r.spec).unwrap();
        if r.linearizable.is_empty() {
            writeln!(out, "fn refnext_{0}(a: &{0}, b: &{0}) -> bool {{ a.successors().contains(b) }}\n", r.spec).unwrap();
        } else {
            writeln!(out, "fn refnext_{0}(old: &__State, new: &__State, a: &{0}, b: &{0}) -> Result<(), String> {{", r.spec).unwrap();
            out.push_str("    let mut performed = false;\n");
            for LinearizationPoint { proc, label, action, argument } in &r.linearizable {
                let successors = if argument.is_some() {
                    let process = program.procs.iter().find(|p| p.name == *proc).expect("checked process");
                    let start = gen::index_start(process);
                    format!("a.__bound_{action}(Some({start} + __instance))")
                } else {
                    format!("a.action_{action}()")
                };
                writeln!(out, r#"    for (__instance, (before, after)) in old.{proc}.iter().zip(&new.{proc}).enumerate() {{
        if before.done() && !after.done() {{ return Err("completed call {proc} restarted".into()); }}"#).unwrap();
                let at = if let Some(label) = label {
                    writeln!(out, r#"        if after.__point_{label} > 1 {{ return Err("call {proc} reached {label} twice".into()); }}
        if after.done() && after.__point_{label} == 0 {{ return Err("call {proc} completed without reaching {label}".into()); }}
        let point = before.__point_{label} == 0 && after.__point_{label} == 1;"#).unwrap();
                    format!("{proc} at {label}")
                } else {
                    out.push_str("        let point = !before.returned() && after.returned();\n");
                    format!("completion of {proc}")
                };
                writeln!(out, r#"        if point {{
            if performed {{ return Err("multiple calls linearized in one step".into()); }}
            performed = true;
            if !{successors}.contains(b) {{
                return Err(format!("{at} must take {action}, but mapped {{a:?}} -> {{b:?}}"));
            }}
        }}
    }}"#).unwrap();
            }
            out.push_str(r#"    if !performed && a != b {
        return Err(format!("abstract state changed outside a linearization point: {a:?} -> {b:?}"));
    }
    Ok(())
}
"#);
        }
    }
    if let Some(audit) = audit {
        out.push_str(audit);
        return Ok(out);
    }
    let mut notes = Vec::new();
    for r in &program.refinements {
        let spec = program.specs.iter().find(|s| s.name == r.spec).expect("sema checked the spec");
        if spec.actions.iter().any(|a| a.fair.is_some()) {
            notes.push(format!("refines {0}: checked for safety only; {0}'s fairness is not checked against the program", r.spec));
        }
    }
    if tracked {
        let weak: Vec<&str> = symbols.weak.iter().filter(|w| !symbols.havoc.contains(*w)).map(String::as_str).collect();
        notes.push(format!(
            "weak orderings on {}: a pass needs every race in every explored execution to be between two seqcst accesses (DRF-SC), which makes the program robust",
            weak.join(", ")
        ));
    }
    writeln!(out, "fn __notes() -> Vec<&'static str> {{ vec!{notes:?} }}\n").unwrap();
    out.push_str("fn main() {\n    let options = danger_rt::Options::from_args();\n");
    if crate::slice::recording() {
        // The search is this checker's: the calls that follow are all of its calls.
        out.push_str("    __dg_record(\"@ran\");\n");
    }
    if program.properties.iter().any(|p| matches!(p.formula, Temporal::Within { .. })) {
        out.push_str("    if options.trace.is_none() && options.simulation.is_none() {\n        danger_rt::check::count_steps();\n    }\n");
    }
    out.push_str("    match std::env::var(\"DANGER_SPEC\").ok().as_deref() {\n        None => {\n");
    out.push_str("            __notes().iter().for_each(|note| danger_rt::answers::line(format_args!(\"{note}\")));\n");
    writeln!(out, "            __check::<__TheModel>(\"{name}\", options)\n        }}").unwrap();
    for spec in &program.specs {
        let options = if program.refinements.iter().chain(&program.spec_refinements).any(|r| r.spec == spec.name) {
            format!("danger_rt::Options {{ within: Some(|| {{ let reached = __within_{}(); (reached.states.len(), reached.all) }}), ..options }}", spec.name)
        } else {
            "options".to_owned()
        };
        writeln!(out, "        Some(\"{0}\") => __check::<__{0}SpecModel>(\"spec {0}\", {options}),", spec.name).unwrap();
    }
    out.push_str("        Some(other) => {\n            eprintln!(\"no spec named {other}\");\n            std::process::exit(2);\n        }\n    }\n}\n");
    Ok(out)
}

fn process(
    audit: bool,
    proc: &Proc,
    info: &ProcInfo,
    symbols: &Symbols,
    remembers: (bool, bool),
    points: &Points,
    claimed: &BTreeSet<String>,
) -> Result<(String, Vec<String>, BTreeSet<String>)> {
    let forgettable = crate::scopes::forgettable(&proc.body, claimed);
    let mut lowerer = Lowerer {
        forgettable,
        claimed,
        symbols,
        proc,
        hoisted: &info.hoisted,
        prologues: Vec::new(),
        blocks: Vec::new(),
        guards: Vec::new(),
        loops: Vec::new(),
        matches: Vec::new(),
        broken: 0,
        audit,
        retry: None,
        remembers,
    };
    let entry = lowerer.new_block(proc.line, "start".into(), true);
    let end = lowerer.lower(&proc.body, entry)?;
    lowerer.blocks[end].term = Term::Done;

    // Conservative backward liveness across the lowered CFG.
    // Locals not live at any boundary (and not pinned by claims/index/audit) are omitted from
    // `__{n}Locals` and emitted as plain `let mut` locals inside `step_{n}`.
    // Locals live at only a subset of boundaries are reset to their default value when a step
    // exits at any other boundary (or `__DONE`), preventing dead values from multiplying states.
    let live_at = if audit {
        Vec::new()
    } else {
        boundary_liveness(&lowerer.blocks, &info.hoisted)
    };
    let proc_index = proc.index.as_ref().map(|(v, _, _)| v.as_str());
    let is_pinned = |h: &Hoisted| audit || proc_index == Some(h.name.as_str()) || claimed.contains(&h.name);
    let mut eliminated = BTreeSet::new();
    let mut live_pcs: Vec<Option<Vec<usize>>> = Vec::with_capacity(info.hoisted.len());
    for (idx, h) in info.hoisted.iter().enumerate() {
        if is_pinned(h) {
            live_pcs.push(None);
        } else if live_at[idx].is_empty() {
            eliminated.insert(h.name.clone());
            live_pcs.push(Some(Vec::new()));
        } else {
            live_pcs.push(Some(live_at[idx].clone()));
        }
    }
    let kept: Vec<&Hoisted> = info.hoisted.iter().filter(|h| !eliminated.contains(&h.name)).collect();

    let n = &proc.name;
    let mut out = String::new();
    let has_mail = !symbols.message_types.is_empty();
    let has_locks = !symbols.mutexes.is_empty();
    let has_pending = has_mail || has_locks;
    let plain = kept.iter().all(|h| blank(&h.ty) == "Default::default()");
    let derived = if plain { ", Default" } else { "" };
    writeln!(out, "#[derive(Clone, PartialEq, Eq, Hash, Debug{derived})]\npub struct __{n}Locals {{\n    pub pc: u32,").unwrap();
    for label in &info.linearization_labels {
        writeln!(out, "    pub __point_{label}: u8,").unwrap();
    }
    if has_mail {
        out.push_str("    pub __pending: Vec<danger_rt::Pending<__Message>>,\n");
    } else if has_locks {
        out.push_str("    pub __pending: Vec<danger_rt::Pending<()>>,\n");
    }
    for h in &kept {
        writeln!(out, "    {}pub {}: {},", line_mark(h.line), h.name, saved_type(&h.ty)).unwrap();
    }
    if symbols.weak_orderings() {
        out.push_str("    /// Whether this wait's first failed load is recorded: on hardware the wait spins, and a failed\n    /// load can race with the store that ends it.\n    pub __waited: bool,\n");
    }
    out.push_str("}\n\n");

    if !plain {
        let pending = if has_pending { "__pending: Vec::new(), " } else { "" };
        let waited = if symbols.weak_orderings() { "__waited: false, " } else { "" };
        let markers: String = info.linearization_labels.iter().map(|label| format!("__point_{label}: 0, ")).collect();
        let fields: String = kept
            .iter()
            .map(|h| format!("{}: {}, ", h.name, if saved_type(&h.ty) == h.ty { blank(&h.ty) } else { "Default::default()".into() }))
            .collect();
        writeln!(out, "impl Default for __{n}Locals {{\n    fn default() -> Self {{ Self {{ pc: 0, {pending}{waited}{markers}{fields}}} }}\n}}\n").unwrap();
    }

    writeln!(out, "impl __{n}Locals {{").unwrap();
    if has_pending {
        out.push_str("    pub fn done(&self) -> bool { self.pc == __DONE && self.__pending.is_empty() }\n");
    } else {
        out.push_str("    pub fn done(&self) -> bool { self.pc == __DONE }\n");
    }
    // Whether the call has returned: its code is done, though deferred unlocks and sends may still
    // be pending. Those release a lock or deliver a message after the body's last step, so a
    // completion linearization point is the step that returns, not the one that drains them.
    out.push_str("    pub fn returned(&self) -> bool { self.pc == __DONE }\n");
    writeln!(out, "    pub fn started(&self) -> bool {{ self.pc != {entry} }}").unwrap();
    out.push_str("    pub fn panicked(&self) -> bool { false }\n");

    let mut methods: Vec<(String, Vec<usize>)> = Vec::new();
    for (id, b) in lowerer.blocks.iter().enumerate() {
        if let Some(l) = &b.label {
            let method = format!("at_{l}");
            match methods.iter_mut().find(|(name, _)| *name == method) {
                Some((_, ids)) => ids.push(id),
                None => methods.push((method, vec![id])),
            }
        }
    }
    let stops: Vec<(usize, String)> = lowerer
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.boundary && !b.broken)
        .map(|(id, b)| (id, crate::positions::name(&b.describe, b.locks).to_owned()))
        .collect();
    let (ids, stops): (Vec<usize>, Vec<String>) = stops.into_iter().unzip();
    methods.extend(points.methods(&stops).into_iter().map(|(name, at)| {
        let mut matched: Vec<usize> = at.into_iter().map(|k| ids[k]).collect();
        let origins: BTreeSet<u32> = matched.iter().filter_map(|&id| lowerer.blocks[id].origin).collect();
        if !origins.is_empty() {
            matched.extend(
                lowerer
                    .blocks
                    .iter()
                    .enumerate()
                    .filter(|(_, b)| b.boundary && b.broken && b.origin.is_some_and(|o| origins.contains(&o)))
                    .map(|(id, _)| id),
            );
        }
        (name, matched)
    }));
    for (method, ids) in &methods {
        let pcs = if ids.is_empty() { "false".to_owned() } else { ids.iter().map(|i| format!("self.pc == {i}")).collect::<Vec<_>>().join(" || ") };
        writeln!(out, "    pub fn {method}(&self) -> bool {{ {pcs} }}").unwrap();
    }
    out.push_str("}\n\n");
    if proc.index.is_none() {
        // A bare label reference to an unindexed proc (`p.at(LABEL)` in an invariant or
        // property) renders the proc's one-element set — `Vec<__{n}Locals>` — because that is
        // what the view binds and what keeps explicit `p[0]` accesses working on the same
        // name. The labels have to be reachable through the set for those references to
        // compile; the set carries them through to its single instance. Indexed procs keep
        // refusing a bare `p.at(...)`: without an index there is no single instance to name.
        let methods: Vec<String> = methods.into_iter().map(|(name, _)| name).chain(["started".into(), "done".into(), "panicked".into()]).collect();
        let signatures: String = methods.iter().map(|m| format!("    fn {m}(&self) -> bool;\n")).collect();
        let bodies: String = methods.iter().map(|m| format!("    fn {m}(&self) -> bool {{ self.first().unwrap().{m}() }}\n")).collect();
        writeln!(out, "pub trait {n}_Labels {{\n{signatures}}}\n\nimpl {n}_Labels for Vec<__{n}Locals> {{\n{bodies}}}\n\n").unwrap();
    }

    if audit {
        let broken: Vec<String> = lowerer.blocks.iter().enumerate().filter(|(_, b)| b.broken).map(|(id, _)| format!("{id} | ")).collect();
        writeln!(out, "fn broken_{n}(pc: u32) -> bool {{ matches!(pc, {}4294967294) }}\n", broken.concat()).unwrap();
        let retry = |answer: &dyn Fn(&Retry) -> String| -> String {
            lowerer.blocks.iter().enumerate().filter_map(|(id, b)| Some(format!("{id} => {}, ", answer(b.retry.as_ref()?)))).collect()
        };
        writeln!(out, "fn retry_{n}(pc: u32) -> u32 {{ match pc {{ {}_ => 0 }} }}\n", retry(&|r| r.number.to_string())).unwrap();
        let sets = |r: &Retry| format!("matches!(name, {})", r.sets.iter().map(|s| format!("\"{s}\"")).chain(["\"\"".into()]).collect::<Vec<_>>().join(" | "));
        writeln!(out, "fn retried_{n}(pc: u32, name: &str) -> bool {{ let _ = name; match pc {{ {}_ => false }} }}\n", retry(&sets)).unwrap();
    }
    writeln!(out, "fn location_{n}(pc: u32) -> &'static str {{\n    match pc {{").unwrap();
    for (id, b) in lowerer.blocks.iter().enumerate() {
        if b.boundary {
            writeln!(out, "        {id} => \"line {}: {}\",", b.line, escape_str(&b.describe)).unwrap();
        }
    }
    out.push_str("        __DONE => \"done\",\n        _ => \"(inside a step)\",\n    }\n}\n\n");

    if has_mail {
        writeln!(
            out,
            "fn step_{n}(__L: &mut __{n}Locals, __g: &mut __Globals, __net: &mut danger_rt::Net<__Message>, __me: usize, __o: &mut danger_rt::Oracle) -> __Status {{"
        )
        .unwrap();
    } else {
        writeln!(
            out,
            "fn step_{n}(__L: &mut __{n}Locals, __g: &mut __Globals, __me: usize, __o: &mut danger_rt::Oracle) -> __Status {{"
        )
        .unwrap();
    }
    if proc.dormant {
        out.push_str("    if !__g.__started[__me] { return __Status::Blocked; }\n");
    }
    writeln!(out, "    let me = Pid::<{}>::new(__me);", gen::message_type(proc)).unwrap();
    match (has_mail, has_locks) {
        (true, true) => out.push_str(
            "    if !__L.__pending.is_empty() {\n        match __L.__pending.remove(0) {\n            danger_rt::Pending::Send(to, message) => __deliver(__net, to, __me, message, __o),\n            danger_rt::Pending::Unlock(lock) => __unlock(__g, lock, __me),\n        }\n        return __Status::Ran;\n    }\n",
        ),
        (true, false) => out.push_str(
            "    if !__L.__pending.is_empty() {\n        if let danger_rt::Pending::Send(to, message) = __L.__pending.remove(0) { __deliver(__net, to, __me, message, __o); }\n        return __Status::Ran;\n    }\n",
        ),
        (false, true) => out.push_str(
            "    if !__L.__pending.is_empty() {\n        if let danger_rt::Pending::Unlock(lock) = __L.__pending.remove(0) { __unlock(__g, lock, __me); }\n        return __Status::Ran;\n    }\n",
        ),
        (false, false) => {}
    }
    out.push_str("    if __L.pc == __DONE { return __Status::Done; }\n    let mut __pc = __L.pc;\n    let mut __step_acquired: u64 = 0;\n");
    for h in &info.hoisted {
        if eliminated.contains(&h.name) {
            writeln!(out, "    {2}let mut {0}: {1} = {3};", h.name, h.ty, line_mark(h.line), empty_value(&h.ty)).unwrap();
        } else {
            let unwrap = if saved_type(&h.ty) == h.ty { "" } else { ".0" };
            let empty = blank(&h.ty);
            let taken = if empty == "Default::default()" { format!("std::mem::take(&mut __L.{})", h.name) } else { format!("std::mem::replace(&mut __L.{}, {empty})", h.name) };
            writeln!(out, "    {2}let mut {0}: {1} = {taken}{unwrap};", h.name, h.ty, line_mark(h.line)).unwrap();
        }
    }
    out.push_str("    let mut __first = true;\n    let __status = 'run: loop {\n        __o.tick();\n        match __pc {\n");
    for (id, b) in lowerer.blocks.iter().enumerate() {
        writeln!(out, "            {id} => {{").unwrap();
        if b.boundary {
            // Record entry, not departure. The next scheduled step starts at the
            // same label, and deferred sends/unlocks must not count it again.
            if let Some(label) = b.label.as_ref().filter(|l| info.linearization_labels.contains(*l)) {
                writeln!(out, "                if !__first {{ __L.__point_{label} = (__L.__point_{label} + 1).min(2); }}").unwrap();
            }
            out.push_str("                if !__first { break 'run __Status::Ran; }\n                __first = false;\n");
        }
        if !b.prologue.is_empty() {
            writeln!(out, "                {}", b.prologue).unwrap();
        }
        if b.locks && !b.head.is_empty() {
            writeln!(out, "                {}{}", line_mark(b.line), b.head).unwrap();
        }
        out.push_str("                {\n");
        for Guard { name, lock, index, hold } in &b.guards {
            match index {
                _ if matches!(hold, Hold::Torn(..)) => {
                    let Hold::Torn(copy, _) = hold else { unreachable!() };
                    writeln!(out, "                    let {name} = &mut {copy};").unwrap()
                }
                None => writeln!(out, "                    let {name} = &mut __g.{lock};").unwrap(),
                Some(at) => {
                    writeln!(out, "                    let {name} = unsafe {{ &mut *std::ptr::addr_of_mut!(__g.{lock}[{at}]) }};").unwrap();
                }
            }
        }
        if !b.locks && !b.head.is_empty() {
            writeln!(out, "                    {}{}", line_mark(b.line), b.head).unwrap();
        }
        for line in &b.code {
            writeln!(out, "                    {line}").unwrap();
        }
        let term = match &b.term {
            Term::Open => "unreachable!()".to_string(),
            Term::Goto(t) => format!("__pc = {t}; continue 'run;"),
            Term::Branch(cond, t, e) => format!("if {cond} {{ __pc = {t}; }} else {{ __pc = {e}; }} continue 'run;"),
            Term::Done => "__pc = __DONE; break 'run __Status::Ran;".to_string(),
        };
        writeln!(out, "                    {term}\n                }}\n            }}").unwrap();
    }
    out.push_str("            _ => unreachable!(),\n        }\n    };\n    __L.pc = __pc;\n");
    for (idx, h) in info.hoisted.iter().enumerate() {
        if eliminated.contains(&h.name) {
            continue;
        }
        match &live_pcs[idx] {
            None => {
                if saved_type(&h.ty) == h.ty {
                    writeln!(out, "    __L.{0} = {0};", h.name).unwrap();
                } else {
                    writeln!(out, "    __L.{0} = danger_rt::Outcome({0});", h.name).unwrap();
                }
            }
            Some(pcs) => {
                let pat = pcs.iter().map(usize::to_string).collect::<Vec<_>>().join(" | ");
                if saved_type(&h.ty) == h.ty {
                    let empty = blank(&h.ty);
                    writeln!(out, "    __L.{0} = if matches!(__pc, {pat}) {{ {0} }} else {{ {empty} }};", h.name).unwrap();
                } else {
                    writeln!(out, "    __L.{0} = if matches!(__pc, {pat}) {{ danger_rt::Outcome({0}) }} else {{ Default::default() }};", h.name).unwrap();
                }
            }
        }
    }
    out.push_str("    __status\n}\n\n");
    Ok((out.replace("__dg_choose (", "__o.choose_range ("), stops, eliminated))
}

/// For each hoisted local (indexed into `hoisted`), returns the sorted list of boundary block IDs
/// where that local may be live on entry. Sound and conservative: any identifier occurrence outside
/// the LHS of a top-level unconditional assignment is treated as a read.
fn boundary_liveness(blocks: &[Block], hoisted: &[Hoisted]) -> Vec<Vec<usize>> {
    use std::collections::BTreeMap;
    if hoisted.is_empty() || blocks.is_empty() {
        return vec![Vec::new(); hoisted.len()];
    }
    let name_to_idx: BTreeMap<&str, usize> = hoisted.iter().enumerate().map(|(i, h)| (h.name.as_str(), i)).collect();
    let mut use_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); blocks.len()];
    let mut def_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); blocks.len()];

    let mark_all_used = |use_set: &mut BTreeSet<usize>, def_set: &BTreeSet<usize>| {
        for idx in 0..hoisted.len() {
            if !def_set.contains(&idx) {
                use_set.insert(idx);
            }
        }
    };

    let read = |tokens: &[Token], use_set: &mut BTreeSet<usize>, def_set: &BTreeSet<usize>| {
        let named = tokens.iter().flat_map(Token::names).filter_map(|name| name_to_idx.get(name));
        use_set.extend(named.filter(|idx| !def_set.contains(idx)));
    };

    let add_reads = |text: &str, use_set: &mut BTreeSet<usize>, def_set: &BTreeSet<usize>| {
        if text.trim().is_empty() {
            return;
        }
        let Ok(tokens) = crate::lexer::lex(text) else {
            mark_all_used(use_set, def_set);
            return;
        };
        read(&tokens, use_set, def_set);
    };

    let process_stmts = |text: &str, allow_def: bool, protected: &BTreeSet<String>, use_set: &mut BTreeSet<usize>, def_set: &mut BTreeSet<usize>| {
        if text.trim().is_empty() {
            return;
        }
        let Ok(tokens) = crate::lexer::lex(text) else {
            mark_all_used(use_set, def_set);
            return;
        };
        // Split at top-level `;` so sequential statements in one string are analyzed in order.
        let mut start = 0usize;
        let mut depth = 0i32;
        for i in 0..=tokens.len() {
            let at_end = i == tokens.len();
            let is_semi = !at_end && depth == 0 && tokens[i].is(";");
            if !at_end && !is_semi {
                match tokens[i].text.as_str() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    _ => {}
                }
                continue;
            }
            let st = &tokens[start..i];
            start = i + 1;
            if st.is_empty() {
                continue;
            }
            let is_plain_assign = allow_def
                && st.len() >= 3
                && st[0].is_ident()
                && st[1].is("=")
                && !protected.contains(&st[0].text)
                && !st[2..].iter().any(|t| t.is("break") || t.is("return"));
            if is_plain_assign {
                if let Some(&lhs_idx) = name_to_idx.get(st[0].text.as_str()) {
                    read(&st[2..], use_set, def_set);
                    def_set.insert(lhs_idx);
                    continue;
                }
            }
            read(st, use_set, def_set);
        }
    };

    for (id, b) in blocks.iter().enumerate() {
        let mut protected = BTreeSet::new();
        for g in &b.guards {
            protected.insert(g.name.clone());
        }
        if let Ok(ptoks) = crate::lexer::lex(&b.prologue) {
            for t in ptoks {
                if t.is_ident() {
                    protected.insert(t.text);
                }
            }
        }
        let (use_set, def_set) = (&mut use_sets[id], &mut def_sets[id]);
        add_reads(&b.prologue, use_set, def_set);
        for g in &b.guards {
            if let Some(at) = &g.index {
                add_reads(at, use_set, def_set);
            }
            if let Hold::Torn(copy, before) = &g.hold {
                add_reads(copy, use_set, def_set);
                add_reads(before, use_set, def_set);
            }
        }
        let head_can_break = b.head.contains("break 'run");
        process_stmts(&b.head, !head_can_break, &protected, use_set, def_set);
        for line in &b.code {
            process_stmts(line, true, &protected, use_set, def_set);
        }
        if let Term::Branch(cond, _, _) = &b.term {
            add_reads(cond, use_set, def_set);
        }
    }

    let mut live_in: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); blocks.len()];
    loop {
        let mut changed = false;
        for id in (0..blocks.len()).rev() {
            let mut live_out = BTreeSet::new();
            match &blocks[id].term {
                Term::Goto(t) => live_out.extend(&live_in[*t]),
                Term::Branch(_, t, e) => {
                    live_out.extend(&live_in[*t]);
                    live_out.extend(&live_in[*e]);
                }
                Term::Done | Term::Open => {}
            }
            let mut next_in = use_sets[id].clone();
            for &v in &live_out {
                if !def_sets[id].contains(&v) {
                    next_in.insert(v);
                }
            }
            if next_in != live_in[id] {
                live_in[id] = next_in;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut result = vec![Vec::new(); hoisted.len()];
    for (id, b) in blocks.iter().enumerate() {
        if b.boundary {
            for &idx in &live_in[id] {
                result[idx].push(id);
            }
        }
    }
    result
}

fn empty_value(ty: &str) -> String {
    if saved_type(ty) == ty {
        blank(ty)
    } else {
        "Err(Default::default())".into()
    }
}

/// A value of the type before the program gives it one. Rust has no `Default` for a long array.
fn blank(ty: &str) -> String {
    let ty = ty.trim();
    let within = |open: char, close: char| ty.strip_prefix(open).and_then(|rest| rest.strip_suffix(close));
    if let Some((element, _)) = within('[', ']').and_then(|inner| inner.rsplit_once(';')) {
        return format!("std::array::from_fn(|_| {})", blank(element));
    }
    match within('(', ')').filter(|_| ty.contains('[')) {
        Some(inner) => format!("({},)", top_level(inner).into_iter().map(blank).collect::<Vec<_>>().join(", ")),
        None => "Default::default()".into(),
    }
}

/// The parts between the commas outside of any brackets.
fn top_level(list: &str) -> Vec<&str> {
    let (mut depth, mut from, mut parts) = (0, 0, Vec::new());
    for (at, c) in list.char_indices() {
        match c {
            '(' | '[' | '<' | '{' => depth += 1,
            ')' | ']' | '>' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&list[from..at]);
                from = at + 1;
            }
            _ => {}
        }
    }
    parts.push(&list[from..]);
    parts.retain(|part| !part.trim().is_empty());
    parts
}

/// How a hoisted local is kept between steps: a `Result` has no default, so it is kept in an
/// `Outcome`.
fn saved_type(ty: &str) -> String {
    match ty.strip_prefix("Result").and_then(|rest| rest.trim_start().strip_prefix('<')) {
        Some(rest) => format!("danger_rt::Outcome<{rest}"),
        None => ty.to_string(),
    }
}

fn escape_str(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"")
}

fn index_of(place: &Place) -> String {
    place.index.as_ref().map_or("0".to_string(), |i| format!("({}) as usize", render(i)))
}

fn place_model(place: &Place) -> String {
    match &place.index {
        Some(index) => format!("__g.{}[({}) as usize]", place.name, render(index)),
        None => format!("__g.{}", place.name),
    }
}

impl Lowerer<'_> {
    fn new_block(&mut self, line: u32, describe: String, boundary: bool) -> usize {
        let prologue = self.prologues.join(" ");
        self.blocks.push(Block {
            line,
            prologue,
            describe,
            boundary,
            head: String::new(),
            label: None,
            locks: false,
            broken: self.broken > 0,
            origin: None,
            retry: self.retry.clone(),
            guards: self.guards.clone(),
            code: Vec::new(),
            term: Term::Open,
        });
        self.blocks.len() - 1
    }

    fn plain(&mut self, line: u32) -> usize {
        self.new_block(line, String::new(), false)
    }

    fn goto(&mut self, from: usize, to: usize) {
        if matches!(self.blocks[from].term, Term::Open) {
            self.blocks[from].term = Term::Goto(to);
        }
    }

    fn boundary(&mut self, cur: usize, s: &Stmt, head: String) -> usize {
        let (describe, origin) = crate::audit::breaks::split_origin(&s.source);
        let b = self.new_block(s.line, describe.to_owned(), true);
        self.blocks[b].head = head;
        self.blocks[b].origin = origin;
        self.goto(cur, b);
        b
    }

    fn tracked(&self) -> bool {
        self.symbols.weak_orderings()
    }

    fn havoc(&self, place: &Place) -> bool {
        self.symbols.havoc.contains(&place.name)
    }

    /// Records an access with the happens-before tracker, and reports a race on a weak access.
    fn access(&self, place: &Place, op: &str, reads: bool, writes: bool, order: Ordering) -> String {
        if !self.tracked() || self.havoc(place) {
            return String::new();
        }
        let source = escape_str(&format!("{op} {}{}", place.name, place.index.as_ref().map_or(String::new(), |i| format!("[{}]", render(i)))));
        format!(
            "if let Some(__other) = __g.__hb.access(__me, loc::{}({}), danger_rt::hb::Access {{ reads: {reads}, writes: {writes}, weak: {}, acquire: {}, release: {} }}) {{ danger_rt::hb::report(format!(\"`{source}` by {{}} races with an access by {{}}, and one of the two is weaker than seqcst\", <__TheModel as danger_rt::Model>::process_name(__me), <__TheModel as danger_rt::Model>::process_name(__other))); }} ",
            place.name,
            index_of(place),
            order != Ordering::SeqCst,
            order.acquires(),
            order.releases()
        )
    }

    /// Notes a value written to a havoc location, which its later loads may return.
    fn written(&self, place: &Place, value: &str) -> String {
        if !self.havoc(place) {
            return String::new();
        }
        match place.index {
            Some(_) => format!("__havoc_init_{0}(__g); __g.{0}__written[{1}].insert({value}); ", place.name, index_of(place)),
            None => format!("__g.{}__written.insert({value}); ", place.name),
        }
    }

    /// The value a plain load returns: the latest write, or on a havoc location any value ever
    /// written there.
    fn loaded(&self, place: &Place) -> String {
        if !self.havoc(place) {
            return place_model(place);
        }
        let set = match place.index {
            Some(_) => format!("{{ __havoc_init_{0}(__g); &__g.{0}__written[{1}] }}", place.name, index_of(place)),
            None => format!("&__g.{}__written", place.name),
        };
        format!("{{ let __values: Vec<_> = ({set}).iter().copied().collect(); __values[__o.choose(__values.len())] }}")
    }

    fn op_expr(&self, op: &Op) -> String {
        match op {
            Op::Load { place, order, .. } => {
                format!("{{ {}{} }}", self.access(place, "load", true, false, *order), self.loaded(place))
            }
            Op::Store { place, order, value, .. } => format!(
                "{{ let __value = {}; {}{}{} = __value; }}",
                render(value),
                self.access(place, "store", false, true, *order),
                self.written(place, "__value"),
                place_model(place)
            ),
            Op::Swap { place, order, value, .. } => format!(
                "{{ let __value = {}; {}{}std::mem::replace(&mut {}, __value) }}",
                render(value),
                self.access(place, "swap", true, true, *order),
                self.written(place, "__value"),
                place_model(place)
            ),
            Op::Fetch { place, order, kind, value, .. } => format!(
                "{{ let __value = {}; {}let __previous = {}; let __next = {}; {}{} = __next; __previous }}",
                render(value),
                self.access(place, "fetch", true, true, *order),
                place_model(place),
                kind.update(),
                self.written(place, "__next"),
                place_model(place)
            ),
            Op::Cas { place, success, failure, weak, old, new, .. } => {
                let spurious = if *weak { "__o.choose(2) == 1 && { __o.spurious = true; true }" } else { "false" };
                format!(
                    "{{ let __old = {}; let __new = {}; let __seen = {}; if __seen == __old && !({spurious}) {{ {}{}{} = __new; Ok(__old) }} else {{ {}Err(__seen) }} }}",
                    render(old),
                    render(new),
                    place_model(place),
                    self.access(place, "cas", true, true, *success),
                    self.written(place, "__new"),
                    place_model(place),
                    self.access(place, "cas", true, false, *failure),
                )
            }
            Op::Fence(_) => "()".to_string(),
            Op::Choose(range) => format!("__o.choose_range({})", render(range)),
        }
    }

    /// Tells an audit what a process read, for a claim to be held against.
    fn saw(&self, line: u32, what: &str, target: &str, value: &str) -> String {
        if !self.audit || target.starts_with("__danger_") {
            return String::new();
        }
        let site = format!("{line} {what} {target}").bytes().fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3));
        format!(" danger_rt::audit::saw({site}, \"line {line} {}\", {value});", escape_str(what))
    }

    /// Tells an audit where an operation works, whether or not it can go on.
    fn touch(&self, line: u32, op: &Op) -> String {
        let Some(place) = op.place().filter(|p| self.audit && self.broken == 0 && !self.havoc(p)) else { return String::new() };
        let writes = match op {
            Op::Load { .. } => "false".to_string(),
            Op::Cas { old, .. } => format!("{} == ({})", place_model(place), render(old)),
            _ => "true".to_string(),
        };
        let site = crate::audit::breaks::site(&self.proc.name, line, op);
        format!("danger_rt::audit::touch(loc::{}({}), {writes}, {site}); ", place.name, index_of(place))
    }

    fn head_for(&self, line: u32, op: &Op, target: Option<&str>) -> String {
        format!("{}{}", self.touch(line, op), self.head_of(line, op, target))
    }

    fn head_of(&self, line: u32, op: &Op, target: Option<&str>) -> String {
        let read = |target: &str, value: &str| match op.place() {
            Some(place) => self.saw(line, &format!("reads `{}`", place.name), target, value),
            None => String::new(),
        };
        match (op, target) {
            (Op::Load { place, order, until: Some((name, cond)), .. }, target) => {
                let assign = target.map(|t| format!("{t} = __seen;")).unwrap_or_default();
                let access = self.access(place, "load", true, false, *order);
                let first_failure = if access.is_empty() {
                    String::new()
                } else {
                    format!("if !__L.__waited {{ {access}__L.__waited = true; break 'run __Status::Ran; }} ")
                };
                let waited = if access.is_empty() { "" } else { "__L.__waited = false; " };
                format!(
                    "let __seen = {}; if !{{ let {name} = __seen; {} }} {{ {first_failure}break 'run __Status::Blocked; }} {waited}{access}{assign}{}",
                    self.loaded(place),
                    render(cond),
                    read(target.unwrap_or_default(), "&__seen"),
                )
            }
            (_, Some(name)) => format!("{name} = {};{}", self.op_expr(op), read(name, &format!("&{name}"))),
            (_, None) => format!("let _ = {};", self.op_expr(op)),
        }
    }

    fn message_type(&self) -> String {
        gen::message_type(self.proc)
    }

    /// Takes a message into `target`, an `Option<(sender, __Message)>`: `None` is the timeout.
    /// Without a timeout arm the process is disabled until a message is eligible.
    fn receive_head(&self, line: u32, defers: &[Tokens], timeout: bool, target: &str) -> String {
        let deferred: String = defers.iter().map(|d| format!("{} => false, ", render(d))).collect();
        let wanted = format!(
            "|__m: &__Message| -> bool {{ match <{} as __Envelope>::peek(__m).clone() {{ {deferred}_ => true }} }}",
            self.message_type()
        );
        let block = if timeout {
            String::new()
        } else {
            format!("if !__net.has_eligible(__me, {wanted}) {{ break 'run __Status::Blocked; }} ")
        };
        let saw = self.saw(line, "receives", "", "__m");
        let saw = if saw.is_empty() { saw } else { format!(" if let Some((_, __m)) = &{target} {{{saw} }}") };
        let remember = if self.remembers.1 {
            format!(" if let Some((__from, __m)) = &{target} {{ if __remembers_received(__m) {{ __net.note_received(__me, *__from, __m); }} }}")
        } else {
            String::new()
        };
        format!("{block}{target} = __net.receive(__me, {wanted}, {timeout}, __o);{remember}{saw}")
    }

    fn arm_head(&self, arm: &ReceiveArm) -> String {
        let from = arm.from.as_ref().map(|f| gen::from_binding(self.proc, f)).unwrap_or_default();
        let guard = match &arm.guard {
            Some(g) => format!(" if {{ {from} {} }}", render(g)),
            None => String::new(),
        };
        format!("{}{guard}", render(&arm.pattern))
    }

    fn unhandled(&self) -> String {
        format!("__other => panic!(\"{} received a message no arm handles: {{:?}}\", __other),", self.proc.name)
    }

    /// Releases a lock, as its own later transition under `--fine`, or when liveness is checked and
    /// this step took the lock: folding the release into the step that took it hides the state
    /// where the lock is held, which can make a weakly fair lasso look unfair
    /// (`proofs/src/Lassos.antt`, `weak_fairness_does_not_carry_over`). An `unfair` process may
    /// stop with any lock held.
    fn unlock(&self, held: &Guard) -> String {
        let index = self.lock_number(&held.lock, held.index.as_deref());
        let taken_here = match index.parse::<usize>() {
            _ if self.proc.unfair => "true".to_string(),
            Ok(0..64) => format!("__step_acquired & (1u64 << {index}) != 0"),
            Ok(_) => "true".to_string(),
            Err(_) => format!("({index} >= 64 || __step_acquired & (1u64 << ({index} % 64)) != 0)"),
        };
        let forget = held.index.as_ref().map(|at| format!(" {at} = 0;")).unwrap_or_default();
        match &held.hold {
            Hold::Owned => {}
            Hold::Ignored | Hold::Forever => return forget,
            Hold::Torn(copy, before) => {
                let at = held.index.as_ref().map(|i| format!("[{i}]")).unwrap_or_default();
                return format!(
                    "if {copy} != {before} {{ __g.{}{at} = {copy}.clone(); }} {copy} = Default::default(); {before} = Default::default();{forget}",
                    held.lock
                );
            }
        }
        // The environment's step is whole: it may stop between steps, never holding a lock.
        if self.proc.environment {
            return format!("__unlock(__g, {index}, __me);{forget}");
        }
        format!(
            "if danger_rt::fine() || (danger_rt::splits_locks() && {taken_here}) {{ __L.__pending.push(danger_rt::Pending::Unlock({index})); }} else {{ __unlock(__g, {index}, __me); }}{forget}"
        )
    }

    fn lock_number(&self, lock: &str, element: Option<&str>) -> String {
        let position = self.symbols.mutexes.keys().position(|m| m == lock).expect("sema checked the lock");
        match element {
            Some(at) => format!("({position} + {} * {at})", self.symbols.mutexes.len()),
            None => position.to_string(),
        }
    }

    /// Unlocks, innermost first, every lock held beyond the first `keep`.
    fn unlock_beyond(&mut self, cur: usize, keep: usize) {
        let held: Vec<Guard> = self.guards[keep..].iter().rev().cloned().collect();
        for lock in held {
            let code = self.unlock(&lock);
            self.blocks[cur].code.push(code);
        }
    }

    /// Resets every operation temporary that `code` reads, except `assigned`, so a dead temporary
    /// does not keep states apart.
    fn reset_temporaries(&self, code: &str, assigned: Option<&str>) -> String {
        let mut resets = String::new();
        let temporary = |name: &str| name.starts_with("__dg_op_") || name.starts_with("__dg_try_");
        for h in self.hoisted.iter().filter(|h| temporary(&h.name) && Some(h.name.as_str()) != assigned) {
            let mentioned = code.match_indices(h.name.as_str()).any(|(at, _)| {
                let after = &code[at + h.name.len()..];
                let asks = h.name.starts_with("__dg_try_") && after.starts_with(" . is_");
                !asks && !after.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_')
            });
            if mentioned {
                write!(resets, "{} = {}; ", h.name, empty_value(&h.ty)).unwrap();
            }
        }
        resets
    }

    /// Resets the locals that are declared inside `s`, for where that has ended.
    fn forget(&self, s: &Stmt) -> String {
        let names = crate::scopes::inside(s);
        let mut resets = String::new();
        let own = |h: &&Hoisted| {
            let name = h.name.strip_prefix("__end_").unwrap_or(&h.name);
            self.forgettable.contains(name) && names.contains(name)
        };
        for h in self.hoisted.iter().filter(own) {
            write!(resets, "{} = {}; ", h.name, empty_value(&h.ty)).unwrap();
        }
        resets
    }

    /// Forgets the locals that are declared inside `s` in each of the blocks that follow it.
    fn ends(&mut self, s: &Stmt, blocks: &[usize]) {
        let forget = self.forget(s);
        if !forget.is_empty() {
            blocks.iter().for_each(|&b| self.blocks[b].code.push(forget.clone()));
        }
    }

    /// Whether `s` is a pure local statement that can be deferred into an immediately following
    /// non-blocking atomic operation's boundary block. Returns `Some(true)` if `s` contains a
    /// `choose(..)`, `Some(false)` if it is a pure local binding/assignment without `choose(..)`.
    fn deferrable_local(&self, s: &Stmt) -> Option<bool> {
        if self.audit || s.is_interleaving_point() || s.needs_lowering() {
            return None;
        }
        let proc_index = self.proc.index.as_ref().map(|(v, ..)| v.as_str());
        let ok_name = |name: &str| proc_index != Some(name) && !self.claimed.contains(name);
        let safe_expr = |tokens: &[Token]| !tokens.iter().any(|t| t.is("assert") || t.is("panic"));
        match &s.kind {
            StmtKind::Let { name, aux: false, rhs: Rhs::Op(Op::Choose(range)), .. } if ok_name(name) && safe_expr(range) => Some(true),
            StmtKind::Assign { name, op: Op::Choose(range) } if ok_name(name) && safe_expr(range) => Some(true),
            StmtKind::Let { name, aux: false, rhs: Rhs::Expr(tokens), .. } if ok_name(name) && safe_expr(tokens) => {
                Some(tokens.iter().any(|t| t.is("__dg_choose")))
            }
            StmtKind::Rust(tokens)
                if tokens.len() >= 3
                    && tokens[0].is_ident()
                    && tokens[1].is("=")
                    && ok_name(&tokens[0].text)
                    && safe_expr(&tokens[2..])
                    && self.hoisted.iter().any(|h| !h.aux && h.name == tokens[0].text) =>
            {
                Some(tokens[2..].iter().any(|t| t.is("__dg_choose")))
            }
            _ => None,
        }
    }

    fn is_nonblocking_op_boundary(s: &Stmt) -> bool {
        match &s.kind {
            StmtKind::Let { rhs: Rhs::Op(op), .. } | StmtKind::Assign { op, .. } | StmtKind::OpStmt(op) => {
                op.is_interleaving_point() && !matches!(op, Op::Load { until: Some(_), .. })
            }
            _ => false,
        }
    }

    /// Lowers `stmts` from block `cur` on, and returns the block that they end in.
    fn lower(&mut self, stmts: &[Stmt], mut cur: usize) -> Result<usize> {
        let mut i = 0;
        while i < stmts.len() {
            // Pull a contiguous run of pure local statements containing `choose(..)` into an
            // immediately following non-blocking atomic operation's boundary block so the chosen
            // value is consumed in the same step instead of multiplying state at the boundary.
            if !self.audit && self.deferrable_local(&stmts[i]).is_some() {
                let mut j = i;
                let mut any_choose = false;
                while j < stmts.len() {
                    if let Some(has_choose) = self.deferrable_local(&stmts[j]) {
                        any_choose |= has_choose;
                        j += 1;
                    } else {
                        break;
                    }
                }
                if any_choose && j < stmts.len() && Self::is_nonblocking_op_boundary(&stmts[j]) {
                    let mut prefix = String::new();
                    for d in &stmts[i..j] {
                        let code = self.structured(d, true);
                        let assigned = match &d.kind {
                            StmtKind::Let { name, .. } => Some(name.as_str()),
                            StmtKind::Assign { name, .. } => Some(name.as_str()),
                            StmtKind::Rust(tokens) if tokens.get(1).is_some_and(|t| t.is("=")) => Some(tokens[0].text.as_str()),
                            _ => None,
                        };
                        let resets = self.reset_temporaries(&code, assigned);
                        write!(prefix, "{code} {resets}").unwrap();
                    }
                    let op_stmt = &stmts[j];
                    let (target, op) = match &op_stmt.kind {
                        StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => (Some(name.as_str()), op),
                        StmtKind::OpStmt(op) => (None, op),
                        _ => unreachable!(),
                    };
                    let head = format!("{prefix}{}", self.head_for(op_stmt.line, op, target));
                    cur = self.boundary(cur, op_stmt, head);
                    let resets = self.reset_temporaries(&self.op_expr(op), target);
                    self.blocks[cur].code.push(resets);
                    i = j + 1;
                    continue;
                }
            }
            let s = &stmts[i];
            i += 1;
            if !(s.is_interleaving_point() || s.needs_lowering()) {
                let code = self.structured(s, true);
                let assigned = match &s.kind {
                    StmtKind::Let { name, .. } => Some(name.as_str()),
                    StmtKind::Rust(tokens) if tokens.get(1).is_some_and(|t| t.is("=")) => Some(tokens[0].text.as_str()),
                    _ => None,
                };
                let resets = self.reset_temporaries(&code, assigned);
                self.blocks[cur].code.push(code);
                self.blocks[cur].code.push(resets);
                continue;
            }
            match &s.kind {
                StmtKind::Let { name, rhs: Rhs::Op(op), .. } | StmtKind::Assign { name, op } => {
                    let head = self.head_for(s.line, op, Some(name));
                    cur = self.boundary(cur, s, head);
                    let resets = self.reset_temporaries(&self.op_expr(op), Some(name));
                    self.blocks[cur].code.push(resets);
                }
                StmtKind::OpStmt(op) => {
                    let head = self.head_for(s.line, op, None);
                    cur = self.boundary(cur, s, head);
                    let resets = self.reset_temporaries(&self.op_expr(op), None);
                    self.blocks[cur].code.push(resets);
                }
                StmtKind::Pause => cur = self.boundary(cur, s, String::new()),
                StmtKind::Label(name) => {
                    cur = self.boundary(cur, s, String::new());
                    self.blocks[cur].label = Some(name.clone());
                }
                StmtKind::Lock { guard, lock, index, until, body } => {
                    let element = index.as_ref().map(|i| render(i));
                    let at = element.as_ref().map(|i| format!("[{i}]")).unwrap_or_default();
                    let (hold, until) = holds(until.as_deref());
                    let held = Guard { name: guard.clone(), lock: lock.clone(), index: element.clone(), hold: hold.clone() };
                    let condition = match until {
                        Some(cond) => format!("if !{{ let {guard} = &__g.{lock}{at}; {} }} {{ break 'run __Status::Blocked; }} ", render(cond)),
                        None => String::new(),
                    };
                    let hb = if self.tracked() { format!(" __g.__hb.lock(__me, loc::{lock}({}));", element.as_deref().unwrap_or("0")) } else { String::new() };
                    let number = self.lock_number(lock, element.as_deref());
                    let noted = match number.parse::<usize>() {
                        Ok(0..64) => format!(" __step_acquired |= 1u64 << {number};"),
                        Ok(_) => String::new(),
                        Err(_) => format!(" if {number} < 64 {{ __step_acquired |= 1u64 << {number}; }}"),
                    };
                    let first = self.blocks.len();
                    let free = matches!(hold, Hold::Ignored | Hold::Torn(..));
                    let head = if free { condition } else { format!(
                        "if __g.{lock}__owner{at}.is_some() {{ break 'run __Status::BlockedOnLock; }} {condition}__g.{lock}__owner{at} = Some(__me);{hb}{noted}"
                    ) };
                    let looks: String = crate::audit::breaks::looked_at(guard, body)
                        .iter()
                        .map(|field| {
                            let (dot, of) = if field.is_empty() { ("", String::new()) } else { (".", format!("{lock}.{field}")) };
                            self.saw(s.line, &format!("finds `{}`", if of.is_empty() { lock } else { &of }), "", &format!("&__g.{lock}{at}{dot}{field}"))
                        })
                        .collect();
                    let head = format!("{head}{looks}");
                    let acquired = if let Hold::Torn(copy, before) = &hold {
                        let read = self.boundary(cur, s, format!("{head} {copy} = __g.{lock}{at}.clone();"));
                        self.guards.push(held.clone());
                        self.boundary(read, s, format!("{before} = {copy}.clone();"))
                    } else {
                        self.guards.push(held.clone());
                        self.boundary(cur, s, head)
                    };
                    self.blocks[first..].iter_mut().for_each(|b| b.locks = true);
                    let last = self.lower(body, acquired)?;
                    self.guards.pop();
                    let unlock = self.unlock(&held);
                    self.blocks[last].code.push(unlock);
                    self.ends(s, &[last]);
                    cur = last;
                }
                StmtKind::If { cond, then, otherwise } => {
                    let (t, e, join) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.blocks[cur].term = Term::Branch(render(cond), t, e);
                    let resets = self.reset_temporaries(&render(cond), None);
                    self.blocks[t].code.push(resets.clone());
                    self.blocks[e].code.push(resets);
                    let broken = usize::from(crate::audit::breaks::asks(cond));
                    self.broken += broken;
                    let t_end = self.lower(then, t)?;
                    self.broken -= broken;
                    self.goto(t_end, join);
                    let e_end = self.lower(otherwise.as_deref().unwrap_or(&[]), e)?;
                    self.goto(e_end, join);
                    if broken == 0 {
                        self.ends(s, &[join]);
                    }
                    cur = join;
                }
                StmtKind::While { .. } | StmtKind::Loop { .. } if self.audit && self.retry.is_none() && crate::audit::breaks::retries(s).is_some() => {
                    let sets = crate::audit::breaks::retries(s).expect("the guard asked");
                    let after = self.plain(s.line);
                    self.retry = Some(Retry { number: self.blocks.len(), sets });
                    let end = self.lower(std::slice::from_ref(s), cur)?;
                    self.retry = None;
                    self.goto(end, after);
                    cur = after;
                }
                StmtKind::While { cond, body } => {
                    let (head, inside, exit) = (self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.ends(s, &[head, exit]);
                    self.blocks[head].term = Term::Branch(render(cond), inside, exit);
                    self.loops.push(Loop { exit, again: head, locks_outside: self.guards.len(), matches_outside: self.matches.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::Loop { body } => {
                    let (head, exit) = (self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    self.ends(s, &[head, exit]);
                    self.loops.push(Loop { exit, again: head, locks_outside: self.guards.len(), matches_outside: self.matches.len() });
                    let end = self.lower(body, head)?;
                    self.loops.pop();
                    self.goto(end, head);
                    cur = exit;
                }
                StmtKind::For { var, iter, body } => {
                    let split = top_level_range(iter)
                        .ok_or_else(|| Error::at(s.line, "a `for` loop containing an interleaving point must range over `lo..hi`"))?;
                    let var = crate::sema::for_var(var, s.line);
                    self.blocks[cur].code.push(format!(
                        "{var} = {}; __end_{var} = {};",
                        render(&iter[..split]),
                        render(&iter[split + 1..])
                    ));
                    let (head, inside, step, exit) =
                        (self.plain(s.line), self.plain(s.line), self.plain(s.line), self.plain(s.line));
                    self.goto(cur, head);
                    for child in body {
                        self.ends(child, &[step]);
                    }
                    self.ends(s, &[exit]);
                    self.blocks[head].term = Term::Branch(format!("{var} < __end_{var}"), inside, exit);
                    self.blocks[step].code.push(format!("{var} += 1;"));
                    self.blocks[step].term = Term::Goto(head);
                    self.loops.push(Loop { exit, again: step, locks_outside: self.guards.len(), matches_outside: self.matches.len() });
                    let end = self.lower(body, inside)?;
                    self.loops.pop();
                    self.goto(end, step);
                    cur = exit;
                }
                StmtKind::Receive { id, arms, defers, timeout } if s.receive_needs_arm_lowering() => {
                    let received = format!("__dg_received_{id}");
                    let arm = format!("__dg_arm_{id}");
                    let head = self.receive_head(s.line, defers, timeout.is_some(), &received);
                    cur = self.boundary(cur, s, head);
                    let message = self.message_type();
                    let heads: String = arms.iter().enumerate().map(|(k, a)| format!("{} => {k}, ", self.arm_head(a))).collect();
                    let pick = format!(
                        "{arm} = match {received}.clone() {{ Some((__from, __m)) => match <{message} as __Envelope>::unwrap(__m) {{ {heads}{} }}, None => {} }};",
                        self.unhandled(),
                        arms.len()
                    );
                    self.blocks[cur].code.push(pick);
                    let join = self.plain(s.line);
                    let mut test = cur;
                    for (k, a) in arms.iter().enumerate() {
                        let from = a.from.as_ref().map(|f| format!("let __from = {received}.as_ref().unwrap().0; {}", gen::from_binding(self.proc, f))).unwrap_or_default();
                        self.prologues.push(format!(
                            "let {} = <{message} as __Envelope>::unwrap({received}.clone().unwrap().1) else {{ unreachable!() }}; {from}",
                            render(&a.pattern)
                        ));
                        let body = self.plain(a.body.first().map_or(s.line, |b| b.line));
                        let end = self.lower(&a.body, body)?;
                        self.prologues.pop();
                        let next = self.plain(s.line);
                        self.blocks[test].term = Term::Branch(format!("{arm} == {k}"), body, next);
                        self.blocks[end].code.push(format!("{received} = None;"));
                        self.goto(end, join);
                        test = next;
                    }
                    match timeout {
                        Some(t) => {
                            let end = self.lower(&t.body, test)?;
                            self.goto(end, join);
                        }
                        None => self.goto(test, join),
                    }
                    self.ends(s, &[join]);
                    cur = join;
                }
                StmtKind::Receive { arms, defers, timeout, .. } => {
                    let head = format!("let __got: Option<(usize, __Message)>; {}", self.receive_head(s.line, defers, timeout.is_some(), "__got"));
                    cur = self.boundary(cur, s, head);
                    let handled: Vec<String> = arms
                        .iter()
                        .map(|a| {
                            let from = a.from.as_ref().map(|f| gen::from_binding(self.proc, f)).unwrap_or_default();
                            format!("{} => {{ {from} {} }}", self.arm_head(a), self.structured_block(&a.body, false))
                        })
                        .collect();
                    let on_timeout = match timeout {
                        Some(t) => self.structured_block(&t.body, false),
                        None => "unreachable!()".to_string(),
                    };
                    let dispatch = format!(
                        "match __got {{ Some((__from, __m)) => match <{} as __Envelope>::unwrap(__m) {{ {} {} }}, None => {on_timeout} }}",
                        self.message_type(),
                        handled.join(" "),
                        self.unhandled()
                    );
                    self.blocks[cur].code.push(dispatch);
                }
                StmtKind::Match { id, scrutinee, arms } => {
                    let (matched, arm) = (format!("__dg_match_{id}"), format!("__dg_arm_{id}"));
                    let ty = &self.hoisted.iter().find(|h| h.name == matched).expect("sema hoisted the matched value").ty;
                    let forget = format!("{matched} = {};", empty_value(ty));
                    let value = render(scrutinee);
                    let heads: String = arms.iter().enumerate().map(|(k, (head, _))| format!("{} => {k}, ", render(head))).collect();
                    let resets = self.reset_temporaries(&value, None);
                    self.blocks[cur].code.push(format!("{matched} = ({value}).clone(); {resets}"));
                    self.blocks[cur].code.push(format!("{arm} = match {matched}.clone() {{ {heads} }};"));
                    let join = self.plain(s.line);
                    let mut test = cur;
                    for (k, (head, body)) in arms.iter().enumerate() {
                        let (pattern, _) = arm_parts(head);
                        let binds = !binders(&pattern).is_empty();
                        if binds {
                            self.prologues.push(format!("let ({}) = {matched}.clone() else {{ unreachable!() }};", render(&pattern)));
                            self.matches.push(forget.clone());
                        }
                        let entry = self.plain(body.first().map_or(s.line, |b| b.line));
                        self.blocks[entry].code.push(format!("{arm} = 0;"));
                        if !binds {
                            self.blocks[entry].code.push(forget.clone());
                        }
                        let end = self.lower(body, entry)?;
                        if binds {
                            self.prologues.pop();
                            self.matches.pop();
                            self.blocks[end].code.push(forget.clone());
                        }
                        self.goto(end, join);
                        if k + 1 == arms.len() {
                            self.goto(test, entry);
                        } else {
                            let next = self.plain(s.line);
                            self.blocks[test].term = Term::Branch(format!("{arm} == {k}"), entry, next);
                            test = next;
                        }
                    }
                    if arms.is_empty() {
                        self.goto(cur, join);
                    }
                    self.ends(s, &[join]);
                    cur = join;
                }
                StmtKind::Block(body) => {
                    cur = self.lower(body, cur)?;
                    self.ends(s, &[cur]);
                }
                StmtKind::Break | StmtKind::Continue => {
                    let target = self.loops.last().expect("sema checks loop nesting");
                    let (to, keep) = (if matches!(s.kind, StmtKind::Break) { target.exit } else { target.again }, target.locks_outside);
                    let forget = self.matches[target.matches_outside..].join(" ");
                    self.unlock_beyond(cur, keep);
                    self.blocks[cur].code.push(forget);
                    if let Some(pause) = stmts.get(i).filter(|s| matches!(s.kind, StmtKind::Pause)) {
                        cur = self.boundary(cur, pause, String::new());
                        i += 1;
                    }
                    self.goto(cur, to);
                    cur = self.plain(s.line);
                }
                StmtKind::Return => {
                    let forget = self.matches.join(" ");
                    self.unlock_beyond(cur, 0);
                    self.blocks[cur].code.push(forget);
                    for s in &self.proc.body {
                        self.ends(s, &[cur]);
                    }
                    if matches!(self.blocks[cur].term, Term::Open) {
                        self.blocks[cur].term = Term::Done;
                    }
                    cur = self.plain(s.line);
                }
                _ => return Err(Error::at(s.line, "this statement may not contain an interleaving point (checker limit)")),
            }
        }
        Ok(cur)
    }

    fn aux_code(&self, tokens: &[Token], value: bool) -> String {
        let mut taken: Vec<&str> = Vec::new();
        let mut bound = String::new();
        for t in free_identifiers(tokens) {
            let name = t.text.as_str();
            if taken.contains(&name) {
                continue;
            }
            if self.symbols.auxes.contains_key(name) {
                write!(bound, "let mut {name} = std::mem::take(&mut __g.{name}); ").unwrap();
                taken.push(name);
            } else if let Some((_, is_array)) = self.symbols.atomics.get(name) {
                let reference = if *is_array { "&" } else { "" };
                write!(bound, "let {name} = {reference}__g.{name}; ").unwrap();
                taken.push(name);
            } else if self.symbols.mutexes.contains_key(name) {
                write!(bound, "let {name} = &__g.{name}; ").unwrap();
                taken.push(name);
            } else if self.proc.index.as_ref().is_none_or(|(index, ..)| index != name)
                && self.hoisted.iter().any(|h| !h.aux && h.name == name && !crate::gen::is_copy_prim(&h.ty))
            {
                // Aux code borrows a real local when it only reads it (`ns.len()`, `ns[i]`);
                // otherwise it clones so a move into aux state (`names = ns`) does not take the
                // value the program keeps (it is written back to the frame after the step).
                // The index and other words are numbers, which nothing moves; a copy of the index
                // would also seem to tell processes apart.
                if crate::array_ref::aux_can_borrow_local(tokens, name) {
                    write!(bound, "let {name} = &{name}; ").unwrap();
                } else {
                    write!(bound, "let {name} = {name}.clone(); ").unwrap();
                }
                taken.push(name);
            }
        }
        let restore: String = taken
            .iter()
            .filter(|n| self.symbols.auxes.contains_key(**n))
            .map(|n| format!("__g.{n} = {n}; "))
            .collect();
        if value {
            format!("{{ {bound}let __value = {{ {} }}; {restore}__value }}", render(tokens))
        } else {
            format!("{{ {bound}{{ {} }} {restore}}}", render(tokens))
        }
    }

    fn structured_block(&self, body: &[Stmt], tick: bool) -> String {
        let inner: Vec<String> = body.iter().map(|s| self.structured(s, false)).collect();
        let tick = if tick { "__o.tick(); " } else { "" };
        format!("{{ {tick}{} }}", inner.join(" "))
    }

    fn structured(&self, s: &Stmt, hoisted_level: bool) -> String {
        line_mark(s.line) + &self.structured_statement(s, hoisted_level)
    }

    fn structured_statement(&self, s: &Stmt, hoisted_level: bool) -> String {
        match &s.kind {
            StmtKind::Let { name, aux: true, rhs: Rhs::Expr(e), .. } => format!("{name} = {};", self.aux_code(e, true)),
            StmtKind::Let { name, ty, rhs, .. } => {
                let value = match rhs {
                    Rhs::Expr(e) => render(e),
                    Rhs::Op(op) => self.op_expr(op),
                };
                if hoisted_level {
                    format!("{name} = {value};")
                } else {
                    let ty = ty.as_ref().map(|t| format!(": {}", render(t))).unwrap_or_default();
                    format!("let mut {name}{ty} = {value};")
                }
            }
            StmtKind::Assign { name, op } => format!("{name} = {};", self.op_expr(op)),
            StmtKind::OpStmt(op) => format!("let _ = {};", self.op_expr(op)),
            StmtKind::Send { target, message, when } => format!(
                "{{ let (__to, __message) = __addressed({}, {}); {}{}{{ __deliver(__net, __to, __me, __message, __o); }} }}",
                gen::target(target, &self.symbols.procs),
                render(message),
                if self.remembers.0 { "if __remembers_sent(&__message) { __net.note_sent(__to, __me, &__message); } " } else { "" },
                match when {
                    crate::ast::Sending::Apart => "",
                    _ if self.proc.unfair => "if danger_rt::fine() || danger_rt::splits_locks() { __L.__pending.push(danger_rt::Pending::Send(__to, __message)); } else ",
                    _ => "if danger_rt::fine() { __L.__pending.push(danger_rt::Pending::Send(__to, __message)); } else ",
                }
            ),
            StmtKind::Start { proc, member } => format!(
                "{{ let __pid = {}; assert!(!__g.__started[__pid], \"{} was started twice\"); __g.__started[__pid] = true; }}",
                gen::start_target(proc, member),
                proc
            ),
            StmtKind::Aux(tokens) => self.aux_code(tokens, false),
            StmtKind::If { cond, then, otherwise } => {
                let mut text = format!("if {} {}", render(cond), self.structured_block(then, false));
                if let Some(o) = otherwise {
                    write!(text, " else {}", self.structured_block(o, false)).unwrap();
                }
                text
            }
            StmtKind::While { cond, body } => format!("while {} {}", render(cond), self.structured_block(body, true)),
            StmtKind::Loop { body } => format!("loop {}", self.structured_block(body, true)),
            StmtKind::For { var, iter, body } => format!("for {var} in {} {}", render(iter), self.structured_block(body, true)),
            StmtKind::Match { scrutinee, arms, .. } => {
                let arms: Vec<String> = arms
                    .iter()
                    .map(|(pattern, body)| format!("{} => {}", render(pattern), self.structured_block(body, false)))
                    .collect();
                format!("match {} {{ {} }}", render(scrutinee), arms.join(" "))
            }
            StmtKind::Block(body) => self.structured_block(body, false),
            StmtKind::Break => "break;".into(),
            StmtKind::Continue => "continue;".into(),
            StmtKind::Rust(tokens) => render(tokens),
            StmtKind::Return | StmtKind::Lock { .. } | StmtKind::Label(_) | StmtKind::Pause | StmtKind::Receive { .. } => {
                unreachable!("interleaving points and returns are always lowered")
            }
            StmtKind::Goto(_) => unreachable!("the parser resolves goto"),
        }
    }
}

/// What an audit wrote ahead of a lock's condition, and the condition.
fn holds(until: Option<&[Token]>) -> (Hold, Option<&[Token]>) {
    use crate::audit::breaks::{HELD, TORN, UNLOCKED};
    let Some([mark, number, condition @ ..]) = until else { return (Hold::Owned, until) };
    let hold = match mark.text.as_str() {
        UNLOCKED => Hold::Ignored,
        HELD => Hold::Forever,
        TORN => Hold::Torn(format!("__danger_copy_{}", number.text), format!("__danger_before_{}", number.text)),
        _ => return (Hold::Owned, until),
    };
    (hold, (!condition.is_empty()).then_some(condition))
}

fn top_level_range(iter: &[Token]) -> Option<usize> {
    let mut depth = 0i32;
    for (i, t) in iter.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            ".." if depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}


/// The step of the proc `restart` (src/parser/restarts.rs): the state the program starts in, with
/// the state of each spec that effects are bound to, every `aux` item and each kept `shared` item as
/// they were, and one restart more. A kept mutex keeps its value; no one holds it.
fn restart_step(program: &Program, restarts: &crate::ast::Restarts) -> String {
    let specs: Vec<String> = program.effects.iter().map(|e| e.spec.clone()).collect();
    let mut keep = String::new();
    for sh in &program.shared {
        if specs.contains(&sh.name) || restarts.keeps.contains(&sh.name) {
            write!(keep, "__fresh.g.{0} = s.g.{0}.clone(); ", sh.name).unwrap();
        }
    }
    for a in &program.auxes {
        write!(keep, "__fresh.g.{0} = s.g.{0}.clone(); ", a.name).unwrap();
    }
    format!(
        "        if pid == pid::base_restart() {{\n            if s.g.__dg_restarts >= ({}) as u64 {{ return __Status::Blocked; }}\n            let mut __fresh = <Self as danger_rt::Model>::init(); {keep}__fresh.g.__dg_restarts += 1; *s = __fresh;\n            return __Status::Ran;\n        }}\n",
        render(&restarts.count)
    )
}

fn model_impl(
    program: &Program,
    symbols: &Symbols,
    infos: &[ProcInfo],
    eliminated: &[BTreeSet<String>],
    constraints: &[Tokens],
    symmetry: &str,
    remembered: &Remembered,
) -> String {
    let has_mail = !symbols.message_types.is_empty();
    let has_pending = has_mail || !symbols.mutexes.is_empty();
    let mut out = String::from("pub struct __TheModel;\n\nimpl danger_rt::Model for __TheModel {\n    type State = __State;\n\n");
    out.push_str("    fn snapshots() -> Option<Box<dyn danger_rt::check::packed::Codec<__State>>> {\n        Some(Box::new(__Snapshots::default()))\n    }\n\n");
    out.push_str("    fn init() -> __State {\n        __State {\n            g: __Globals::new(),\n");
    for proc in &program.procs {
        let n = &proc.name;
        let index = match &proc.index {
            Some((var, _, _)) => format!("{var}: {} + k, ", gen::index_start(proc)),
            None => String::new(),
        };
        writeln!(out, "            {n}: (0..pid::count_{n}()).map(|k| __{n}Locals {{ {index}..Default::default() }}).collect(),").unwrap();
    }
    if has_mail {
        let open = if remembered.any(Seen::Sent) || remembered.any(Seen::Received) { "remembering" } else { "new" };
        write!(out, "            net: danger_rt::Net::{open}(pid::total()),\n        }}\n    }}\n\n").unwrap();
    } else {
        out.push_str("        }\n    }\n\n");
    }
    out.push_str("    fn processes(_: &__State) -> usize { pid::total() }\n\n");

    let dispatch = |body: &dyn Fn(&Proc) -> String| -> String {
        let mut text = String::new();
        for proc in &program.procs {
            writeln!(
                text,
                "        if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ let k = pid - pid::base_{0}(); {1} }}",
                proc.name,
                body(proc)
            )
            .unwrap();
        }
        text.push_str("        unreachable!(\"no process {pid}\")\n");
        text
    };
    out.push_str("    fn process_name(pid: usize) -> String {\n");
    out.push_str(&dispatch(&|p| match &p.index {
        Some(_) => format!("return format!(\"{}[{{}}]\", {} + k);", p.name, gen::index_start(p)),
        None => format!("return \"{}\".to_string();", p.name),
    }));
    out.push_str("    }\n\n    fn is_daemon(pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| format!("return {};", p.daemon)));
    out.push_str("    }\n\n    fn is_fair(pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| format!("return {};", !p.unfair)));
    out.push_str("    }\n\n    fn is_strong(pid: usize) -> bool {\n");
    for f in program.fairness.iter().filter(|f| f.strength == Fairness::Strong) {
        match &f.member {
            Some(member) => writeln!(out, "        if pid == pid::{}(({}) as usize).index() {{ return true; }}", f.proc, render(member)).unwrap(),
            None => writeln!(out, "        if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ return true; }}", f.proc).unwrap(),
        }
    }
    out.push_str("        false\n    }\n\n    fn is_done(s: &__State, pid: usize) -> bool {\n");
    out.push_str(&dispatch(&|p| {
        let unstarted = if p.dormant { "!s.g.__started[pid] || " } else { "" };
        if has_pending {
            format!("return {unstarted}(s.{0}[k].pc == __DONE && s.{0}[k].__pending.is_empty());", p.name)
        } else {
            format!("return {unstarted}(s.{0}[k].pc == __DONE);", p.name)
        }
    }));
    out.push_str("    }\n\n    fn location(s: &__State, pid: usize) -> String {\n");
    out.push_str(&dispatch(&|p| format!("return location_{0}(s.{0}[k].pc).to_string();", p.name)));
    out.push_str("    }\n\n    fn step(s: &mut __State, pid: usize, o: &mut danger_rt::Oracle) -> __Status {\n");
    if let Some(restarts) = &program.restarts {
        out.push_str(&restart_step(program, restarts));
    }
    if has_mail {
        out.push_str("        let __State { g, net, .. } = s;\n");
        out.push_str(&dispatch(&|p| format!("return step_{0}(&mut s.{0}[k], g, net, pid, o);", p.name)));
    } else {
        out.push_str("        let __State { g, .. } = s;\n");
        out.push_str(&dispatch(&|p| format!("return step_{0}(&mut s.{0}[k], g, pid, o);", p.name)));
    }
    out.push_str("    }\n\n");

    out.push_str("    fn describe(s: &__State) -> Vec<(String, String)> {\n        let mut d = Vec::new();\n");
    for sh in &program.shared {
        writeln!(out, "        d.push((\"{0}\".to_string(), format!(\"{{:?}}\", s.g.{0})));", sh.name).unwrap();
        if matches!(sh.kind, SharedKind::Mutex { len: Some(_), .. }) {
            writeln!(
                out,
                "        d.push((\"{0} held by\".to_string(), format!(\"[{{}}]\", s.g.{0}__owner.iter().map(|o| o.map_or(\"nobody\".to_string(), Self::process_name)).collect::<Vec<_>>().join(\", \"))));",
                sh.name
            )
            .unwrap();
        } else if matches!(sh.kind, SharedKind::Mutex { .. }) {
            writeln!(
                out,
                "        d.push((\"{0} held by\".to_string(), s.g.{0}__owner.map_or(\"nobody\".to_string(), Self::process_name)));",
                sh.name
            )
            .unwrap();
        }
    }
    for a in &program.auxes {
        writeln!(out, "        d.push((\"aux {0}\".to_string(), format!(\"{{:?}}\", s.g.{0})));", a.name).unwrap();
    }
    for ((proc, info), elim) in program.procs.iter().zip(infos).zip(eliminated) {
        let start = gen::index_start(proc);
        writeln!(out, "        for (k, l) in s.{}.iter().enumerate() {{", proc.name).unwrap();
        let prefix = match &proc.index {
            Some(_) => format!("format!(\"{}[{{}}]\", {start} + k)", proc.name),
            None => format!("\"{}\".to_string()", proc.name),
        };
        writeln!(out, "            let who = {prefix};").unwrap();
        writeln!(out, "            d.push((format!(\"{{who}}.pc\"), location_{}(l.pc).to_string()));", proc.name).unwrap();
        if has_pending {
            out.push_str("            if danger_rt::fine() { d.push((format!(\"{who} pending\"), format!(\"{:?}\", l.__pending))); }\n");
        }
        for h in &info.hoisted {
            if elim.contains(&h.name) || h.name.starts_with("__") || proc.index.as_ref().is_some_and(|(v, _, _)| *v == h.name) {
                continue;
            }
            let aux = if h.aux { "aux " } else { "" };
            writeln!(out, "            d.push((format!(\"{aux}{{who}}.{0}\"), format!(\"{{:?}}\", l.{0})));", h.name).unwrap();
        }
        out.push_str("        }\n");
    }
    if !symbols.message_types.is_empty() {
        out.push_str("        for p in 0..s.net.boxes.len() { d.push((format!(\"mailbox of {}\", Self::process_name(p)), format!(\"{:?}\", s.net.messages(p)))); }\n");
    }
    out.push_str("        d\n    }\n\n");

    let view = gen::state_view(program, symbols, "__s");
    out.push_str("    fn invariants() -> Vec<__Invariant<__State>> {\n        vec![\n");
    for inv in &program.invariants {
        writeln!(
            out,
            "            __Invariant {{ name: \"{}\".to_string(), holds: Box::new(|__s: &__State| {{ {view} {} }}) }},",
            inv.name,
            render(&inv.expr)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n\n");
    out.push_str(&antecedents_code(&program.invariants, &program.covers, &crate::vacuity::fixed_names(program), &view, "__State"));
    out.push_str("    fn constraints() -> Vec<__Invariant<__State>> {\n        vec![\n");
    for (k, c) in constraints.iter().enumerate() {
        writeln!(out, "            __Invariant {{ name: \"constraint {k}\".to_string(), holds: Box::new(|__s: &__State| {{ {view} {} }}) }},", render(c)).unwrap();
    }
    out.push_str("        ]\n    }\n\n    fn properties() -> Vec<__LeadsTo<__State>> {\n        let mut all = Vec::new();\n");
    out.push_str(&properties_code(&program.properties, &crate::vacuity::fixed_names(program), &view, "__State"));
    for m in &program.monitors {
        if m.states.iter().any(|s| s.hot) {
            writeln!(
                out,
                "        all.push(__LeadsTo {{ name: \"{0}\".to_string(), p: Box::new(|_: &__State| true), q: Box::new(|__s: &__State| !__s.g.{0}.hot()), within: None }});",
                m.name
            )
            .unwrap();
        }
    }
    out.push_str("        all\n    }\n\n    fn persistence() -> Vec<__Invariant<__State>> {\n        let mut all = Vec::new();\n");
    out.push_str(&persistence_code(&program.properties, &view, "__State"));
    if has_mail {
        out.push_str("        all\n    }\n\n    fn leaked(s: &__State) -> Option<String> {\n");
        out.push_str("        for (p, mailbox) in s.net.boxes.iter().enumerate() {\n            if let Some((_, m)) = mailbox.iter().find(|(_, m)| m.is_linear()) {\n                return Some(format!(\"{} holds the linear message {:?}, and no process can move to receive it\", Self::process_name(p), m));\n            }\n        }\n        None\n    }\n\n");
    } else {
        out.push_str("        all\n    }\n\n    fn leaked(_: &__State) -> Option<String> { None }\n\n");
    }
    out.push_str(symmetry);
    out.push_str("    fn stands_apart(invariant: &str, pid: usize) -> bool {\n        let process = Self::process_name(pid);\n        let process = process.split('[').next().unwrap_or_default();\n        match invariant {\n");
    for (claim, procs) in crate::cone::apart(program).into_iter().filter(|(_, procs)| !procs.is_empty()) {
        writeln!(out, "            {claim:?} => {procs:?}.contains(&process),").unwrap();
    }
    out.push_str("            _ => false,\n        }\n    }\n\n");
    if symbols.weak_orderings() {
        let decides = crate::covered::covers(program);
        writeln!(out, "    fn weak_orderings() -> bool {{ true }}\n\n    fn mir_decides() -> bool {{ {decides} }}\n").unwrap();
    }
    out.push_str("    fn refinements() -> Vec<Box<dyn __Refinement<__State>>> {\n        vec![\n");
    for t in &program.transitions {
        writeln!(
            out,
            "            Box::new(__Transition {{ name: \"{}\".to_string(), holds: Box::new(|__old: &__State, __s: &__State| {{ {view} let old = __View::of(__old); {} }}) }}),",
            t.name,
            render(&t.expr)
        )
        .unwrap();
    }
    for r in &program.refinements {
        writeln!(
            out,
            "            Box::new({1}::<__State, {0}> {{ name: \"{0}\".to_string(), map: refmap_{0}, init: refinit_{0}, next: refnext_{0} }}),",
            r.spec,
            if r.linearizable.is_empty() { "__RefinementOf" } else { "danger_rt::check::Linearization" }
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n}\n\n");
    out
}

/// `refines T from S { field: EXPR, .. }`: S's state mapped to T's, which must be T's first state
/// at the start, and on each step of S stay as it is or take a step of T. A function per spec, which
/// its spec model's `refinements()` returns.
fn spec_refinement_code(spec: &Spec, program: &Program) -> String {
    let n = &spec.name;
    let mut out = String::new();
    let mut boxed = Vec::new();
    for r in program.spec_refinements.iter().filter(|r| r.from.as_deref() == Some(n.as_str())) {
        let t = &r.spec;
        let view: String = spec
            .vars
            .iter()
            .map(|v| if gen::is_copy_prim(&render(&v.ty)) { format!("let {0} = __s.{0}; ", v.name) } else { format!("let {0} = &__s.{0}; ", v.name) })
            .collect();
        let fields: Vec<String> = r.fields.iter().map(|(f, e)| format!("{f}: ({}).clone()", render(e))).collect();
        writeln!(
            out,
            "#[allow(unused_variables, unused_parens, clippy::all)]\nfn __specmap_{n}_{t}(__s: &{n}) -> {t} {{ {view}{t} {{ {} }} }}\nfn __specinit_{n}_{t}(a: &{t}) -> bool {{ *a == {t}::init() }}\nfn __specnext_{n}_{t}(a: &{t}, b: &{t}) -> bool {{ a.successors().contains(b) }}",
            fields.join(", ")
        )
        .unwrap();
        boxed.push(format!(
            "Box::new(danger_rt::check::RefinementOf::<{n}, {t}> {{ name: \"{t}\".to_string(), map: __specmap_{n}_{t}, init: __specinit_{n}_{t}, next: __specnext_{n}_{t} }})"
        ));
    }
    writeln!(out, "fn __spec_refinements_{n}() -> Vec<Box<dyn __Refinement<{n}>>> {{ vec![{}] }}\n", boxed.join(", ")).unwrap();
    out
}

/// The name and the `for` loop around one property's instances.
fn instances(prop: &Property) -> (String, String, String) {
    match &prop.forall {
        Some((var, range)) => (format!("for {var} in {} {{", instance_range(range)), "}".to_string(), format!("format!(\"{}[{{}}]\", {var})", prop.name)),
        None => (String::new(), String::new(), format!("\"{}\".to_string()", prop.name)),
    }
}

/// A property's `for` loop iterates a proc set so that `{var}` can index the set's locals
/// Vec. A literal range like `0..3` leaves that variable open to usize inference; a
/// param-bounded range like `0..BACKENDS` fixes it at the param's own type, and the Vec
/// index then fails to compile. Cast both range ends to usize, which is a no-op where the
/// range was already of an index type.
fn instance_range(range: &[Token]) -> String {
    match top_level_range(range) {
        Some(i) if i > 0 && i + 1 < range.len() => {
            let (lo, hi) = (&range[..i], &range[i + 1..]);
            format!("({}) as usize..({}) as usize", render(lo), render(hi))
        }
        _ => render(range),
    }
}

fn properties_code(properties: &[Property], fixed: &std::collections::BTreeSet<String>, view: &str, state: &str) -> String {
    let mut out = String::new();
    for prop in properties {
        let (formula, within) = match &prop.formula {
            Temporal::Within { formula, steps } => (&**formula, format!("Some(usize::try_from({}).expect(\"a number of steps\"))", render(steps))),
            formula => (formula, "None".to_owned()),
        };
        let (p, q) = match formula {
            // A left side gated by a param or variant alone is off on purpose where the gate is false:
            // the property then holds at once, and is not reported as never triggered.
            Temporal::LeadsTo { p, q } => match crate::vacuity::fixed_gate(p, fixed) {
                Some((gate, rest)) => (format!("if {gate} {{ {rest} }} else {{ true }}"), format!("if {gate} {{ {} }} else {{ true }}", render(q))),
                None => (render(p), render(q)),
            },
            Temporal::AlwaysEventually { p } => ("true".to_string(), render(p)),
            Temporal::Eventually { p } => ("__is_initial(__s)".to_string(), render(p)),
            Temporal::EventuallyAlways { .. } | Temporal::Within { .. } => continue,
        };
        let (open, close, label) = instances(prop);
        writeln!(
            out,
            "        {open} all.push(__LeadsTo {{ name: {label}, p: Box::new(move |__s: &{state}| {{ {view} {p} }}), q: Box::new(move |__s: &{state}| {{ {view} {q} }}), within: {within} }}); {close}"
        )
        .unwrap();
    }
    out
}

fn persistence_code(properties: &[Property], view: &str, state: &str) -> String {
    let mut out = String::new();
    for prop in properties {
        let Temporal::EventuallyAlways { p } = &prop.formula else { continue };
        let (open, close, label) = instances(prop);
        writeln!(
            out,
            "        {open} all.push(__Invariant {{ name: {label}, holds: Box::new(move |__s: &{state}| {{ {view} {} }}) }}); {close}",
            render(p)
        )
        .unwrap();
    }
    out
}

/// A monitor: an aux state machine that `announce(e)` feeds. Its handlers run inside the announcing
/// step; a `hot` state is an obligation to leave, checked as `always eventually !hot`.
fn monitor_code(m: &Monitor) -> String {
    let n = &m.name;
    let names: Vec<&str> = m.states.iter().map(|s| s.name.as_str()).collect();
    let mut out = format!("#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]\npub enum __{n}State {{ {} }}\n\n", names.join(", "));
    out.push_str(&format!("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct __{n}Monitor {{\n    pub state: __{n}State,\n"));
    for v in &m.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n\n");
    let inits: String = m.vars.iter().map(|v| format!(" {}: {},", v.name, render(&v.init))).collect();
    writeln!(
        out,
        "impl Default for __{n}Monitor {{\n    fn default() -> Self {{ __{n}Monitor {{ state: __{n}State::{},{inits} }} }}\n}}\n",
        names[m.start]
    )
    .unwrap();
    let hot: Vec<String> = m.states.iter().filter(|s| s.hot).map(|s| format!("__{n}State::{}", s.name)).collect();
    let hot = if hot.is_empty() { "false".to_string() } else { format!("matches!(self.state, {})", hot.join(" | ")) };
    writeln!(out, "impl __{n}Monitor {{\n    pub fn hot(&self) -> bool {{ {hot} }}\n").unwrap();
    writeln!(
        out,
        "    pub fn observe(&mut self, __event: &dyn std::any::Any) {{\n        let Some(__event) = __event.downcast_ref::<{}>() else {{ return; }};\n        let __event = __event.clone();\n        let mut __goto: Option<__{n}State> = None;",
        render(&m.observes)
    )
    .unwrap();
    for v in &m.vars {
        writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
    }
    out.push_str("        match self.state {\n");
    for state in &m.states {
        let handlers: String = state
            .handlers
            .iter()
            .map(|h| {
                let guard = h.guard.as_ref().map(|g| format!(" if {}", render(g))).unwrap_or_default();
                format!("{}{guard} => {{ {} }} ", render(&h.pattern), render(&h.body))
            })
            .collect();
        writeln!(out, "            __{n}State::{} => match __event {{ {handlers}_ => {{}} }},", state.name).unwrap();
    }
    out.push_str("        }\n");
    for v in &m.vars {
        writeln!(out, "        self.{0} = {0};", v.name).unwrap();
    }
    out.push_str("        if let Some(next) = __goto { self.state = next; }\n    }\n}\n\n");
    out
}

/// A spec: its state struct, one successor function per action (each parameter ranges over its
/// domain, evaluated in the state before the step), and a model with one process per action, so
/// `danger check --spec NAME` explores it as TLC would and `fair` actions get their fairness.
fn spec_code(spec: &Spec, refinements: &[Refines], sources: &[&str], fixed: &std::collections::BTreeSet<String>, names: &types::Names) -> Result<String> {
    let n = &spec.name;
    let by_program = refinements.iter().any(|r| r.spec == spec.name);
    let refined = by_program || !sources.is_empty();
    let mut out = format!("#[derive(Clone, PartialEq, Eq, Hash, Debug)]\npub struct {n} {{\n");
    for v in &spec.vars {
        writeln!(out, "    pub {}: {},", v.name, render(&v.ty)).unwrap();
    }
    out.push_str("}\n\n");
    if spec.vars.iter().all(|v| row_type(&render(&v.ty), names)) {
        let puts: String = spec.vars.iter().map(|v| format!("self.{}.put(out); ", v.name)).collect();
        let takes: String = spec.vars.iter().map(|v| format!("{}: danger_rt::check::rows::Words::take(input)?, ", v.name)).collect();
        writeln!(
            out,
            "impl danger_rt::check::rows::Words for {n} {{\n    fn put(&self, out: &mut Vec<u64>) {{ use danger_rt::check::rows::Words; {puts}}}\n    fn take(input: &mut danger_rt::check::rows::Take<'_>) -> Option<Self> {{ Some({n} {{ {takes}}}) }}\n}}\n"
        )
        .unwrap();
    }
    let inits: Vec<String> = spec.vars.iter().map(|v| format!("{}: {}", v.name, render(&v.init))).collect();
    let rebuild: Vec<&str> = spec.vars.iter().map(|v| v.name.as_str()).collect();
    writeln!(out, "impl {n} {{\n    pub fn init() -> Self {{ {n} {{ {} }} }}\n", inits.join(", ")).unwrap();
    // A domain reads the state: a word by value (`n..=n`), anything else by reference, or as a copy
    // where a domain borrows it (`f(&v)`), as a guard does.
    let by_ref_of = |a: &Action| -> String {
        let read_by: Vec<Token> = a.params.iter().flat_map(|(_, d)| d.iter()).cloned().collect();
        spec.vars
            .iter()
            .map(|v| if gen::is_copy_prim(&render(&v.ty)) { format!("let {0} = self.{0}; ", v.name) } else if crate::array_ref::guard_can_borrow_var(&read_by, &v.name) { format!("let {0} = &self.{0}; ", v.name) } else { format!("let {0} = self.{0}.clone(); ", v.name) })
            .collect()
    };
    for a in &spec.actions {
        let by_ref = by_ref_of(a);
        let bound = refinements.iter().filter(|r| r.spec == spec.name).flat_map(|r| &r.linearizable)
            .any(|p| p.action == a.name && p.argument.is_some());
        writeln!(out, "    pub fn action_{}(&self) -> Vec<Self> {{", a.name).unwrap();
        if bound {
            writeln!(out, "        self.__bound_{0}(None)\n    }}\n    fn __bound_{0}(&self, __id: Option<usize>) -> Vec<Self> {{", a.name).unwrap();
        }
        out.push_str("        let mut __out = Vec::new();\n");
        for (k, (param, domain)) in a.params.iter().enumerate() {
            writeln!(
                out,
                "        let __domain_{k}: Vec<{}> = {{ {by_ref}danger_rt::check::spec_domain(({}).into_iter().map(|__x| __x.clone()), {:?}, {:?}, {:?}) }};\n        for {param} in __domain_{k} {{",
                a.types.get(k).and_then(|t| t.as_ref()).map_or("_".to_string(), |t| render(t)),
                render(domain),
                a.name,
                param,
                render(domain)
            )
            .unwrap();
            if bound {
                writeln!(out, "        if __id.is_some_and(|__i| __i != {param}) {{ continue; }}").unwrap();
            }
        }
        if let Some(guard) = &a.guard {
            let mut deferred_clones = Vec::new();
            for v in &spec.vars {
                let copy = gen::is_copy_prim(&render(&v.ty));
                if copy {
                    writeln!(out, "        let {0} = self.{0};", v.name).unwrap();
                    deferred_clones.push(format!("let mut {0} = {0}; ", v.name));
                } else if !crate::array_ref::mentions_ident(guard, &v.name) {
                    deferred_clones.push(format!("let mut {0} = self.{0}.clone(); ", v.name));
                } else if crate::array_ref::guard_can_borrow_var(guard, &v.name) {
                    writeln!(out, "        let {0} = &self.{0};", v.name).unwrap();
                    deferred_clones.push(format!("let mut {0} = self.{0}.clone(); ", v.name));
                } else {
                    writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
                }
            }
            writeln!(out, "        if {} {{ {}{} __out.push({n} {{ {} }}); }}", render(guard), deferred_clones.concat(), render(&a.body), rebuild.join(", ")).unwrap();
        } else {
            for v in &spec.vars {
                writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
            }
            writeln!(out, "        {{ {} __out.push({n} {{ {} }}); }}", render(&a.body), rebuild.join(", ")).unwrap();
        }
        for _ in &a.params {
            out.push_str("        }\n");
        }
        out.push_str("        __out\n    }\n\n");
    }
    // For a trace: the parameters of each successor `action_NAME` makes, in its order (the body pushes one
    // successor for each parameter tuple whose guard holds, so the guard alone lines them up).
    for a in &spec.actions {
        let by_ref = by_ref_of(a);
        writeln!(out, "    #[allow(unused_mut, unused_variables)]\n    pub fn args_{}(&self) -> Vec<Vec<(String, String)>> {{\n        let mut __out = Vec::new();", a.name).unwrap();
        for (k, (param, domain)) in a.params.iter().enumerate() {
            writeln!(
                out,
                "        let __domain_{k}: Vec<{}> = {{ {by_ref}danger_rt::check::spec_domain(({}).into_iter().map(|__x| __x.clone()), {:?}, {:?}, {:?}) }};\n        for {param} in __domain_{k} {{",
                a.types.get(k).and_then(|t| t.as_ref()).map_or("_".to_string(), |t| render(t)),
                render(domain),
                a.name,
                param,
                render(domain)
            )
            .unwrap();
        }
        let shown: Vec<String> = a.params.iter().map(|(param, _)| format!("(\"{param}\".to_string(), format!(\"{{:?}}\", {param}))")).collect();
        if let Some(guard) = &a.guard {
            for v in &spec.vars {
                if !crate::array_ref::mentions_ident(guard, &v.name) {
                    continue;
                }
                if gen::is_copy_prim(&render(&v.ty)) {
                    writeln!(out, "        let {0} = self.{0};", v.name).unwrap();
                } else if crate::array_ref::guard_can_borrow_var(guard, &v.name) {
                    writeln!(out, "        let {0} = &self.{0};", v.name).unwrap();
                } else {
                    writeln!(out, "        let mut {0} = self.{0}.clone();", v.name).unwrap();
                }
            }
            writeln!(out, "        if {} {{ __out.push(vec![{}]); }}", render(guard), shown.join(", ")).unwrap();
        } else {
            writeln!(out, "        __out.push(vec![{}]);", shown.join(", ")).unwrap();
        }
        for _ in &a.params {
            out.push_str("        }\n");
        }
        out.push_str("        __out\n    }\n\n");
    }
    let all: String = spec.actions.iter().map(|a| format!("all.extend(self.action_{}()); ", a.name)).collect();
    writeln!(out, "    pub fn successors(&self) -> Vec<Self> {{ let mut all = Vec::new(); {all}all }}\n}}\n").unwrap();

    let view: String = spec
        .vars
        .iter()
        .map(|v| {
            if gen::is_copy_prim(&render(&v.ty)) {
                format!("let {0} = __s.{0}; ", v.name)
            } else {
                format!("let {0} = &__s.{0}; ", v.name)
            }
        })
        .collect();
    let list = |f: &dyn Fn(&Action) -> String| spec.actions.iter().map(f).collect::<Vec<_>>().join(", ");
    writeln!(out, "pub struct __{n}SpecModel;\n\nimpl danger_rt::Model for __{n}SpecModel {{\n    type State = {n};").unwrap();
    writeln!(out, "    fn init() -> {n} {{ {n}::init() }}").unwrap();
    writeln!(out, "    fn processes(_: &{n}) -> usize {{ {} }}", spec.actions.len()).unwrap();
    writeln!(out, "    fn process_name(pid: usize) -> String {{ [{}][pid].to_string() }}", list(&|a| format!("\"{}\"", a.name))).unwrap();
    out.push_str("    fn is_daemon(_: usize) -> bool { true }\n");
    writeln!(out, "    fn is_fair(pid: usize) -> bool {{ [{}][pid] }}", list(&|a| a.fair.is_some().to_string())).unwrap();
    writeln!(out, "    fn is_strong(pid: usize) -> bool {{ [{}][pid] }}", list(&|a| (a.fair == Some(Fairness::Strong)).to_string()))
        .unwrap();
    writeln!(out, "    fn is_done(_: &{n}, _: usize) -> bool {{ false }}").unwrap();
    let arms: String = spec.actions.iter().enumerate().map(|(k, a)| format!("{k} => s.action_{}(), ", a.name)).collect();
    writeln!(
        out,
        "    fn step(s: &mut {n}, pid: usize, o: &mut danger_rt::Oracle) -> __Status {{\n        let next = match pid {{ {arms}_ => unreachable!() }};\n        if next.is_empty() {{ return __Status::Blocked; }}\n        let k = if next.len() == 1 {{ 0 }} else {{ o.choose(next.len()) }};\n        *s = next.into_iter().nth(k).unwrap();\n        __Status::Ran\n    }}"
    )
    .unwrap();
    writeln!(out, "    fn steps(s: &{n}, pid: usize) -> Option<Vec<{n}>> {{ Some(match pid {{ {arms}_ => unreachable!() }}) }}").unwrap();
    let both: String = spec.actions.iter().enumerate().map(|(k, a)| format!("{k} => (s.action_{0}(), s.args_{0}()), ", a.name)).collect();
    writeln!(
        out,
        "    fn step_args(s: &{n}, pid: usize, next: &{n}) -> Option<Vec<(String, String)>> {{\n        let (succ, args) = match pid {{ {both}_ => unreachable!() }};\n        let k = succ.iter().position(|t| t == next)?;\n        args.into_iter().nth(k)\n    }}"
    )
    .unwrap();
    if spec.vars.iter().all(|v| row_type(&render(&v.ty), names)) {
        writeln!(out, "    fn rows() -> Option<danger_rt::check::rows::Rows<{n}>> {{ Some(danger_rt::check::rows::Rows::of()) }}").unwrap();
    }
    writeln!(out, "    fn location(_: &{n}, _: usize) -> String {{ String::new() }}").unwrap();
    let describe: String = spec.vars.iter().map(|v| format!("(\"{0}\".to_string(), format!(\"{{:?}}\", s.{0})), ", v.name)).collect();
    writeln!(out, "    fn describe(s: &{n}) -> Vec<(String, String)> {{ vec![{describe}] }}").unwrap();
    out.push_str("    fn invariants() -> Vec<__Invariant<Self::State>> {\n        vec![\n");
    for inv in &spec.invariants {
        writeln!(
            out,
            "            __Invariant {{ name: \"{}\".to_string(), holds: Box::new(|__s: &{n}| {{ {view}{} }}) }},",
            inv.name,
            render(&inv.expr)
        )
        .unwrap();
    }
    out.push_str("        ]\n    }\n");
    out.push_str(&antecedents_code(&spec.invariants, &spec.covers, fixed, &view, n));
    out.push_str("    fn properties() -> Vec<__LeadsTo<Self::State>> {\n        let mut all = Vec::new();\n");
    let props = properties_code(&spec.properties, fixed, &view, n).replace("__is_initial(__s)", &format!("*__s == {n}::init()"));
    out.push_str(&props);
    out.push_str("        all\n    }\n");
    // `refines T from THIS { .. }`: each is checked on every step of this spec (src/model.rs `spec_refinement_code`).
    writeln!(out, "    fn refinements() -> Vec<Box<dyn __Refinement<Self::State>>> {{ __spec_refinements_{n}() }}").unwrap();
    if refined {
        writeln!(
            out,
            "    fn constraints() -> Vec<__Invariant<{n}>> {{\n        match __WITHIN_{n}.get() {{\n            Some(reached) => vec![__Invariant {{ name: \"a state of the program\".to_string(), holds: Box::new(|s| reached.states.contains(s)) }}],\n            None => Vec::new(),\n        }}\n    }}"
        )
        .unwrap();
    }
    out.push_str("}\n\n");
    if refined {
        // What the program and each spec that refines this one map to, together.
        let mut each: Vec<String> = Vec::new();
        if by_program {
            each.push(format!("danger_rt::check::within::reached::<__TheModel, {n}>(refmap_{n})"));
        }
        for s in sources {
            each.push(format!("danger_rt::check::within::reached::<__{s}SpecModel, {n}>(__specmap_{s}_{n})"));
        }
        writeln!(
            out,
            "static __WITHIN_{n}: std::sync::OnceLock<danger_rt::check::within::Reached<{n}>> = std::sync::OnceLock::new();\n\nfn __within_{n}() -> &'static danger_rt::check::within::Reached<{n}> {{ __WITHIN_{n}.get_or_init(|| {{ let mut __all = danger_rt::check::within::Reached {{ states: std::collections::HashSet::new(), all: true }}; for __r in [{}] {{ __all.states.extend(__r.states); __all.all &= __r.all; }} __all }}) }}\n",
            each.join(", ")
        )
        .unwrap();
    }
    Ok(out)
}

/// `Model::antecedents`: the guard of each claim that is an implication (see [`crate::vacuity`]),
/// and each `cover` goal, whose name starts with `\u{1e}`.
fn antecedents_code(claims: &[Invariant], covers: &[Invariant], fixed: &std::collections::BTreeSet<String>, view: &str, state: &str) -> String {
    let goals = covers.iter().map(|goal| {
        let name = format!("\u{1e}{}", goal.name);
        format!("            __Invariant {{ name: {name:?}.to_string(), holds: Box::new(|__s: &{state}| {{ {view} {} }}) }},\n", render(&goal.expr))
    });
    let guards: Vec<String> = claims
        .iter()
        .filter_map(|claim| {
            let (rust, text) = crate::vacuity::antecedent(&claim.expr, fixed)?;
            let name = format!("{}\u{1f}{}", claim.name, text);
            Some(format!("            __Invariant {{ name: {name:?}.to_string(), holds: Box::new(|__s: &{state}| {{ {view} {} }}) }},\n", render(&rust)))
        })
        .chain(goals)
        .collect();
    if guards.is_empty() {
        return String::new();
    }
    format!("    fn antecedents() -> Vec<__Invariant<{state}>> {{\n        vec![\n{}        ]\n    }}\n\n", guards.concat())
}

/// What a model whose state writes as rows adds to its `Model` impl. See `danger_rt::check::rows`.
const ROWS_IMPL: &str = "    type State = __State;\n\n    fn rows() -> Option<danger_rt::check::rows::Rows<__State>> {\n        Some(danger_rt::check::rows::Rows::of())\n    }\n\n";

/// The fields of a struct that `code` declares, as names and Rust types.
fn struct_fields(code: &str, name: &str) -> Option<Vec<(String, String)>> {
    let start = code.find(&format!("pub struct {name} {{\n"))?;
    let body = &code[start..];
    let open = body.find('\n')? + 1;
    let close = open + body[open - 1..].find("\n}\n")?;
    let body = &body[open..close];
    let mut fields = Vec::new();
    for line in body.lines() {
        let line = strip_comments(line);
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let rest = line.strip_prefix("pub ")?;
        let (field, ty) = rest.split_once(':')?;
        fields.push((field.trim().to_owned(), ty.trim().trim_end_matches(',').trim().to_owned()));
    }
    Some(fields)
}

fn strip_comments(line: &str) -> String {
    if line.trim_start().starts_with("//") {
        return String::new();
    }
    let mut out = String::new();
    let mut rest = line;
    while let Some(at) = rest.find("/*") {
        out.push_str(&rest[..at]);
        match rest[at..].find("*/") {
            Some(end) => rest = &rest[at + end + 2..],
            None => return out,
        }
    }
    out.push_str(rest);
    out
}

/// Whether `ty` is made only of numbers, flags, chars, arrays, tuples, `Vec`, `Option`, `Box` and
/// `BTreeSet` of them, a `Pending`, the message enum and the declared types `names`, which is what
/// `Words` writes.
fn row_type(ty: &str, names: &types::Names) -> bool {
    let text = strip_comments(ty);
    let mut tokens = Vec::new();
    let mut word = String::new();
    for c in text.chars() {
        if c.is_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        if !word.is_empty() {
            tokens.push(std::mem::take(&mut word));
        }
        if !c.is_whitespace() {
            tokens.push(c.to_string());
        }
    }
    if !word.is_empty() {
        tokens.push(word);
    }
    let mut at = 0;
    row_type_at(&tokens, &mut at, 0, names) && at == tokens.len()
}

fn row_type_at(tokens: &[String], at: &mut usize, depth: usize, names: &types::Names) -> bool {
    const NAMES: [&str; 20] = [
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool", "char", "Vec", "Option", "Box", "BTreeSet", "Pending", "__Message",
    ];
    const PATHS: [&str; 3] = ["std", "collections", "danger_rt"];
    let next = |at: &mut usize| -> Option<&str> {
        let token = tokens.get(*at)?;
        *at += 1;
        Some(token.as_str())
    };
    if depth > 32 {
        return false;
    }
    match next(at) {
        Some("[") => {
            if !row_type_at(tokens, at, depth + 1, names) || next(at) != Some(";") {
                return false;
            }
            let mut open = 1;
            while open > 0 {
                match next(at) {
                    Some("[") => open += 1,
                    Some("]") => open -= 1,
                    Some(_) => {}
                    None => return false,
                }
            }
            true
        }
        Some("(") => loop {
            if tokens.get(*at).map(String::as_str) == Some(")") {
                *at += 1;
                return true;
            }
            if !row_type_at(tokens, at, depth + 1, names) {
                return false;
            }
            match next(at) {
                Some(",") => {}
                Some(")") => return true,
                _ => return false,
            }
        },
        Some(mut name) => {
            while PATHS.contains(&name) {
                if next(at) != Some(":") || next(at) != Some(":") {
                    return false;
                }
                let Some(more) = next(at) else { return false };
                name = more;
            }
            if names.contains(name) {
                return true;
            }
            if !NAMES.contains(&name) {
                return false;
            }
            if tokens.get(*at).map(String::as_str) != Some("<") {
                return true;
            }
            *at += 1;
            loop {
                if !row_type_at(tokens, at, depth + 1, names) {
                    return false;
                }
                match next(at) {
                    Some(",") => {}
                    Some(">") => return true,
                    _ => return false,
                }
            }
        }
        None => false,
    }
}

/// The `Words` of every generated state type, when all of their fields are of a `row_type`.
fn rows_code(code: &str, message_types: &[String], names: &types::Names) -> Option<String> {
    if !message_types.iter().all(|t| row_type(t, names)) {
        return None;
    }
    let state = struct_fields(code, "__State")?;
    let globals = struct_fields(code, "__Globals")?;
    let all_rows = |fields: &[(String, String)]| fields.iter().all(|(_, ty)| row_type(ty, names));
    if !all_rows(&globals) {
        return None;
    }
    let mut procs = Vec::new();
    for (name, ty) in &state {
        match (name.as_str(), ty.as_str()) {
            ("g", "__Globals") | ("net", "danger_rt::Net<__Message>") => {}
            _ => {
                let locals = ty.strip_prefix("Vec<")?.strip_suffix('>')?;
                let fields = struct_fields(code, locals)?;
                if !all_rows(&fields) {
                    return None;
                }
                procs.push((name.clone(), locals.to_owned(), fields));
            }
        }
    }
    let names = |fields: &[(String, String)]| fields.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(", ");
    let mut out = String::new();
    let locals: Vec<String> = procs.iter().map(|(p, l, f)| format!("    {p}: {l} {{ {} }},", names(f))).collect();
    if !message_types.is_empty() {
        let tags: String = (0..message_types.len()).map(|k| format!("__Message::__{k}(m) => {{ out.push({k}); m.put(out); }} ")).collect();
        let takes: String = (0..message_types.len()).map(|k| format!("{k} => Some(__Message::__{k}(danger_rt::check::rows::Words::take(input)?)), ")).collect();
        writeln!(
            out,
            "impl danger_rt::check::rows::Words for __Message {{\n    #[allow(unused_variables)]\n    fn put(&self, out: &mut Vec<u64>) {{ use danger_rt::check::rows::Words; match self {{ {tags}}} }}\n    #[allow(unused_variables, unreachable_code)]\n    fn take(input: &mut danger_rt::check::rows::Take<'_>) -> Option<Self> {{ match input.word()? {{ {takes}_ => None }} }}\n}}\n"
        )
        .unwrap();
        writeln!(out, "danger_rt::model_rows!(__State, __Globals {{ {} }}, {{\n{}\n}});\n", names(&globals), locals.join("\n")).unwrap();
    } else {
        writeln!(out, "danger_rt::model_rows!(__State, no_net, __Globals {{ {} }}, {{\n{}\n}});\n", names(&globals), locals.join("\n")).unwrap();
    }
    Some(out)
}

#[cfg(test)]
mod instance_range_tests {
    use super::instance_range;
    use crate::lexer::lex;

    #[test]
    fn casts_param_bounded_ends_and_keeps_literals_writable() {
        // A param-bounded range: both ends cast to usize (Index on the proc Vec).
        let toks = lex("0.. BACKENDS").unwrap();
        assert_eq!(instance_range(&toks), "(0) as usize..(BACKENDS) as usize");

        // A literal range takes the same shape; usize stays there.
        let toks = lex("0.. 3").unwrap();
        assert_eq!(instance_range(&toks), "(0) as usize..(3) as usize");

        // A parenthesized expression end goes in whole.
        let toks = lex("0.. (N * 2)").unwrap();
        assert_eq!(instance_range(&toks), "(0) as usize..(( N * 2 )) as usize");

        // Without a top-level `..` the range is rendered unchanged; callers that
        // cannot form a range keep their text.
        let toks = lex("ITEMS").unwrap();
        assert_eq!(instance_range(&toks), "ITEMS");
    }

    #[test]
    fn audit_breaks_do_not_shift_at_occurrence_indices() {
        let source = "\
shared cancelled: bool = false;
shared ready: bool = false;
proc Proc[i in 0..1] {
    loop {
        if load ready { break; }
        if load cancelled { break; }
    }
    if load cancelled {
        store ready = true;
    }
}
invariant first_load: Proc[0].at(\"load cancelled\", 1) || !Proc[0].at(\"load cancelled\", 1);
invariant second_load: Proc[0].at(\"load cancelled\", 2) || !Proc[0].at(\"load cancelled\", 2);
";
        let program = crate::parser::parse(lex(source).unwrap()).unwrap().for_build(crate::ast::Only::Model);
        let (symbols, mut infos) = crate::sema::analyze(&program).unwrap();
        let broken = crate::audit::breaks::all(&program, &symbols, &mut infos, &[], true);
        let code = super::generated(&broken.program, &symbols, &infos, &[], "test", Some("")).unwrap();
        assert!(!code.contains('\u{1e}'), "origin tag must not leak into generated code");

        // Extract PCs of `location_Proc` for all `load cancelled` blocks.
        // Without the fix, the wait-loop `nowait` break clones the 1st `load cancelled` ahead of the originals,
        // shifting `at("load cancelled", 2)` onto the original 1st load.
        let mut cancel_pcs = Vec::new();
        for line in code.lines() {
            let trimmed = line.trim();
            if let Some((pc, desc)) = trimmed.split_once(" => \"") {
                if let Ok(pc) = pc.parse::<usize>() {
                    if desc.trim_end_matches([',', '"', ';', ' ']).ends_with(": load cancelled") {
                        cancel_pcs.push(pc);
                    }
                }
            }
        }
        assert!(cancel_pcs.len() >= 3, "expected wait-loop clone + 2 original `load cancelled` blocks: {cancel_pcs:?}");

        // Points sorts Asked lexicographically: ("load cancelled", Some(1)) -> __at_0, ("load cancelled", Some(2)) -> __at_1.
        let at0 = code.lines().find(|l| l.contains("pub fn __at_0(&self) -> bool")).expect("missing __at_0");
        let at1 = code.lines().find(|l| l.contains("pub fn __at_1(&self) -> bool")).expect("missing __at_1");

        // The last `load cancelled` block in codegen order is the 2nd original load (after the loop);
        // the earlier ones are the 1st load and its verbatim broken wait-loop clone.
        let second_pc = *cancel_pcs.last().unwrap();
        let first_pcs = &cancel_pcs[..cancel_pcs.len() - 1];

        // __at_0 (`at("load cancelled", 1)`) must match the 1st load + its verbatim broken clone, NOT the 2nd load.
        for pc in first_pcs {
            assert!(at0.contains(&format!("self.pc == {pc}")), "__at_0 should include 1st load pc {pc}: {at0}");
        }
        assert!(!at0.contains(&format!("self.pc == {second_pc}")), "__at_0 must not include 2nd load pc {second_pc}: {at0}");

        // __at_1 (`at("load cancelled", 2)`) must match ONLY the 2nd load, NOT the cloned 1st load.
        assert!(at1.contains(&format!("self.pc == {second_pc}")), "__at_1 should include 2nd load pc {second_pc}: {at1}");
        for pc in first_pcs {
            assert!(!at1.contains(&format!("self.pc == {pc}")), "__at_1 must not include 1st load pc {pc}: {at1}");
        }

        // Also verify `positions::Points::take` rewrites `.at(...)` inside `transitions`.
        let mut with_transition = program.clone();
        with_transition.transitions.push(crate::ast::Invariant {
            name: "step_at".to_owned(),
            expr: lex("Proc[0].at(\"load cancelled\", 2)").unwrap(),
            when: Vec::new(),
            by: None,
        });
        let _ = crate::positions::Points::take(&mut with_transition);
        let rendered = crate::lexer::render(&with_transition.transitions[0].expr);
        assert!(rendered.contains("__at_"), "transition `.at(...)` must be rewritten: {rendered}");
    }
}
