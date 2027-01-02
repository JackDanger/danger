use std::fmt::Write;

use crate::ast::*;
use crate::diag::Result;
use crate::gen;
use crate::lexer::render;
use crate::messages::{Remembered, Seen};
use crate::positions::Points;
use crate::sema::{ProcInfo, Symbols};

mod checked;
mod lower;
mod rows;
mod spec;
mod types;

use self::lower::{process, DONE};
use self::rows::{row_type, rows_code, ROWS_IMPL};
use self::spec::{model_impl, monitor_code, spec_code, spec_refinement_code};
pub(crate) use self::spec::wide_spec_domain;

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
    crate::aux_int::rewrite(&mut program);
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
    if crate::aux_int::uses_int(program) {
        out.push_str("#[allow(unused_imports)]\nuse danger_rt::Int;\n");
    }
    out.push_str("macro_rules! log { ($($t:tt)*) => {} }\n");
    // What the program prints goes to stderr: the checker's stdout holds only its own answers, which
    // `danger` and scripts read, so no `println!` of a model can write a verdict line.
    out.push_str("macro_rules! println { ($($t:tt)*) => { ::std::eprintln!($($t)*) } }\nmacro_rules! print { ($($t:tt)*) => { ::std::eprint!($($t)*) } }\n\n");
    // A failed assert of the model is a fault the checker reports, on every backend: the search
    // needs no unwinding, so the checker can be compiled by Rattle, which aborts on a panic.
    out.push_str(
        "macro_rules! assert {\n\
        \x20   ($cond:expr $(,)?) => { if !($cond) { ::danger_rt::check::fault(format_args!(\"assertion failed: {}\", stringify!($cond))); } };\n\
        \x20   ($cond:expr, $($arg:tt)+) => { if !($cond) { ::danger_rt::check::fault(format_args!($($arg)+)); } };\n\
        }\n\
        macro_rules! assert_eq {\n\
        \x20   ($left:expr, $right:expr $(,)?) => { match (&($left), &($right)) { (l, r) => if !(l == r) { ::danger_rt::check::fault(format_args!(\"assertion failed: `(left == right)`\\n  left: `{:?}`,\\n right: `{:?}`\", l, r)); } } };\n\
        \x20   ($left:expr, $right:expr, $($arg:tt)+) => { match (&($left), &($right)) { (l, r) => if !(l == r) { ::danger_rt::check::fault(format_args!(\"assertion failed: `(left == right)`\\n  left: `{:?}`,\\n right: `{:?}`\\n  {}\", l, r, format_args!($($arg)+))); } } };\n\
        }\n\
        macro_rules! assert_ne {\n\
        \x20   ($left:expr, $right:expr $(,)?) => { match (&($left), &($right)) { (l, r) => if !(l != r) { ::danger_rt::check::fault(format_args!(\"assertion failed: `(left != right)`\\n  left: `{:?}`,\\n right: `{:?}`\", l, r)); } } };\n\
        \x20   ($left:expr, $right:expr, $($arg:tt)+) => { match (&($left), &($right)) { (l, r) => if !(l != r) { ::danger_rt::check::fault(format_args!(\"assertion failed: `(left != right)`\\n  left: `{:?}`,\\n right: `{:?}`\\n  {}\", l, r, format_args!($($arg)+))); } } };\n\
        }\n\n",
    );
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
        out.push_str(&spec_code(program, spec, &program.refinements, &sources, &crate::vacuity::fixed_names(program), &names, constraints)?);
        out.push_str(&spec_refinement_code(spec, program));
    }

    let claimed = crate::scopes::claimed(program, constraints);
    let held = crate::formal::dormant::held_values(program);
    let lowered_procs = program
        .procs
        .iter()
        .zip(infos)
        .map(|(proc, info)| process(audit.is_some(), proc, info, symbols, remembers, &points, &claimed, &held))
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
    // Bound operation arguments or responses observe per-instance values. Renaming them can
    // turn the wrong argument into a matching one.
    let bound_calls = program.refinements.iter().flat_map(|r| &r.linearizable).any(|p| !p.arguments.is_empty() || p.response.is_some());
    let symmetry = if audit.is_some() || bound_calls { String::new() } else { crate::symmetry::code(program, symbols, infos, &eliminated, constraints, &steps) };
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
            for LinearizationPoint { proc, label, action, arguments, response, repeated } in &r.linearizable {
                let (proc_idx, process) = program.procs.iter().enumerate().find(|(_, p)| p.name == *proc).expect("checked process");
                let info = &infos[proc_idx];
                let local_expr = |name: &str| -> (String, String) {
                    if matches!(&process.index, Some((idx, _, _)) if idx == name) {
                        let start = gen::index_start(process);
                        (format!("({start} + __instance)"), format!("&({start} + __instance)"))
                    } else {
                        let h = info.hoisted.iter().find(|h| h.name == name).expect("checked local");
                        let unwrap = if crate::model::lower::saved_type(&h.ty) == h.ty { "" } else { ".0" };
                        (format!("after.{name}{unwrap}"), format!("&after.{name}{unwrap}"))
                    }
                };
                let mut bound_refs: Vec<String> = Vec::new();
                let mut fmt_parts: Vec<String> = Vec::new();
                let mut val_exprs: Vec<String> = Vec::new();
                for arg in arguments {
                    let (val, r_val) = local_expr(arg);
                    bound_refs.push(format!("Some({r_val})"));
                    fmt_parts.push(format!("{arg}={{:?}}"));
                    val_exprs.push(val);
                }
                let mut spec_var_check = String::new();
                let lbl = label.as_deref().unwrap_or("completion");
                if let Some(resp) = response {
                    let (val, r_val) = local_expr(&resp.local);
                    match &resp.spec_var {
                        Some(sv) => {
                            spec_var_check = format!(
                                "if b.{sv} != {val} {{ return Err(format!(\"{proc}[{{__instance}}] at {lbl} expected {sv} == {{:?}}, got {{:?}} (mapped {{a:?}} -> {{b:?}})\", {val}, b.{sv})); }}"
                            );
                        }
                        None => {
                            bound_refs.push(format!("Some({r_val})"));
                        }
                    }
                    fmt_parts.push(format!("{}={{:?}}", resp.local));
                    val_exprs.push(val);
                }
                let successors = if bound_refs.is_empty() {
                    format!("a.action_{action}()")
                } else {
                    format!("a.__bound_{action}({})", bound_refs.join(", "))
                };
                writeln!(out, r#"    for (__instance, (before, after)) in old.{proc}.iter().zip(&new.{proc}).enumerate() {{
        if before.done() && !after.done() {{ return Err("completed call {proc} restarted".into()); }}"#).unwrap();
                let at = if let Some(label) = label {
                    if *repeated {
                        writeln!(out, "        let point = before.__point_{label} != after.__point_{label};").unwrap();
                    } else {
                        writeln!(out, r#"        if after.__point_{label} > 1 {{ return Err("call {proc} reached {label} twice".into()); }}
        if after.done() && after.__point_{label} == 0 {{ return Err("call {proc} completed without reaching {label}".into()); }}
        let point = before.__point_{label} == 0 && after.__point_{label} == 1;"#).unwrap();
                    }
                    if *repeated {
                        format!("{proc}[{{__instance}}] at {label}")
                    } else {
                        format!("{proc} at {label}")
                    }
                } else {
                    out.push_str("        let point = !before.returned() && after.returned();\n");
                    format!("completion of {proc}[{{__instance}}]")
                };
                let args_fmt = if fmt_parts.is_empty() { String::new() } else { format!(" with ({})", fmt_parts.join(", ")) };
                let args_vals = if val_exprs.is_empty() { String::new() } else { format!(", {}", val_exprs.join(", ")) };
                writeln!(out, r#"        if point {{
            if performed {{ return Err("multiple calls linearized in one step".into()); }}
            performed = true;
            if !{successors}.contains(b) {{
                return Err(format!("{at} must take {action}{args_fmt}, but mapped {{a:?}} -> {{b:?}}"{args_vals}));
            }}
            {spec_var_check}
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
