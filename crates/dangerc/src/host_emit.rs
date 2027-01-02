//! `danger host FILE.dg --header OUT.h [--locks-include "PATH/HostLocks.h"]`: a model's cells,
//! anchors, tasks and jobs as C++ types (docs/host-emit.md), so that a host changes its protocol
//! state only through the model's transitions and no task or job outlives what it captures.

use crate::parser::cells::{Cell, Emitted, Expr, Stmt, Ty, Var};
use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

const CPP_KEYWORDS: [&str; 48] = [
    "alignas", "alignof", "asm", "auto", "bool", "case", "catch", "char", "class", "const", "constexpr", "continue", "default", "delete", "do", "double", "else", "enum", "explicit", "export",
    "extern", "float", "for", "friend", "goto", "inline", "int", "long", "mutable", "namespace", "new", "noexcept", "operator", "private", "protected", "public", "register", "short", "signed",
    "sizeof", "static", "switch", "template", "this", "throw", "typename", "union", "volatile",
];

fn cpp_name(name: &str) -> Result<&str, String> {
    if CPP_KEYWORDS.contains(&name) || name.starts_with("danger_") || name == "id" {
        return Err(format!("`{name}` is a C++ keyword or a name the header keeps for itself: rename it in the model"));
    }
    Ok(name)
}

fn param_of(n: &str) -> String {
    format!("param::{n}")
}

/// A var of `Snapshot` decoded from `w`, a `std::uint64_t`.
fn decode(v: &Var, w: &str) -> String {
    let shifted = if v.shift == 0 { w.to_string() } else { format!("({w} >> {}U)", v.shift) };
    match v.ty {
        Ty::Bool => format!("({shifted} & 1ULL) != 0ULL"),
        Ty::Int(64) => shifted,
        Ty::Int(n) => format!("static_cast<std::uint{n}_t>({shifted} & {}ULL)", (1u64 << n) - 1),
    }
}

fn stmts(body: &[Stmt], name: &dyn Fn(&str) -> String, cell: &Cell, indent: &str, out: &mut String) {
    for s in body {
        match s {
            Stmt::Assign(v, e) => {
                let var = cell.var(v).expect("checked");
                let value = e.cpp(name, &|_, _| String::new());
                match var.ty {
                    Ty::Bool => writeln!(out, "{indent}danger_next.{v} = {value};").unwrap(),
                    t => writeln!(out, "{indent}danger_next.{v} = static_cast<{}>({value});", t.cpp()).unwrap(),
                }
            }
            Stmt::If(c, a, b) => {
                writeln!(out, "{indent}if ({})\n{indent}{{", c.cpp(name, &|_, _| String::new())).unwrap();
                stmts(a, name, cell, &format!("{indent}    "), out);
                writeln!(out, "{indent}}}").unwrap();
                if !b.is_empty() {
                    writeln!(out, "{indent}else\n{indent}{{").unwrap();
                    stmts(b, name, cell, &format!("{indent}    "), out);
                    writeln!(out, "{indent}}}").unwrap();
                }
            }
        }
    }
}

fn assigned_vars(body: &[Stmt], out: &mut Vec<String>) {
    for s in body {
        match s {
            Stmt::Assign(v, _) => out.push(v.clone()),
            Stmt::If(_, a, b) => {
                assigned_vars(a, out);
                assigned_vars(b, out);
            }
        }
    }
}

fn init_of(v: &Var) -> String {
    let e = v.init.cpp(&param_of, &|_, _| String::new());
    match v.ty {
        Ty::Bool => e,
        t => format!("static_cast<{}>({e})", t.cpp()),
    }
}

pub fn header(file: &str, program: &crate::ast::Program, locks_include: Option<&str>) -> Result<String, String> {
    let e: &Emitted = &program.emitted;
    let guarded = e.cells.iter().any(|c| c.guarded.is_some());
    if guarded && locks_include.is_none() {
        let c = e.cells.iter().find(|c| c.guarded.is_some()).unwrap();
        return Err(format!(
            "cell `{}` is guarded by `{}`, whose C++ type is in the locks header: write it with `danger locks {file} --header HostLocks.h --guards` and give its path with --locks-include",
            c.name,
            c.guarded.as_deref().unwrap_or("")
        ));
    }
    for c in &e.cells {
        cpp_name(&c.name)?;
        for v in &c.vars {
            cpp_name(&v.name)?;
        }
        for t in &c.transitions {
            cpp_name(&t.name)?;
            for a in &t.args {
                cpp_name(&a.name)?;
            }
        }
        for w in &c.waits {
            for a in &w.args {
                cpp_name(&a.name)?;
            }
        }
        for b in &c.budgets {
            cpp_name(&b.name)?;
        }
    }
    for a in &e.anchors {
        cpp_name(&a.name)?;
    }
    for st in &e.stops {
        cpp_name(&st.name)?;
    }
    for w in &e.works {
        cpp_name(&w.name)?;
    }
    // Each effect's arguments, as the trace records them: a `bool` or `u8` .. `u64` each.
    let mut effects: Vec<(&crate::ast::Effect, Vec<(String, Ty)>)> = Vec::new();
    for ef in &program.effects {
        if CPP_KEYWORDS.contains(&ef.name.as_str()) || ef.name.starts_with("danger_") {
            return Err(format!("effect `{}`: its name is a C++ keyword or one the header keeps for itself: rename it in the model", ef.name));
        }
        let mut args = Vec::new();
        for (n, ty) in &ef.params {
            let text = crate::lexer::render(ty).replace("[ ", "[").replace(" ]", "]").replace(" ;", ";");
            let Some(t) = Ty::read(&text) else {
                return Err(format!("effect `{}`: its argument `{n}` is a `{text}`, and an emitted effect records each argument in its trace event: give it a `bool` or `u8` .. `u64`", ef.name));
            };
            if CPP_KEYWORDS.contains(&n.as_str()) || n.starts_with("danger_") {
                return Err(format!("effect `{}`: the argument `{n}` is a C++ keyword or a name the header keeps for itself: rename it in the model", ef.name));
            }
            args.push((n.clone(), t));
        }
        effects.push((ef, args));
    }
    let mut out = String::new();
    let stem = Path::new(file).file_name().map_or(file.to_string(), |f| f.to_string_lossy().into_owned());
    writeln!(out, "// Generated by `danger host {stem} --header`. Do not edit: change the model and generate it again.").unwrap();
    out.push_str(HEAD_COMMENT);
    out.push_str("#pragma once\n\n");
    // A cell with a condition variable, or a stop: the waits of docs/host-emit.md ("Stops, deadlines and the waits
    // of atomic cells").
    let waits = e.cells.iter().any(Cell::has_condvar) || !e.stops.is_empty();
    let mut includes = vec!["atomic", "cstddef", "cstdint", "cstdlib"];
    if waits {
        includes.extend(["array", "chrono", "condition_variable", "mutex", "type_traits"]);
    }
    if !e.works.is_empty() {
        includes.extend(["array", "utility"]);
    }
    if !effects.is_empty() {
        includes.push("utility");
    }
    if e.cells.iter().any(|c| c.guarded.is_none() && c.words > 1) {
        includes.push("mutex");
    }
    if guarded {
        includes.extend(["chrono", "condition_variable"]);
    }
    includes.sort();
    includes.dedup();
    for i in includes {
        writeln!(out, "#include <{i}>").unwrap();
    }
    if let Some(l) = locks_include {
        writeln!(out, "#include \"{l}\"").unwrap();
    }
    out.push_str("\n#if defined(__clang__)\n#define DANGER_HOST_REQUIRES(...) __attribute__((requires_capability(__VA_ARGS__)))\n#define DANGER_HOST_NO_THREAD_SAFETY __attribute__((no_thread_safety_analysis))\n#else\n#define DANGER_HOST_REQUIRES(...)\n#define DANGER_HOST_NO_THREAD_SAFETY\n#endif\n\nnamespace danger::host\n{\n");
    let q = crate::cli::quoted;
    let table = |out: &mut String, decl: &str, items: Vec<String>| {
        if !items.is_empty() {
            writeln!(out, "inline constexpr {decl}[] = {{ {} }};", items.join(", ")).unwrap();
        }
    };
    let enumerate = |names: &[String]| names.iter().enumerate().map(|(k, n)| format!("{n} = {k}")).collect::<Vec<_>>().join(", ");
    let cells: Vec<String> = e.cells.iter().map(|c| c.name.clone()).collect();
    writeln!(out, "enum class Cell : std::uint32_t {{ {} }};", enumerate(&cells)).unwrap();
    table(&mut out, "const char * cell_names", cells.iter().map(|c| q(c)).collect());
    let transitions: Vec<(String, String)> = e.cells.iter().flat_map(|c| c.transitions.iter().map(move |t| (format!("{}_{}", c.name, t.name), format!("{}.{}", c.name, t.name)))).collect();
    writeln!(out, "enum class Transition : std::uint32_t {{ {} }};", enumerate(&transitions.iter().map(|t| t.0.clone()).collect::<Vec<_>>())).unwrap();
    out.push_str("/// The names a trace writes: `CELL.TRANSITION`.\n");
    table(&mut out, "const char * transition_names", transitions.iter().map(|t| q(&t.1)).collect());
    let budgets: Vec<(&Cell, &crate::parser::cells::Budget)> = e.cells.iter().flat_map(|c| c.budgets.iter().map(move |b| (c, b))).collect();
    if !budgets.is_empty() {
        writeln!(out, "/// The budgets of the cells: `budget B: COUNTER <= BOUND;`, each an invariant of the model.\nenum class Budget : std::uint32_t {{ {} }};", enumerate(&budgets.iter().map(|(_, b)| b.name.clone()).collect::<Vec<_>>())).unwrap();
        table(&mut out, "const char * budget_names", budgets.iter().map(|(_, b)| q(&b.name)).collect());
        out.push_str("/// Each budget's claim, over its cell's vars.\n");
        table(&mut out, "const char * budget_claims", budgets.iter().map(|(_, b)| q(&format!("{} {} {}", b.counter, b.op(), b.bound.danger(&|n: &str| n.to_string(), &|_, _| String::new())))).collect());
        table(&mut out, "Cell budget_cell", budgets.iter().map(|(c, _)| format!("Cell::{}", c.name)).collect());
    }
    let anchors: Vec<String> = e.anchors.iter().map(|a| a.name.clone()).collect();
    let works: Vec<String> = e.works.iter().map(|w| w.name.clone()).collect();
    // Always declared, empty for a model with no anchors, so a Host's `outlived(Anchor, const char *)` compiles.
    writeln!(out, "enum class Anchor : std::uint32_t {{ {} }};", enumerate(&anchors)).unwrap();
    if !anchors.is_empty() {
        table(&mut out, "const char * anchor_names", anchors.iter().map(|a| q(a)).collect());
        writeln!(out, "/// The tasks and jobs of the model.\nenum class Work : std::uint32_t {{ {} }};", enumerate(&works)).unwrap();
        writeln!(out, "inline constexpr std::size_t work_count = {};", works.len()).unwrap();
        table(&mut out, "const char * work_names", works.iter().map(|w| q(w)).collect());
        table(&mut out, "bool work_is_task", e.works.iter().map(|w| w.task.to_string()).collect());
        let mut first = Vec::new();
        let mut list = Vec::new();
        for w in &e.works {
            first.push(list.len().to_string());
            list.extend(w.captures.iter().map(|a| format!("Anchor::{a}")));
        }
        out.push_str("/// Work `w` captures capture_list[capture_first[w] .. capture_first[w] + capture_count[w]], in the model's order.\n");
        table(&mut out, "std::size_t capture_first", first);
        table(&mut out, "std::size_t capture_count", e.works.iter().map(|w| w.captures.len().to_string()).collect());
        table(&mut out, "Anchor capture_list", list.clone());
        out.push_str("\n/// Whether `As` are the anchors work `W` captures, in the model's order.\ntemplate <Work W, Anchor... As>\nconstexpr bool captures_exactly() noexcept\n{\n");
        if e.works.is_empty() {
            out.push_str("    return false;\n}\n");
        } else if list.is_empty() {
            out.push_str("    return sizeof...(As) == 0;\n}\n");
        } else {
            out.push_str(
                "    const auto w = static_cast<std::size_t>(W);\n    if (sizeof...(As) != capture_count[w])\n        return false;\n    std::size_t k = capture_first[w];\n    return ((capture_list[k++] == As) && ... && true);\n}\n",
            );
        }
    }
    if !effects.is_empty() {
        let names: Vec<String> = effects.iter().map(|(ef, _)| ef.name.clone()).collect();
        writeln!(out, "/// The effects of the model: `effect E(..) by S.a`, in its order (that of danger::locks::Effect).\nenum class Effect : std::uint32_t {{ {} }};", enumerate(&names)).unwrap();
        out.push_str("/// The names a trace writes.\n");
        table(&mut out, "const char * effect_names", names.iter().map(|n| q(n)).collect());
        out.push_str("/// How many arguments each records, in the model's order.\n");
        table(&mut out, "std::size_t effect_arity", effects.iter().map(|(_, a)| a.len().to_string()).collect());
        let mut first = Vec::new();
        let mut list = Vec::new();
        for (_, args) in &effects {
            first.push(list.len().to_string());
            list.extend(args.iter().map(|(n, _)| q(n)));
        }
        out.push_str("/// Effect `e`'s argument `k` is effect_arg_names[effect_arg_first[e] + k].\n");
        table(&mut out, "std::size_t effect_arg_first", first);
        table(&mut out, "const char * effect_arg_names", list);
    }
    if waits {
        let stops: Vec<String> = e.stops.iter().map(|st| st.name.clone()).collect();
        writeln!(out, "/// The stops of the model: `stop S;`.\nenum class Stop : std::uint32_t {{ {} }};", enumerate(&stops)).unwrap();
        table(&mut out, "const char * stop_names", stops.iter().map(|st| q(st)).collect());
        let waits: Vec<(String, String)> = e.cells.iter().flat_map(|c| c.waits.iter().map(move |w| (format!("{}_{}", c.name, w.name), format!("{}.{}", c.name, w.name)))).collect();
        writeln!(out, "/// The waits of the cells: `CELL_W`.\nenum class Wait : std::uint32_t {{ {} }};", enumerate(&waits.iter().map(|w| w.0.clone()).collect::<Vec<_>>())).unwrap();
        out.push_str("/// The names a trace writes: `CELL.W`.\n");
        table(&mut out, "const char * wait_names", waits.iter().map(|w| q(&w.1)).collect());
        out.push_str("/// How a wait ended: its predicate held, its deadline passed, or a stop it names was stopped.\nenum class Woke : std::uint8_t { ready = 0, timed_out = 1, stopped = 2 };\ninline constexpr const char * woke_names[] = { \"ready\", \"timed_out\", \"stopped\" };\n");
    }
    if !e.params.is_empty() {
        out.push_str("\n/// The params the cells read, at the values the model declares.\nnamespace param\n{\n");
        for (name, ty, value) in &e.params {
            let text = crate::lexer::render(value);
            let ok = match ty.as_str() {
                "bool" => text == "true" || text == "false",
                _ => text.replace('_', "").trim_end_matches(char::is_alphabetic).trim_end_matches(char::is_numeric).is_empty() || text.parse::<u64>().is_ok(),
            };
            let digits: String = text.replace('_', "").chars().take_while(char::is_ascii_digit).collect();
            let Some(t) = Ty::read(ty) else { return Err(format!("param `{name}` is read by a cell, so it is a `bool` or `u8` .. `u64`")) };
            if !ok || (t != Ty::Bool && digits.is_empty()) {
                return Err(format!("param `{name}` is read by a cell, and its value `{text}` is not a literal the header can hold"));
            }
            let v = if t == Ty::Bool { text } else { format!("{digits}ULL") };
            writeln!(out, "inline constexpr {} {name} = {v};", t.cpp()).unwrap();
        }
        out.push_str("}\n");
    }
    // The Host.
    out.push_str("\n/// A Host that writes nothing: every refusal aborts.\nstruct Aborting\n{\n");
    if !transitions.is_empty() {
        out.push_str("    static void refused(Transition) noexcept\n    {\n    }\n");
    }
    if guarded || e.cells.iter().any(|c| !c.waits.is_empty()) {
        out.push_str("    static void unguarded(Cell) noexcept\n    {\n    }\n");
    }
    out.push_str("    static void outlived(Anchor, const char *) noexcept\n    {\n    }\n");
    if !effects.is_empty() {
        out.push_str("    static void begin(Effect, const std::uint64_t *, std::size_t) noexcept\n    {\n    }\n    static void end(Effect) noexcept\n    {\n    }\n");
    }
    if !budgets.is_empty() {
        out.push_str("    static void over_budget(Budget, std::uint64_t, std::uint64_t) noexcept\n    {\n    }\n");
    }
    out.push_str("};\n");
    if !anchors.is_empty() {
        out.push_str(ANCHORS);
    }
    if waits {
        out.push_str(WAITS);
    }
    if !budgets.is_empty() {
        out.push_str(BUDGETS);
        for (c, b) in &budgets {
            budget(&mut out, c, b);
        }
        out.push_str("}\n");
    }
    out.push_str("\nnamespace cell\n{\n");
    // The atomic cells first: a guarded cell's wait may read one.
    for c in e.cells.iter().filter(|c| c.guarded.is_none()).chain(e.cells.iter().filter(|c| c.guarded.is_some())) {
        cell(&mut out, c, e, program, locks_include.is_some());
    }
    out.push_str("}\n");
    // After the cells: a counted effect takes its cell.
    if !effects.is_empty() {
        out.push_str(EFFECTS);
        for (ef, args) in &effects {
            let counted = e.cells.iter().find_map(|c| c.transitions.iter().find(|t| t.counts.as_deref() == Some(ef.name.as_str())).map(|t| (c.name.as_str(), t.name.as_str())));
            effect(&mut out, ef, args, locks_include.is_some(), counted);
        }
    }
    out.push_str("}\n\n");
    for c in &e.cells {
        let member = c.host.as_ref().map_or(c.name.clone(), |h| if h.1.is_empty() { c.name.clone() } else { h.1.clone() });
        match &c.guarded {
            None => writeln!(out, "#define DANGER_CELL_{}(Host) ::danger::host::cell::{}<Host> {member}", c.name, c.name).unwrap(),
            Some(m) => {
                let same = program.discipline.class.get(m).filter(|(class, _)| c.host.as_ref().and_then(|h| h.0.as_ref()) == Some(class));
                let init = same.map(|(_, mm)| format!("{{{mm}}}")).unwrap_or_default();
                writeln!(out, "#define DANGER_CELL_{}(Host, Mutex) ::danger::host::cell::{}<Host, Mutex> {member}{init}", c.name, c.name).unwrap();
            }
        }
    }
    for a in &e.anchors {
        let member = a.host.as_ref().map_or(a.name.clone(), |h| if h.1.is_empty() { a.name.clone() } else { h.1.clone() });
        writeln!(out, "#define DANGER_ANCHOR_{}(Host) ::danger::host::Anchored<::danger::host::Anchor::{}, Host> {member}", a.name, a.name).unwrap();
    }
    for st in &e.stops {
        let member = st.host.as_ref().map_or(st.name.clone(), |h| if h.1.is_empty() { st.name.clone() } else { h.1.clone() });
        writeln!(out, "#define DANGER_STOP_{}(Host) ::danger::host::StopSource<::danger::host::Stop::{}, Host> {member}", st.name, st.name).unwrap();
    }
    Ok(out)
}

const HEAD_COMMENT: &str = "//
// Each cell of the model is danger::host::cell::NAME<Host> (an atomic cell) or NAME<Host, Mutex> (a cell
// `guarded by` a mutex, Mutex being the danger::locks::Mutex of that lock). It holds the cell's vars and
// nothing else changes them: a getter per var and snapshot() read them; void T(args) takes the
// transition T, and when its guard is false calls Host::refused(Transition::CELL_T) and aborts if that
// returns; bool try_T(args) returns false instead. A guarded cell's members take the mutex the caller
// holds (`Mutex & held`, DANGER_HOST_REQUIRES(held)), check that this thread holds it through
// danger::locks::Held (else Host::unguarded(Cell), then abort), notify the cell's condition variable in
// the transitions that say `notifies`, and wait for the model's predicates: wait_W(held, args) and
// wait_W_until(held, deadline, args) -> bool. DANGER_CELL_NAME(Host[, Mutex]) declares the member the
// cell's #[host] names.
//
// danger::host::Anchored<Anchor::A, Host> is a resource tasks and jobs capture: release() (or its
// destructor) with a user left calls Host::outlived(A, the user's name), then aborts.
// danger::host::Task<Work::T, Host, Holder> wraps a task holder (BackgroundSchedulePoolTaskHolder):
// task->activate(), ->activateAndSchedule(), ->schedule(), ->scheduleAfter(ms), ->deactivate(); while
// active it is a user of each anchor it captures, and its destructor deactivates it.
// danger::host::Job<Work::J, Host> is a token a job's closure captures by value: a user until the
// closure is destroyed. Both are constructed with the anchors the model says they capture, in order.
//
// danger::host::StopSource<Stop::S, Host> is a `stop S;`: stop() ends every wait `unless S`, now and later, which
// then returns false ([[nodiscard]] bool wait_W(.., stops.., ..), wait_W_until(.., deadline, stops.., ..)). An
// atomic cell's waits take no mutex and are woken by its `notifies` transitions.
//
// danger::host::effect::E<Host>(perform, args..) performs the effect E: Host::begin(Effect::E, args, count), then
// perform(const Performing<Effect::E> &, args..), the host's implementation, whose token only this call makes,
// then Host::end(Effect::E) as it returns or throws. An effect a transition `counts` takes the cell first:
// effect::E<Host>(cell, perform, args..) takes that transition, then records the begin.
//
// danger::host::budget::B is a `budget B: COUNTER <= BOUND;` of a cell: count(cell), bound(cell), within(snapshot).
// Each transition that changes what it reads checks it, and over its bound calls Host::over_budget(B, count,
// bound), then aborts unless NDEBUG is defined (or as Host::abort_over_budget, when the Host declares it).
//
// A Host is a class with the static functions its model needs:
//
//   static void refused(Transition transition);                may throw: nothing was changed
//   static void unguarded(Cell cell);                          may throw: a guarded cell used without its mutex,
//                                                              or a wait with no deadline under a leveled lock
//   static void outlived(Anchor anchor, const char * user) noexcept;   from a destructor: log and return
//   static void begin(Effect effect, const std::uint64_t * args, std::size_t count) noexcept;   an effect begins
//   static void end(Effect effect) noexcept;                   it returned or threw
//   static void over_budget(Budget budget, std::uint64_t count, std::uint64_t bound) noexcept;   a count over its bound
//
// and, if it traces them, any of
//
//   static void waiting(Wait wait, const void * cell) noexcept;            before each sleep, under the wake mutex
//   static void woke(Wait wait, const void * cell, Woke how) noexcept;     as a wait returns
//   static void notified(Cell cell, const void * cell_address) noexcept;   after a transition notifies
//   static void stopped(Stop stop, const void * source) noexcept;          at the first stop()
//
// danger::host::Aborting writes nothing, and every refusal aborts.
";

const EFFECTS: &str = r#"
/// That effect E's begin event is recorded: only Perform<E, Host> makes one, and a host's implementation of E takes
/// one (`const Performing<E> &`), so the implementation runs only inside the call that traces it.
template <Effect E>
class Performing
{
public:
    static constexpr Effect id = E;

    Performing(const Performing &) = delete;
    Performing & operator=(const Performing &) = delete;
    ~Performing() = default;

private:
    Performing() noexcept = default;

    template <Effect, class>
    friend struct Perform;
};

/// Effect E performed: Perform<E, Host>::call(implementation, args..), or danger::host::effect::E<Host>(..).
template <Effect E, class Host>
struct Perform;

namespace detail
{
/// E's end event, as the call leaves its scope: when it returns and when it throws.
template <Effect E, class Host>
class Ending
{
public:
    Ending() noexcept = default;
    Ending(const Ending &) = delete;
    Ending & operator=(const Ending &) = delete;
    ~Ending() { Host::end(E); }
};
}
"#;

const BUDGETS: &str = r#"
namespace detail
{
/// A budget over its bound: the Host hears it, and a debug build (or a Host that says so) aborts.
template <class Host>
void over_budget(Budget budget, std::uint64_t count, std::uint64_t bound) noexcept
{
    Host::over_budget(budget, count, bound);
    if constexpr (requires { Host::abort_over_budget; })
    {
        if (Host::abort_over_budget)
            std::abort();
    }
    else
    {
#if !defined(NDEBUG)
        std::abort();
#endif
    }
}
}

namespace budget
{
"#;

const WAITS: &str = r#"
namespace detail
{
/// What a waiter of one cell sleeps on: a leaf mutex and a condition variable. A waiter checks its predicate and its
/// stops under the mutex and sleeps in one step; whatever changes them takes the mutex before it notifies, so no
/// notify falls between the check and the sleep.
struct Waker
{
    std::mutex mutex;
    std::condition_variable cv;

    void wake_all() noexcept
    {
        {
            std::lock_guard<std::mutex> g(mutex);
        }
        cv.notify_all();
    }

    void wake_one() noexcept
    {
        {
            std::lock_guard<std::mutex> g(mutex);
        }
        cv.notify_one();
    }
};

/// A wait in progress that a stop source can end: on the waiter's stack, linked into the source.
struct Registration
{
    Waker * waker = nullptr;
    Registration * prev = nullptr;
    Registration * next = nullptr;
};

/// What every StopSource is: a flag that stays set, and the waits it must wake.
class Stoppable
{
public:
    Stoppable() noexcept = default;
    Stoppable(const Stoppable &) = delete;
    Stoppable & operator=(const Stoppable &) = delete;

    bool stopped() const noexcept { return danger_flag.load(std::memory_order_seq_cst); }

    void enter(Registration & r, Waker & waker) noexcept
    {
        std::lock_guard<std::mutex> g(danger_registry);
        r.waker = &waker;
        r.prev = nullptr;
        r.next = danger_head;
        if (danger_head)
            danger_head->prev = &r;
        danger_head = &r;
    }

    void leave(Registration & r) noexcept
    {
        std::lock_guard<std::mutex> g(danger_registry);
        if (r.prev)
            r.prev->next = r.next;
        else
            danger_head = r.next;
        if (r.next)
            r.next->prev = r.prev;
    }

protected:
    ~Stoppable() = default;

    /// Sets the flag, then wakes every registered wait under its cell's wake mutex. True the first time.
    bool request() noexcept
    {
        if (danger_flag.exchange(true, std::memory_order_seq_cst))
            return false;
        std::lock_guard<std::mutex> g(danger_registry);
        for (Registration * r = danger_head; r; r = r->next)
            r->waker->wake_all();
        return true;
    }

private:
    std::atomic<bool> danger_flag{false};
    std::mutex danger_registry;
    Registration * danger_head = nullptr;
};

/// The lock an atomic cell's wait holds: none.
struct Unlocked
{
    static void unlock() noexcept {}
    static void lock() noexcept {}
};

/// No deadline.
struct Forever
{
};

template <class Host>
void waiting(Wait wait, const void * identity) noexcept
{
    if constexpr (requires { Host::waiting(wait, identity); })
        Host::waiting(wait, identity);
}

template <class Host>
void woke(Wait wait, const void * identity, Woke how) noexcept
{
    if constexpr (requires { Host::woke(wait, identity, how); })
        Host::woke(wait, identity, how);
}

template <class Host>
void notified(Cell cell, const void * identity) noexcept
{
    if constexpr (requires { Host::notified(cell, identity); })
        Host::notified(cell, identity);
}

/// A wait of a cell: until `pred()` holds, one of `stops` is stopped, or `deadline` passes. `pred` and the stops are
/// checked under `waker.mutex` (and `held`, for a guarded cell), and `held` is let go only while it sleeps.
template <class Host, class Lockable, std::size_t N, class Pred, class Deadline>
Woke await(Wait wait, const void * identity, Waker & waker, Lockable & held, const std::array<Stoppable *, N> & stops, Pred && pred, const Deadline & deadline)
    DANGER_HOST_NO_THREAD_SAFETY
{
    std::array<Registration, N> registered{};
    for (std::size_t k = 0; k < N; ++k)
        stops[k]->enter(registered[k], waker);
    auto any_stopped = [&]() noexcept
    {
        for (const Stoppable * s : stops)
            if (s->stopped())
                return true;
        return false;
    };
    Woke how = Woke::ready;
    while (true)
    {
        std::unique_lock<std::mutex> w(waker.mutex);
        if (pred())
        {
            how = Woke::ready;
            break;
        }
        if (any_stopped())
        {
            how = Woke::stopped;
            break;
        }
        waiting<Host>(wait, identity);
        held.unlock();
        bool timed_out = false;
        if constexpr (std::is_same_v<Deadline, Forever>)
            waker.cv.wait(w);
        else
            timed_out = waker.cv.wait_until(w, deadline) == std::cv_status::timeout;
        w.unlock();
        held.lock();
        if (timed_out)
        {
            std::lock_guard<std::mutex> g(waker.mutex);
            how = pred() ? Woke::ready : any_stopped() ? Woke::stopped : Woke::timed_out;
            break;
        }
    }
    for (std::size_t k = 0; k < N; ++k)
        stops[k]->leave(registered[k]);
    woke<Host>(wait, identity, how);
    return how;
}
}

/// `stop S;`: a cancellation source (a query killed while it waits) or a shutdown (every waiter). stop() sets it for
/// good and wakes every wait that names it, now and later: each returns false. Make one per query, or one per server.
template <Stop S, class Host>
class StopSource : public detail::Stoppable
{
public:
    static constexpr Stop id = S;

    StopSource() noexcept = default;
    StopSource(const StopSource &) = delete;
    StopSource & operator=(const StopSource &) = delete;
    ~StopSource() = default;

    void stop() noexcept
    {
        if (request())
        {
            if constexpr (requires { Host::stopped(S, static_cast<const void *>(this)); })
                Host::stopped(S, static_cast<const void *>(this));
        }
    }
};
"#;

const ANCHORS: &str = "
namespace detail
{
/// The users of one anchor: how many of each task and job hold it now.
class Users
{
public:
    explicit Users(Anchor anchor_) noexcept : danger_anchor(anchor_) {}
    Users(const Users &) = delete;
    Users & operator=(const Users &) = delete;
    ~Users() = default;

    Anchor anchor() const noexcept { return danger_anchor; }

    /// A user begins. False when the anchor is released already: the user is counted all the same.
    bool enter(Work work) noexcept
    {
        danger_counts[static_cast<std::size_t>(work)].fetch_add(1, std::memory_order_seq_cst);
        return !danger_released.load(std::memory_order_seq_cst);
    }

    void leave(Work work) noexcept { danger_counts[static_cast<std::size_t>(work)].fetch_sub(1, std::memory_order_seq_cst); }

    bool released() const noexcept { return danger_released.load(std::memory_order_seq_cst); }

    std::uint64_t users() const noexcept
    {
        std::uint64_t n = 0;
        for (const auto & c : danger_counts)
            n += c.load(std::memory_order_seq_cst);
        return n;
    }

protected:
    /// Marks it released: the name of a task or job that still uses it, or nullptr.
    const char * close() noexcept
    {
        if (danger_released.exchange(true, std::memory_order_seq_cst))
            return nullptr;
        for (std::size_t k = 0; k < work_count; ++k)
            if (danger_counts[k].load(std::memory_order_seq_cst) != 0)
                return work_names[k];
        return nullptr;
    }

private:
    Anchor danger_anchor;
    std::atomic<bool> danger_released{false};
    std::atomic<std::uint32_t> danger_counts[work_count == 0 ? 1 : work_count] = {};
};
}

/// `anchor A;`: a resource that tasks and jobs capture. `release A;` is release(), or the destructor.
template <Anchor A, class Host>
class Anchored : public detail::Users
{
public:
    static constexpr Anchor id = A;

    Anchored() noexcept : detail::Users(A) {}
    Anchored(const Anchored &) = delete;
    Anchored & operator=(const Anchored &) = delete;
    ~Anchored() { release(); }

    /// From here nothing may use it: a user left calls Host::outlived, then aborts.
    void release() noexcept
    {
        if (const char * user = close())
        {
            Host::outlived(A, user);
            std::abort();
        }
    }
};

/// A task of the model over its holder: a user of each anchor it captures while it is active.
template <Work W, class Host, class Holder>
class Task
{
    static_assert(work_is_task[static_cast<std::size_t>(W)], \"Task<W, ..> names a `task` of the model; a `job` is a Job\");

public:
    static constexpr Work id = W;
    static constexpr std::size_t captured = capture_count[static_cast<std::size_t>(W)];

    template <Anchor... As>
    explicit Task(Holder holder_, Anchored<As, Host> &... anchors)
        : danger_holder(std::move(holder_)), danger_users{static_cast<detail::Users *>(&anchors)...}
    {
        static_assert(captures_exactly<W, As...>(), \"a task is constructed with the anchors the model says it captures, in order\");
        enter();
    }
    Task(const Task &) = delete;
    Task & operator=(const Task &) = delete;
    ~Task() { deactivate(); }

    /// `task->schedule()`, as with the holder.
    Task * operator->() noexcept { return this; }

    decltype(auto) activate()
    {
        if (!danger_active.exchange(true, std::memory_order_seq_cst))
            enter();
        return danger_holder->activate();
    }

    decltype(auto) activateAndSchedule()
    {
        if (!danger_active.exchange(true, std::memory_order_seq_cst))
            enter();
        return danger_holder->activateAndSchedule();
    }

    decltype(auto) schedule() { return danger_holder->schedule(); }

    template <class... Args>
    decltype(auto) scheduleAfter(Args &&... args)
    {
        return danger_holder->scheduleAfter(std::forward<Args>(args)...);
    }

    /// Waits for a run in progress, as the holder's does; then it uses its anchors no more.
    void deactivate()
    {
        if (danger_holder)
            danger_holder->deactivate();
        if (danger_active.exchange(false, std::memory_order_seq_cst))
            leave();
    }

    bool active() const noexcept { return danger_active.load(std::memory_order_seq_cst); }
    Holder & holder() noexcept { return danger_holder; }

private:
    void enter() noexcept
    {
        for (detail::Users * u : danger_users)
        {
            if (!u->enter(W))
            {
                Host::outlived(u->anchor(), work_names[static_cast<std::size_t>(W)]);
                std::abort();
            }
        }
    }

    void leave() noexcept
    {
        for (detail::Users * u : danger_users)
            u->leave(W);
    }

    Holder danger_holder;
    std::array<detail::Users *, captured> danger_users;
    std::atomic<bool> danger_active{true};
};

/// A job of the model: a token its closure captures by value, a user of each anchor it captures
/// until the closure (every copy of it) is destroyed.
template <Work W, class Host>
class Job
{
    static_assert(!work_is_task[static_cast<std::size_t>(W)], \"Job<W, ..> names a `job` of the model; a `task` is a Task\");

public:
    static constexpr Work id = W;
    static constexpr std::size_t captured = capture_count[static_cast<std::size_t>(W)];

    template <Anchor... As>
    explicit Job(Anchored<As, Host> &... anchors) : danger_users{static_cast<detail::Users *>(&anchors)...}
    {
        static_assert(captures_exactly<W, As...>(), \"a job is constructed with the anchors the model says it captures, in order\");
        enter();
    }
    Job(const Job & other) noexcept : danger_users(other.danger_users) { enter(); }
    Job(Job && other) noexcept : danger_users(other.danger_users) { enter(); }
    Job & operator=(const Job &) = delete;
    Job & operator=(Job &&) = delete;
    ~Job()
    {
        for (detail::Users * u : danger_users)
            u->leave(W);
    }

private:
    void enter() noexcept
    {
        for (detail::Users * u : danger_users)
        {
            if (!u->enter(W))
            {
                Host::outlived(u->anchor(), work_names[static_cast<std::size_t>(W)]);
                std::abort();
            }
        }
    }

    std::array<detail::Users *, captured> danger_users;
};
";

fn cell(out: &mut String, c: &Cell, e: &Emitted, program: &crate::ast::Program, locks_checked: bool) {
    let name = &c.name;
    let host = c.host.as_ref().map(|h| match &h.0 {
        Some(class) => format!(" ({class}::{})", if h.1.is_empty() { name } else { &h.1 }),
        None => format!(" ({})", h.1),
    });
    let kind = match (&c.guarded, c.words) {
        (Some(m), _) => format!("guarded by `{m}`"),
        (None, 1) => "one atomic word".to_string(),
        (None, k) => format!("{k} words under a leaf mutex"),
    };
    writeln!(out, "/// `{name}`{}: {kind}.", host.unwrap_or_default()).unwrap();
    let guarded = c.guarded.is_some();
    let packed = !guarded && c.words == 1;
    if guarded {
        writeln!(out, "template <class Host, class Mutex>\nclass {name}\n{{").unwrap();
        let m = c.guarded.as_deref().unwrap();
        let _ = program;
        writeln!(out, "    static_assert(Mutex::lock_id == ::danger::locks::Lock::{m}, \"cell `{name}` is guarded by `{m}`\");\n").unwrap();
    } else {
        writeln!(out, "template <class Host>\nclass {name}\n{{").unwrap();
    }
    out.push_str("public:\n");
    writeln!(out, "    static constexpr Cell id = Cell::{name};\n").unwrap();
    out.push_str("    struct Snapshot\n    {\n");
    for v in &c.vars {
        writeln!(out, "        {} {};", v.ty.cpp(), v.name).unwrap();
    }
    out.push_str("    };\n\n");
    if guarded {
        writeln!(out, "    explicit {name}(Mutex & mutex) noexcept : danger_mutex(&mutex) {{}}").unwrap();
    } else {
        writeln!(out, "    {name}() noexcept = default;").unwrap();
    }
    writeln!(out, "    {name}(const {name} &) = delete;\n    {name} & operator=(const {name} &) = delete;\n    ~{name}() = default;\n").unwrap();
    let held = if guarded { "Mutex & held" } else { "" };
    let req = if guarded { " DANGER_HOST_REQUIRES(held)" } else { "" };
    let check = if guarded { "        danger_check(held);\n" } else { "" };
    let noexcept = if packed { " noexcept" } else { "" };
    // Reads.
    for v in &c.vars {
        let pass = if guarded { "held" } else { "" };
        writeln!(out, "    {} {}({held}) const{noexcept}{req} {{ return snapshot({pass}).{}; }}", v.ty.cpp(), v.name, v.name).unwrap();
    }
    writeln!(out, "\n    Snapshot snapshot({held}) const{noexcept}{req}\n    {{").unwrap();
    if packed {
        out.push_str("        return danger_decode(danger_word.load(std::memory_order_seq_cst));\n    }\n");
    } else if guarded {
        out.push_str(check);
        out.push_str("        return danger_state;\n    }\n");
    } else {
        out.push_str("        std::lock_guard<std::mutex> lock(danger_backing);\n        return danger_state;\n    }\n");
    }
    // Transitions.
    for t in &c.transitions {
        let mut params: Vec<String> = Vec::new();
        if guarded {
            params.push("Mutex & held".into());
        }
        params.extend(t.args.iter().map(|a| format!("{} {}", a.ty.cpp(), a.name)));
        let mut pass: Vec<String> = Vec::new();
        if guarded {
            pass.push("held".into());
        }
        pass.extend(t.args.iter().map(|a| a.name.clone()));
        let (params, pass) = (params.join(", "), pass.join(", "));
        let tn = &t.name;
        writeln!(out, "\n    /// `{name}.{tn}`: calls Host::refused when its guard is false, then aborts.").unwrap();
        writeln!(
            out,
            "    void {tn}({params}){req}\n    {{\n        if (!try_{tn}({pass}))\n        {{\n            Host::refused(Transition::{name}_{tn});\n            std::abort();\n        }}\n    }}\n"
        )
        .unwrap();
        writeln!(out, "    bool try_{tn}({params}){noexcept}{req}\n    {{").unwrap();
        let arg = |n: &str| {
            if c.var(n).is_some() {
                format!("danger_old.{n}")
            } else if t.args.iter().any(|a| a.name == n) {
                n.to_string()
            } else {
                param_of(n)
            }
        };
        let guard = t.guard.as_ref().map(|g| g.cpp(&arg, &|_, _| String::new()));
        let unused: Vec<&str> = t.args.iter().map(|a| a.name.as_str()).filter(|a| !uses(t, a)).collect();
        let indent = if packed { "            " } else { "        " };
        if packed {
            out.push_str("        std::uint64_t danger_seen = danger_word.load(std::memory_order_seq_cst);\n        while (true)\n        {\n");
        } else if guarded {
            out.push_str(check);
        } else {
            out.push_str("        std::lock_guard<std::mutex> lock(danger_backing);\n");
        }
        for a in unused {
            writeln!(out, "{indent}static_cast<void>({a});").unwrap();
        }
        let old = if packed { "danger_decode(danger_seen)" } else { "danger_state" };
        writeln!(out, "{indent}const Snapshot danger_old = {old};").unwrap();
        if let Some(g) = guard {
            writeln!(out, "{indent}if (!({g}))\n{indent}    return false;").unwrap();
        }
        writeln!(out, "{indent}Snapshot danger_next = danger_old;").unwrap();
        stmts(&t.body, &arg, c, indent, out);
        // A notify takes the cell's wake mutex after the change, so a waiter that checked before it is asleep.
        let notify = |indent: &str| match t.notifies {
            Some(all) => format!("{indent}danger_waker.wake_{}();\n{indent}::danger::host::detail::notified<Host>(Cell::{name}, this);\n", if all { "all" } else { "one" }),
            None => String::new(),
        };
        // The budgets this transition can change, checked on the state it stores.
        let mut changed = Vec::new();
        assigned_vars(&t.body, &mut changed);
        let checks = |indent: &str| {
            let mut s = String::new();
            for b in c.budgets.iter().filter(|b| b.reads().iter().any(|r| changed.contains(r))) {
                let n = &b.name;
                writeln!(s, "{indent}if (!budget::{n}::within(danger_next))\n{indent}    ::danger::host::detail::over_budget<Host>(Budget::{n}, budget::{n}::count_of(danger_next), budget::{n}::bound_of(danger_next));").unwrap();
            }
            s
        };
        if packed {
            writeln!(out, "{indent}if (danger_word.compare_exchange_weak(danger_seen, danger_encode(danger_next), std::memory_order_seq_cst, std::memory_order_seq_cst))\n{indent}{{\n{}{}{indent}    return true;\n{indent}}}\n        }}\n    }}", notify(&format!("{indent}    ")), checks(&format!("{indent}    "))).unwrap();
        } else {
            writeln!(out, "{indent}danger_state = danger_next;").unwrap();
            out.push_str(&notify(indent));
            out.push_str(&checks(indent));
            writeln!(out, "{indent}return true;\n    }}").unwrap();
        }
    }
    // Waits.
    for w in &c.waits {
        // Only the cells this wait's predicate reads: a parameter another wait of the cell needs would be unused here
        // (-Wunused-parameter).
        let others = w.reads_of_others();
        let mut params: Vec<String> = w.unless.iter().map(|u| format!("StopSource<Stop::{u}, Host> & {u}")).collect();
        params.extend(others.iter().map(|o| format!("const {o}<Host> & {o}_cell")));
        params.extend(w.args.iter().map(|a| format!("{} {}", a.ty.cpp(), a.name)));
        let extra = if params.is_empty() { String::new() } else { format!(", {}", params.join(", ")) };
        let arg = |n: &str| {
            if c.var(n).is_some() {
                format!("danger_state.{n}")
            } else if w.args.iter().any(|a| a.name == n) {
                n.to_string()
            } else {
                param_of(n)
            }
        };
        let other = |o: &str, v: &str| format!("{o}_cell.{v}()");
        let pred = w.pred.cpp(&arg, &other);
        // An atomic cell's predicate reads the word once, under the wake mutex.
        let lambda = if guarded { format!("[&]() noexcept {{ return {pred}; }}") } else { format!("[&]() noexcept {{ const Snapshot danger_state = snapshot(); return {pred}; }}") };
        let wn = &w.name;
        let stoppable = !w.unless.is_empty();
        let stops = format!("std::array<::danger::host::detail::Stoppable *, {}>{{{}}}", w.unless.len(), w.unless.iter().map(|u| format!("&{u}")).collect::<Vec<_>>().join(", "));
        let (held, head, lock) = if guarded {
            ("Mutex & held", " DANGER_HOST_REQUIRES(held)", "held")
        } else {
            ("", "", "danger_unlocked")
        };
        let first = |rest: &str| if guarded { format!("Mutex & held{rest}") } else { rest.trim_start_matches(", ").to_string() };
        let _ = held;
        let setup = |timed: bool| {
            let mut s = String::new();
            if guarded {
                s.push_str("        danger_check(held);\n");
                if !timed {
                    s.push_str("        danger_untimed(held);\n");
                }
            } else {
                if !timed && locks_checked {
                    s.push_str("        danger_untimed();\n");
                }
                s.push_str("        ::danger::host::detail::Unlocked danger_unlocked;\n");
            }
            s
        };
        let call = |deadline: &str| format!("::danger::host::detail::await<Host>(Wait::{name}_{wn}, this, danger_waker, {lock}, {stops}, {lambda}, {deadline})");
        let until = if stoppable { format!(", or a stop of `{}`", w.unless.join("`, `")) } else { String::new() };
        writeln!(out, "\n    /// `{name}.wait_{wn}`: until `{pred}`{until}.").unwrap();
        if stoppable {
            writeln!(out, "    /// True when the predicate holds as it returns; false: a stop ended it.").unwrap();
            writeln!(out, "    [[nodiscard]] bool wait_{wn}({}){head}\n    {{\n{}        return {} == Woke::ready;\n    }}\n", first(&extra), setup(false), call("::danger::host::detail::Forever{}")).unwrap();
        } else {
            writeln!(out, "    void wait_{wn}({}){head}\n    {{\n{}        static_cast<void>({});\n    }}\n", first(&extra), setup(false), call("::danger::host::detail::Forever{}")).unwrap();
        }
        let nodiscard = if stoppable { "[[nodiscard]] " } else { "" };
        writeln!(
            out,
            "    /// True when the predicate holds as it returns; false: the deadline passed{}.\n    template <class Clock, class Duration>\n    {nodiscard}bool wait_{wn}_until({}){head}\n    {{\n{}        return {} == Woke::ready;\n    }}",
            if stoppable { ", or a stop ended it" } else { "" },
            first(&format!(", const std::chrono::time_point<Clock, Duration> & deadline{extra}")),
            setup(true),
            call("deadline")
        )
        .unwrap();
    }
    out.push_str("\nprivate:\n");
    let inits: Vec<String> = c.vars.iter().map(init_of).collect();
    let untimed = !c.waits.is_empty();
    if guarded && untimed {
        out.push_str("    void danger_untimed(const Mutex & held) const\n    {\n        // A wait with no deadline may not end: the model refuses it under a leveled lock other than the one it releases.\n        if (::danger::locks::Held::leveled_besides(&held))\n        {\n");
        writeln!(out, "            Host::unguarded(Cell::{name});\n            std::abort();\n        }}\n    }}\n").unwrap();
    }
    if !guarded && untimed && locks_checked {
        out.push_str("    static void danger_untimed()\n    {\n        // A wait with no deadline may not end: the model refuses it under a leveled lock.\n        if (::danger::locks::Held::leveled_besides(nullptr))\n        {\n");
        writeln!(out, "            Host::unguarded(Cell::{name});\n            std::abort();\n        }}\n    }}\n").unwrap();
    }
    if c.has_condvar() {
        out.push_str("    ::danger::host::detail::Waker danger_waker;\n");
    }
    if packed {
        out.push_str("    static constexpr Snapshot danger_decode(std::uint64_t w) noexcept\n    {\n        return Snapshot{");
        out.push_str(&c.vars.iter().map(|v| decode(v, "w")).collect::<Vec<_>>().join(", "));
        out.push_str("};\n    }\n\n    static constexpr std::uint64_t danger_encode(const Snapshot & s) noexcept\n    {\n        return ");
        let parts: Vec<String> = c
            .vars
            .iter()
            .map(|v| {
                let x = format!("static_cast<std::uint64_t>(s.{})", v.name);
                if v.shift == 0 {
                    x
                } else {
                    format!("({x} << {}U)", v.shift)
                }
            })
            .collect();
        out.push_str(&parts.join(" | "));
        writeln!(out, ";\n    }}\n\n    std::atomic<std::uint64_t> danger_word{{danger_encode(Snapshot{{{}}})}};", inits.join(", ")).unwrap();
    } else {
        if guarded {
            out.push_str(
                "    void danger_check(const Mutex & held) const\n    {\n        if (&held != danger_mutex || !::danger::locks::Held::holds(&held))\n        {\n",
            );
            writeln!(out, "            Host::unguarded(Cell::{name});\n            std::abort();\n        }}\n    }}\n").unwrap();
            out.push_str("    const Mutex * danger_mutex;\n");
        } else {
            out.push_str("    mutable std::mutex danger_backing;\n");
        }
        writeln!(out, "    Snapshot danger_state{{{}}};", inits.join(", ")).unwrap();
    }
    out.push_str("};\n\n");
    let _ = e;
}

/// `effect E(a: T, ..) by S.act ..;`: Perform<Effect::E, Host>::call(perform, a, ..) records E's begin with its
/// arguments, then calls `perform(const Performing<Effect::E> &, a, ..)`, the host's implementation, and records E's end when
/// it returns or throws. A blocking effect first asks the locks header whether a held lock may be held across it.
fn effect(out: &mut String, ef: &crate::ast::Effect, args: &[(String, Ty)], locks: bool, counted: Option<(&str, &str)>) {
    let name = &ef.name;
    // A counted effect's call takes the counting cell first, and takes its transition before the begin.
    let (counter, counter_arg, count) = match counted {
        Some((c, t)) => (format!("cell::{c}<Host> & danger_counter, "), "danger_counter, ".to_string(), format!("        danger_counter.{t}();\n")),
        None => (String::new(), String::new(), String::new()),
    };
    let params: Vec<String> = args.iter().map(|(n, t)| format!("{} {n}", t.cpp())).collect();
    let pass: Vec<String> = args.iter().map(|(n, _)| n.clone()).collect();
    let extra = if params.is_empty() { String::new() } else { format!(", {}", params.join(", ")) };
    let passed = if pass.is_empty() { String::new() } else { format!(", {}", pass.join(", ")) };
    let declared = format!(
        "effect {name}({}){} by {}.{}{}",
        ef.params.iter().map(|(n, t)| format!("{n}: {}", crate::lexer::render(t))).collect::<Vec<_>>().join(", "),
        ef.ret.as_ref().map(|r| format!(" -> {}", crate::lexer::render(r))).unwrap_or_default(),
        ef.spec,
        ef.action,
        if ef.blocking { " blocking" } else { "" }
    );
    writeln!(out, "\n/// `{declared}`").unwrap();
    if let Some((c, t)) = counted {
        writeln!(out, "/// Counted by `{c}.{t}`: the call takes that transition first.").unwrap();
    }
    writeln!(out, "template <class Host>\nstruct Perform<Effect::{name}, Host>\n{{\n    template <class F>\n    static decltype(auto) call({counter}F && danger_perform{extra})\n    {{").unwrap();
    out.push_str(&count);
    if ef.blocking && locks {
        writeln!(
            out,
            "        if constexpr (requires {{ Host::held_across(::danger::locks::Lock{{}}, ::danger::locks::Effect::{name}); }})\n            ::danger::locks::blocking<Host>(::danger::locks::Effect::{name});"
        )
        .unwrap();
    }
    if args.is_empty() {
        writeln!(out, "        Host::begin(Effect::{name}, nullptr, 0);").unwrap();
    } else {
        let values: Vec<String> = args.iter().map(|(n, _)| format!("static_cast<std::uint64_t>({n})")).collect();
        writeln!(out, "        const std::uint64_t danger_args[] = {{{}}};\n        Host::begin(Effect::{name}, danger_args, {});", values.join(", "), args.len()).unwrap();
    }
    writeln!(out, "        detail::Ending<Effect::{name}, Host> danger_end;\n        const Performing<Effect::{name}> danger_token;\n        return std::forward<F>(danger_perform)(danger_token{passed});\n    }}\n}};").unwrap();
    writeln!(
        out,
        "\nnamespace effect\n{{\ntemplate <class Host, class F>\ndecltype(auto) {name}({counter}F && danger_perform{extra})\n{{\n    return Perform<Effect::{name}, Host>::call({counter_arg}std::forward<F>(danger_perform){passed});\n}}\n}}"
    )
    .unwrap();
}

/// `budget B: V <= BOUND;` of cell `c`: danger::host::budget::B, which reads a snapshot of the cell or the cell.
fn budget(out: &mut String, c: &Cell, b: &crate::parser::cells::Budget) {
    let arg = |n: &str| if c.var(n).is_some() { format!("s.{n}") } else { param_of(n) };
    let bound = b.bound.cpp(&arg, &|_, _| String::new());
    let (name, cell, op) = (&b.name, &c.name, b.op());
    writeln!(out, "/// `budget {name}: {} {op} {};` of cell `{cell}`.\nstruct {name}\n{{", b.counter, b.bound.danger(&|n: &str| n.to_string(), &|_, _| String::new())).unwrap();
    writeln!(out, "    static constexpr Budget id = Budget::{name};\n    static constexpr Cell cell = Cell::{cell};\n    /// `<` rather than `<=`.\n    static constexpr bool strict = {};\n", b.strict).unwrap();
    writeln!(out, "    template <class Snapshot>\n    static constexpr std::uint64_t count_of(const Snapshot & s) noexcept\n    {{\n        return static_cast<std::uint64_t>(s.{});\n    }}", b.counter).unwrap();
    writeln!(out, "    template <class Snapshot>\n    static constexpr std::uint64_t bound_of(const Snapshot & s) noexcept\n    {{\n        static_cast<void>(s);\n        return static_cast<std::uint64_t>({bound});\n    }}").unwrap();
    writeln!(out, "    template <class Snapshot>\n    static constexpr bool within(const Snapshot & s) noexcept\n    {{\n        return count_of(s) {op} bound_of(s);\n    }}").unwrap();
    if c.guarded.is_some() {
        out.push_str("    template <class C, class Mutex>
    static std::uint64_t count(const C & c, Mutex & held) DANGER_HOST_REQUIRES(held)
    {
        return count_of(c.snapshot(held));
    }
");
        out.push_str("    template <class C, class Mutex>
    static std::uint64_t bound(const C & c, Mutex & held) DANGER_HOST_REQUIRES(held)
    {
        return bound_of(c.snapshot(held));
    }
");
    } else {
        out.push_str("    template <class C>
    static std::uint64_t count(const C & c)
    {
        static_assert(C::id == cell);
        return count_of(c.snapshot());
    }
");
        out.push_str("    template <class C>
    static std::uint64_t bound(const C & c)
    {
        static_assert(C::id == cell);
        return bound_of(c.snapshot());
    }
");
    }
    out.push_str("};
");
}

fn uses(t: &crate::parser::cells::Transition, a: &str) -> bool {
    fn expr(e: &Expr, a: &str) -> bool {
        match e {
            Expr::Name(n) => n == a,
            Expr::Not(x) => expr(x, a),
            Expr::Bin(_, x, y) => expr(x, a) || expr(y, a),
            _ => false,
        }
    }
    fn body(s: &[Stmt], a: &str) -> bool {
        s.iter().any(|s| match s {
            Stmt::Assign(_, e) => expr(e, a),
            Stmt::If(c, x, y) => expr(c, a) || body(x, a) || body(y, a),
        })
    }
    t.guard.as_ref().is_some_and(|g| expr(g, a)) || body(&t.body, a)
}

pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let usage = "usage: danger host FILE.dg --header OUT.h [--locks-include \"PATH/HostLocks.h\"]";
    let (mut file, mut to, mut locks) = (None, None, None);
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--header" => to = Some(it.next().ok_or("--header takes the file to write, or - for stdout")?.clone()),
            "--locks-include" => locks = Some(it.next().ok_or("--locks-include takes the path the header includes the locks header by")?.clone()),
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help host`.")),
            a => {
                if file.replace(a.to_owned()).is_some() {
                    return Err("danger host takes one .dg file".into());
                }
            }
        }
    }
    let file: String = file.ok_or(usage)?;
    let to = to.ok_or(usage)?;
    let program = crate::gates::load(Path::new(&file))?;
    let mut model = program.for_model();
    model.apply_model(None).map_err(|e| format!("{file}: {}", e.message))?;
    crate::sema::analyze(&model).map_err(|e| format!("{file}: line {}: {}", e.line, e.message))?;
    if program.emitted.is_empty() && program.effects.is_empty() {
        return Err(format!("{file} has no `cell`, `anchor`, `stop` or `effect`: there is nothing for the header to hold"));
    }
    let text = header(&file, &program, locks.as_deref()).map_err(|e| format!("{file}: {e}"))?;
    if to == "-" {
        print!("{text}");
    } else {
        std::fs::write(&to, text).map_err(|e| format!("cannot write {to}: {e}"))?;
        eprintln!("danger: wrote {to}");
    }
    Ok(ExitCode::SUCCESS)
}
