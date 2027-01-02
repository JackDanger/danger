//! Runs a generated checker without `rustc`: reads its Rust, and runs that on the runtime's own explorer.
//!
//! It uses the lowering that the compiled checker uses, and nothing of the prover, so that a run it
//! takes is evidence of its own. It knows only the Rust that `crate::model` and `crate::audit` write
//! and that small models use. Whatever it does not know, or cannot be sure to do as `rustc` does, ends
//! it with a reason, and then the checker is compiled. The tests of `crate::audit` hold every answer against a
//! compiled checker's.

mod eval;
mod lower;
mod parse;
mod replay;
mod value;

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, PoisonError};

use danger_rt::audit::{Anything, Audited, Cell, Look, What};
use danger_rt::{Invariant, LeadsTo, Model, Oracle, Refinement, Status, Transition};

use eval::{plain, Flow, Loaded, Machine};
pub use replay::replayed;
use value::{Num, Value, UNIT};

/// The type whose methods a generated checker gives the explorer.
const MODEL: &str = "__TheModel";

/// Reads the source of a checker that is built with these features.
fn load(checker: &str, features: &[String]) -> Result<Loaded, String> {
    let tokens = crate::lexer::lex(checker).map_err(|e| e.message)?;
    let items = parse::Parser::new(tokens).file()?;
    Loaded::new(lower::Program::new(items, features)?)
}

/// A program that is run, and why the interpreter gave up on it.
struct Running {
    loaded: Loaded,
    gave_up: Mutex<Option<String>>,
}

/// Whether this process does nothing else, so that giving up may end it.
static ALONE: AtomicBool = AtomicBool::new(false);

/// How a process that gives up exits.
pub const UNSURE: i32 = 3;
/// The command that runs a checker this way, which `danger` starts itself with.
pub const COMMAND: &str = "interpret-checker";

/// `danger interpret-checker FILE FEATURES OPTIONS..`: prints what the audit's checker in `FILE` prints.
pub fn main(args: &[String]) -> Result<(), String> {
    let [file, features, options @ ..] = args else { return Err(format!("{COMMAND} runs the file of a checker: danger {COMMAND} FILE FEATURES")) };
    ALONE.store(true, Ordering::Relaxed);
    let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {file}: {e}"))?;
    let features: Vec<String> = features.split(',').filter(|f| !f.is_empty()).map(str::to_string).collect();
    match load(&text, &features) {
        Ok(loaded) => deep(|| Running::new(loaded).run(options, &mut |line| println!("{line}"))),
        Err(why) => give_up(&why),
    }
    Ok(())
}

/// The command that runs the checker of `danger check` this way.
pub const CHECK: &str = "interpret-check";

/// `danger interpret-check FILE NAME FEATURES OPTIONS..`: does what the checker in `FILE` does when it is run.
pub fn check(args: &[String]) -> Result<(), String> {
    let [file, name, features, options @ ..] = args else { return Err(format!("{CHECK} runs the file of a checker: danger {CHECK} FILE NAME FEATURES")) };
    ALONE.store(true, Ordering::Relaxed);
    let source = std::fs::read_to_string(file).map_err(|e| format!("cannot read {file}: {e}"))?;
    let features: Vec<String> = features.split(',').filter(|f| !f.is_empty()).map(str::to_string).collect();
    let loaded = load(&source, &features).unwrap_or_else(|why| give_up(&why));
    if let Some(method) = loaded.program.methods(MODEL).find(|m| !KNOWN.contains(m)) {
        give_up(&format!("a checker with `{method}`"));
    }
    let options = danger_rt::Options::of(options.iter().cloned());
    if source.contains(COUNTS) {
        danger_rt::check::count_steps();
    }
    deep(|| {
        danger_rt::audit::about(Running::new(loaded), || {
            let notes = settled(asked_of(program(), None, "__notes", None, Vec::new()), None).unwrap_or_else(|| give_up("a checker without notes"));
            notes.parts().iter().for_each(|note| danger_rt::answers::line(format_args!("{}", text(note))));
            danger_rt::check::check::<Interpreted>(name, options);
        });
    });
    Ok(())
}

/// How a checker's `main` says that it counts the steps of its processes.
const COUNTS: &str = "\n        danger_rt::check::count_steps();\n";

/// What [`Interpreted`] does as the checker says, and at the end what only changes how states are kept and
/// shared between threads.
const KNOWN: &[&str] = &[
    "init", "processes", "process_name", "is_daemon", "is_fair", "is_strong", "is_idle", "tick_bounds", "is_done", "step", "location", "describe", "invariants", "properties",
    "refinements", "persistence", "constraints", "antecedents", "transition_antecedents", "leaked", "mir_decides", "stands_apart", "weak_orderings", "interchangeable", "permute",
    "process_key", "tells_apart", "snapshots", "rows", "send_state",
];

/// What a thread of the interpreter may put on its stack: a program may nest its calls deep.
pub const STACK: usize = 64 << 20;

fn deep<T: Send>(run: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, run).expect("a thread starts");
        thread.join().unwrap_or_else(|payload| std::panic::resume_unwind(payload))
    })
}

impl Running {
    fn new(loaded: Loaded) -> &'static Running {
        Box::leak(Box::new(Running { loaded, gave_up: Mutex::new(None) }))
    }

    fn run(&'static self, options: &[String], out: &mut dyn FnMut(String)) {
        danger_rt::audit::about(self, || danger_rt::audit::answers::<Interpreted>(options.iter().cloned(), out));
    }
}

/// What `main` prints, from this process, or why the interpreter gives up.
#[cfg(test)]
pub fn answers(checker: &str, features: &[String], options: &[&str]) -> Result<String, String> {
    let running = Running::new(load(checker, features)?);
    let options: Vec<String> = options.iter().map(|o| o.to_string()).collect();
    let mut out = String::new();
    let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| running.run(&options, &mut |line| out.extend([line.as_str(), "\n"]))));
    match running.gave_up.lock().unwrap_or_else(PoisonError::into_inner).take() {
        Some(why) => Err(why),
        None => ran.map(|()| out).map_err(|_| "a panic of the interpreter".to_string()),
    }
}

fn give_up(why: &str) -> ! {
    if ALONE.load(Ordering::Relaxed) {
        eprintln!("{why}");
        std::process::exit(UNSURE);
    }
    if let Some(running) = running() {
        running.gave_up.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert_with(|| why.to_string());
    }
    panic!("the interpreter gave up: {why}")
}

fn running() -> Option<&'static Running> {
    danger_rt::audit::program()?.downcast_ref()
}

fn program() -> &'static Loaded {
    running().map_or_else(|| give_up("no program is loaded"), |r| &r.loaded)
}

/// What a run of the program gives, or a stop where the interpreter itself panics. The bound on the
/// length of a step goes through as the panic it is.
fn guarded<T>(run: impl FnOnce() -> eval::Run<T>) -> eval::Run<T> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)).unwrap_or_else(|payload| {
        if payload.is::<&str>() || payload.is::<String>() {
            return Err(Flow::Stop("a panic of the interpreter".into()));
        }
        std::panic::resume_unwind(payload)
    })
}

/// What a run of the program gave. A fault of the program is recorded with the checker's runtime,
/// as a panic of it was, and `on_fault` stands in for the answer, which nothing reads past a fault.
fn settled<T>(run: eval::Run<T>, on_fault: T) -> T {
    match run {
        Ok(value) => value,
        Err(Flow::Panic(message)) => {
            danger_rt::check::fault(format_args!("{message}"));
            on_fault
        }
        Err(Flow::Stop(why)) => give_up(&why),
        Err(_) => give_up("a jump out of a function"),
    }
}

/// Calls a method of the model. The state is the first argument if there is one.
fn asked(loaded: &Loaded, name: &str, state: Option<&Value>, rest: Vec<Value>) -> eval::Run<Option<Value>> {
    asked_of(loaded, Some(MODEL), name, state, rest)
}

/// Calls a method of a type, or a function of the program.
fn asked_of(loaded: &Loaded, of: Option<&str>, name: &str, state: Option<&Value>, rest: Vec<Value>) -> eval::Run<Option<Value>> {
    let found = of.map_or_else(|| loaded.program.function(name), |ty| loaded.program.method(ty, name));
    let Some(routine) = found else { return Ok(None) };
    guarded(|| {
        let mut machine = Machine::new(loaded, None);
        let mut args: Vec<Value> = state.map(|s| Value::Ref(machine.keep(s.clone()))).into_iter().collect();
        args.extend(rest);
        let value = machine.call(routine, args)?;
        machine.own(value).map(Some)
    })
}

fn call(name: &str, state: Option<&Value>, rest: Vec<Value>) -> Option<Value> {
    settled(asked(program(), name, state, rest), None)
}

fn wanted(name: &str, state: Option<&Value>, rest: Vec<Value>) -> Value {
    call(name, state, rest).unwrap_or_else(|| give_up(&format!("the checker has no `{name}`")))
}

fn truth(value: Value) -> bool {
    if let Value::Bool(b) = value { b } else { give_up("an answer that is no truth value") }
}

fn text(value: &Value) -> String {
    if let Value::Text(t) = value { t.to_string() } else { give_up("a name that is no text") }
}

fn number(value: &Value) -> i128 {
    if let Value::Int(n, _) = value { *n } else { give_up("an answer that is no number") }
}

/// The one value in an option.
fn inner(value: &Value) -> Option<&Value> {
    value.parts().first()
}

/// A name that lives as long as this process does, once for each text.
fn lasting(text: &str) -> &'static str {
    static NAMES: Mutex<Option<HashMap<String, &'static str>>> = Mutex::new(None);
    let mut names = NAMES.lock().unwrap_or_else(PoisonError::into_inner);
    let names = names.get_or_insert_with(HashMap::new);
    if let Some(name) = names.get(text) {
        return name;
    }
    let name: &'static str = String::from(text).leak();
    names.insert(text.to_string(), name);
    name
}

/// What a closure of the program says of these states.
fn told(loaded: &Loaded, closure: &Value, states: &[&Value]) -> eval::Run<Value> {
    guarded(|| {
        let mut machine = Machine::new(loaded, None);
        let args = states.iter().map(|s| Value::Ref(machine.keep((*s).clone()))).collect();
        let value = machine.apply(closure, args)?;
        machine.own(value)
    })
}

fn holds(closure: &Value, states: &[&Value]) -> bool {
    truth(settled(told(program(), closure, states), Value::Bool(false)))
}

fn claims(name: &str) -> Vec<(String, Vec<Value>)> {
    let Some(all) = call(name, None, Vec::new()) else { return Vec::new() };
    all.parts().iter().map(|claim| (text(&claim.parts()[0]), claim.parts()[1..].to_vec())).collect()
}

fn invariants(name: &str) -> Vec<Invariant<Value>> {
    let made = |(name, mut parts): (String, Vec<Value>)| {
        let closure = parts.remove(0);
        Invariant { name, holds: Box::new(move |s: &Value| holds(&closure, &[s])) }
    };
    claims(name).into_iter().map(made).collect()
}

fn pid(pid: usize) -> Vec<Value> {
    vec![Value::usize(pid)]
}

/// Runs one step, and puts the state it leads to in place of `state`.
fn stepped(loaded: &Loaded, state: &mut Value, process: usize, oracle: &mut Oracle) -> eval::Run<Status> {
    let Some(step) = loaded.program.method(MODEL, "step") else { return Err(Flow::Stop("a checker without steps".into())) };
    let mut machine = Machine::new(loaded, Some(oracle));
    let place = machine.keep(std::mem::replace(state, UNIT));
    let status = guarded(|| machine.call(step, vec![Value::Ref(place), Value::usize(process), Value::Outside]))?;
    *state = std::mem::replace(&mut machine.slots[0], UNIT);
    match status {
        Value::Data(def, 0, _) if def.name == "Status" => Ok(Status::Ran),
        Value::Data(def, 1, _) if def.name == "Status" => Ok(Status::Blocked),
        Value::Data(def, 2, _) if def.name == "Status" => Ok(Status::BlockedOnLock),
        Value::Data(def, 3, _) if def.name == "Status" => Ok(Status::Done),
        _ => Err(Flow::Stop("a step without a status".into())),
    }
}

/// What `danger_rt::RefinementOf` is, for functions of the program.
struct Refined {
    name: String,
    map: Value,
    init: Value,
    next: Value,
}

impl Refined {
    fn mapped(&self, state: &Value) -> Value {
        settled(told(program(), &self.map, &[state]), Value::Bool(false))
    }
}

impl Refinement<Value> for Refined {
    fn name(&self) -> &str {
        &self.name
    }

    fn check_init(&self, s: &Value) -> Result<(), String> {
        let a = self.mapped(s);
        if holds(&self.init, &[&a]) { Ok(()) } else { Err(format!("the initial state maps to {a:?}, which the abstract Init rejects")) }
    }

    fn check_step(&self, from: &Value, to: &Value) -> Result<(), String> {
        let (a, b) = (self.mapped(from), self.mapped(to));
        if a == b || holds(&self.next, &[&a, &b]) {
            Ok(())
        } else {
            Err(format!("the step maps {a:?} -> {b:?}, which is neither a stutter nor an abstract Next step"))
        }
    }
}

/// The program that is loaded, as the explorer sees it.
struct Interpreted;

impl Model for Interpreted {
    type State = Value;

    fn init() -> Value {
        wanted("init", None, Vec::new())
    }

    fn processes(s: &Value) -> usize {
        number(&wanted("processes", Some(s), Vec::new())) as usize
    }

    fn process_name(k: usize) -> String {
        text(&wanted("process_name", None, pid(k)))
    }

    fn is_daemon(k: usize) -> bool {
        truth(wanted("is_daemon", None, pid(k)))
    }

    fn is_fair(k: usize) -> bool {
        truth(wanted("is_fair", None, pid(k)))
    }

    fn is_strong(k: usize) -> bool {
        call("is_strong", None, pid(k)).is_some_and(truth)
    }

    fn is_idle(k: usize) -> bool {
        call("is_idle", None, pid(k)).is_some_and(truth)
    }

    fn tick_bounds() -> Vec<(String, usize)> {
        let Some(all) = call("tick_bounds", None, Vec::new()) else { return Vec::new() };
        all.parts().iter().map(|bound| (text(&bound.parts()[0]), number(&bound.parts()[1]) as usize)).collect()
    }

    fn is_done(s: &Value, k: usize) -> bool {
        truth(wanted("is_done", Some(s), pid(k)))
    }

    fn step(s: &mut Value, k: usize, oracle: &mut Oracle) -> Status {
        settled(stepped(program(), s, k, oracle), Status::Blocked)
    }

    fn location(s: &Value, k: usize) -> String {
        text(&wanted("location", Some(s), pid(k)))
    }

    fn describe(s: &Value) -> Vec<(String, String)> {
        wanted("describe", Some(s), Vec::new()).parts().iter().map(|one| (text(&one.parts()[0]), text(&one.parts()[1]))).collect()
    }

    fn invariants() -> Vec<Invariant<Value>> {
        invariants("invariants")
    }

    fn properties() -> Vec<LeadsTo<Value>> {
        let made = |(name, mut parts): (String, Vec<Value>)| {
            let (within, q, p) = (parts.remove(2), parts.remove(1), parts.remove(0));
            let within = match within.parts().first() {
                Some(Value::Int(most, _)) => usize::try_from(*most).ok(),
                _ => None,
            };
            LeadsTo { name, p: Box::new(move |s: &Value| holds(&p, &[s])), q: Box::new(move |s: &Value| holds(&q, &[s])), within }
        };
        claims("properties").into_iter().map(made).collect()
    }

    fn refinements() -> Vec<Box<dyn Refinement<Value>>> {
        let made = |(name, mut parts): (String, Vec<Value>)| {
            if let [map, init, next] = &parts[..] {
                return Box::new(Refined { name, map: map.clone(), init: init.clone(), next: next.clone() }) as Box<dyn Refinement<Value>>;
            }
            let closure = parts.remove(0);
            let transition = Transition { name, holds: Box::new(move |a: &Value, b: &Value| holds(&closure, &[a, b])) };
            Box::new(transition)
        };
        claims("refinements").into_iter().map(made).collect()
    }

    fn persistence() -> Vec<Invariant<Value>> {
        invariants("persistence")
    }

    fn constraints() -> Vec<Invariant<Value>> {
        invariants("constraints")
    }

    fn antecedents() -> Vec<Invariant<Value>> {
        invariants("antecedents")
    }

    fn transition_antecedents() -> Vec<Transition<Value>> {
        let made = |(name, mut parts): (String, Vec<Value>)| {
            let closure = parts.remove(0);
            Transition { name, holds: Box::new(move |a: &Value, b: &Value| holds(&closure, &[a, b])) }
        };
        claims("transition_antecedents").into_iter().map(made).collect()
    }

    fn interchangeable(s: &Value) -> Vec<std::ops::Range<usize>> {
        let of = |set: &Value| match set {
            Value::Range(Some(from), Some(to), false) => number(from) as usize..number(to) as usize,
            _ => give_up("a set of processes that is no range"),
        };
        call("interchangeable", Some(s), Vec::new()).map_or_else(Vec::new, |all| all.parts().iter().map(of).collect())
    }

    fn permute(s: &Value, to: &[usize]) -> Value {
        let to = Value::list(value::Shape::Vec, to.iter().map(|k| Value::usize(*k)).collect());
        call("permute", Some(s), vec![to]).unwrap_or_else(|| s.clone())
    }

    fn process_key(s: &Value, k: usize) -> u64 {
        call("process_key", Some(s), pid(k)).map_or(k as u64, |key| number(&key) as u64)
    }

    fn tells_apart(predicate: &str) -> bool {
        call("tells_apart", None, vec![Value::text(predicate)]).is_none_or(truth)
    }

    fn stands_apart(invariant: &str, k: usize) -> bool {
        call("stands_apart", None, vec![Value::text(invariant), Value::usize(k)]).is_some_and(truth)
    }

    fn leaked(s: &Value) -> Option<String> {
        call("leaked", Some(s), Vec::new()).and_then(|v| inner(&v).map(text))
    }

    fn step_args(s: &Value, k: usize, next: &Value) -> Option<Vec<(String, String)>> {
        let loaded = program();
        let routine = loaded.program.method(MODEL, "step_args")?;
        let value = settled(
            guarded(|| {
                let mut machine = Machine::new(loaded, None);
                let args = vec![Value::Ref(machine.keep(s.clone())), Value::usize(k), Value::Ref(machine.keep(next.clone()))];
                let value = machine.call(routine, args)?;
                machine.own(value)
            }),
            Value::Bool(false),
        );
        let args = inner(&value)?;
        Some(args.parts().iter().map(|one| (text(&one.parts()[0]), text(&one.parts()[1]))).collect())
    }

    fn mir_decides() -> bool {
        call("mir_decides", None, Vec::new()).is_some_and(truth)
    }

    fn weak_orderings() -> bool {
        call("weak_orderings", None, Vec::new()).is_some_and(truth)
    }
}

/// Runs a method that hashes parts of the state, and hashes them.
fn hashed<H: Hasher>(name: &str, s: &Value, rest: Vec<Value>, h: &mut H) -> Value {
    let loaded = program();
    let Some(routine) = loaded.program.method(MODEL, name) else { give_up(&format!("the checker has no `{name}`")) };
    let mut machine = Machine::new(loaded, None);
    let mut args = vec![Value::Ref(machine.keep(s.clone()))];
    args.extend(rest);
    args.push(Value::Outside);
    let value = settled(guarded(|| machine.call(routine, args)), Value::Bool(false));
    machine.hashed.iter().for_each(|v| v.hash(h));
    value
}

/// Everything that a method says of the values that a claim could name.
fn named(name: &str, s: &Value) -> Vec<eval::Named> {
    let loaded = program();
    let Some(routine) = loaded.program.method(MODEL, name) else { give_up(&format!("the checker has no `{name}`")) };
    let mut machine = Machine::new(loaded, None);
    machine.names_cells = name == "cells";
    let mut args = vec![Value::Ref(machine.keep(s.clone()))];
    args.extend((name == "values").then_some(Value::Outside));
    settled(guarded(|| machine.call(routine, args)), Value::Bool(false));
    machine.cells
}

/// How `values` writes a value.
fn look(value: &Value) -> i64 {
    match plain(value) {
        Some((_, n)) => n,
        None if matches!(value, Value::Int(..)) => give_up("a number whose type is not known"),
        None => (&Look(value)).look(),
    }
}

impl Audited for Interpreted {
    fn breaks() -> u32 {
        number(&wanted("breaks", None, Vec::new())) as u32
    }

    fn claim(k: u32) -> Option<&'static str> {
        inner(&wanted("claim", None, vec![Value::Int(k.into(), Num::U32)])).map(|v| lasting(&text(v)))
    }

    fn weaker(k: u32) -> Option<u64> {
        inner(&wanted("weaker", None, vec![Value::Int(k.into(), Num::U32)])).map(|v| number(v) as u64)
    }

    fn view<H: Hasher>(s: &Value, k: usize, h: &mut H) -> Option<()> {
        inner(&hashed("view", s, pid(k), h)).map(|_| ())
    }

    fn place<H: Hasher>(s: &Value, k: usize, h: &mut H) {
        hashed("place", s, pid(k), h);
    }

    fn retry(s: &Value, k: usize) -> u32 {
        number(&wanted("retry", Some(s), pid(k))) as u32
    }

    fn memory<H: Hasher>(s: &Value, h: &mut H) {
        hashed("memory", s, Vec::new(), h);
    }

    fn mail<H: Hasher>(s: &Value, h: &mut H) {
        hashed("mail", s, Vec::new(), h);
    }

    fn labels(s: &Value, k: usize) -> u64 {
        number(&wanted("labels", Some(s), pid(k))) as u64
    }

    fn bytes(s: &Value) -> usize {
        std::mem::size_of_val(s) + s.parts().iter().map(Self::bytes).sum::<usize>()
    }

    fn label_names(k: usize) -> Vec<&'static str> {
        wanted("label_names", None, pid(k)).parts().iter().map(|v| lasting(&text(v))).collect()
    }

    fn cells(s: &Value) -> Vec<Cell> {
        let made = |cell: eval::Named| {
            let some = |v: &Value| inner(v).map(|v| v.parts().iter().map(|n| number(n) as usize).collect::<Vec<_>>());
            let member = |v: &Value| some(v).map(|v| (v[0], v[1]));
            let (nameable, parts) = (cell.nameable, &cell.parts);
            if let [expr, of, _, of_member] = &parts[..] {
                return Cell { nameable, expr: text(expr), of: text(of), ty: "bool", coded: false, member: member(of_member), element: None, what: What::Local };
            }
            let [expr, value, of_member, element, what] = &parts[..] else { give_up("a cell that is not known") };
            let what = match &*text(what) {
                "Shared" => What::Shared,
                "Aux" => What::Aux,
                "Local" => What::Local,
                "Label" => What::Label,
                "Done" => What::Done,
                _ => give_up("a cell of a kind that is not known"),
            };
            let plain = plain(value);
            Cell {
                nameable,
                expr: text(expr),
                of: text(expr),
                ty: plain.map_or("a value", |(ty, _)| ty),
                coded: plain.is_none(),
                member: member(of_member),
                element: inner(element).map(|n| number(n) as usize),
                what,
            }
        };
        named("cells", s).into_iter().map(made).collect()
    }

    fn values(s: &Value, out: &mut Vec<i64>) {
        out.extend(named("values", s).iter().map(|cell| look(&cell.parts[if cell.parts.len() == 4 { 2 } else { 1 }])));
    }

    fn params() -> Vec<(&'static str, &'static str, i64)> {
        // Only a suggested claim names a param, and a compiled checker suggests those.
        Vec::new()
    }
}

/// What one call of a function from outside gave: its value as a number, a panic, or why the
/// interpreter gave up.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Called {
    Value(u64),
    /// An array's items, each a `u64` or a `bool`.
    Words(Vec<u64>),
    Panicked(String),
}

/// A file of Rust that `danger emit --functions` writes, read by the interpreter, whose functions
/// may be called from outside.
pub(crate) struct Functions(Loaded);

impl Functions {
    /// Reads `source` with `features` on. The interpreter knows the Rust it knows; anything else is an
    /// error that says what it does not know.
    pub(crate) fn new(source: &str, features: &[String]) -> Result<Functions, String> {
        load(source, features).map(Functions)
    }

    /// Calls the function `name` once for each row of `u64` arguments, and gives what each call
    /// returned, which must be a `u64` or a `bool` (as 0 or 1), or an array of them.
    pub(crate) fn call(&self, name: &str, rows: &[Vec<u64>]) -> Result<Vec<Called>, String> {
        let loaded = &self.0;
        let Some(&k) = loaded.program.named.get(name) else { return Err(format!("no function `{name}`")) };
        deep(|| {
            let mut out = Vec::with_capacity(rows.len());
            for row in rows {
                let mut machine = Machine::new(loaded, None);
                let args = row.iter().map(|&n| Value::Int(i128::from(n), Num::U64)).collect();
                out.push(match machine.call(k, args) {
                    Ok(Value::Int(n, _)) => Called::Value(u64::try_from(n).map_err(|_| format!("`{name}` returned {n}, which is not a u64"))?),
                    Ok(Value::Bool(b)) => Called::Value(u64::from(b)),
                    Ok(Value::List(_, items)) => Called::Words(
                        items
                            .iter()
                            .map(|v| match v {
                                Value::Int(n, _) => u64::try_from(*n).ok(),
                                Value::Bool(b) => Some(u64::from(*b)),
                                _ => None,
                            })
                            .collect::<Option<Vec<u64>>>()
                            .ok_or_else(|| format!("`{name}` returned an array of values that are not numbers"))?,
                    ),
                    Ok(_) => return Err(format!("`{name}` returned a value that is not a number")),
                    Err(eval::Flow::Panic(message)) => Called::Panicked(message),
                    Err(eval::Flow::Stop(why)) => return Err(why),
                    Err(_) => return Err(format!("`{name}` left by a break or a continue")),
                });
            }
            Ok(out)
        })
    }
}
