use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::*;
use crate::facts::Facts;
use crate::gen;
use crate::lexer::{render, Token};
use crate::reduction::Trips;
use crate::sema::Symbols;

fn atomic_type(prim: &str) -> String {
    let mut chars = prim.chars();
    let first = chars.next().unwrap().to_ascii_uppercase();
    format!("std::sync::atomic::Atomic{first}{}", chars.as_str())
}

const RUNTIME_NATIVE: &str = include_str!("../../danger-rt/src/native.rs");
const RUNTIME_PID: &str = include_str!("../../danger-rt/src/pid.rs");

/// The native program as one file that needs no crate but `std`: `danger-rt`'s native runtime is
/// spliced in as the module `danger_rt`, so rustc and the Rattle fork compile the same text.
/// `lib`: the program as a static library that a host links (`danger build FILE.dg --lib`), with the
/// entries of [`crate::hosted`] and a cancel point at each operation.
pub fn standalone(program: &Program, symbols: &Symbols, facts: &Facts, name: &str, lib: bool) -> String {
    let mut out = generate(program, symbols, facts, name, lib);
    write!(
        out,
        "\npub mod danger_rt {{\npub mod native {{\n{RUNTIME_NATIVE}}}\n\npub mod pid {{\n{RUNTIME_PID}}}\n\npub use pid::{{NoMailbox, Pid, Sender}};\n}}\n"
    )
    .unwrap();
    out
}

// A writer without an 'until' still has to wake predicates in other processes.
// Analyze the entire native program, including nested arms and timeout bodies.
fn collect_locks(body: &[Stmt], waits: &mut BTreeSet<String>, used: &mut BTreeSet<String>) {
    for stmt in body {
        if let StmtKind::Lock { lock, until, .. } = &stmt.kind {
            used.insert(lock.clone());
            if until.is_some() {
                waits.insert(lock.clone());
            }
        }
        for child in stmt.children() {
            collect_locks(child, waits, used);
        }
    }
}

// A literal, unindexed process name lowers to pid::name(). A computed Pid,
// including a reply address, could alias any mailbox. Keep the general path
// for the whole program in that case.
fn sends_only_to_self(proc: &Proc, body: &[Stmt]) -> bool {
    body.iter().all(|stmt| {
        if let StmtKind::Send { target, .. } = &stmt.kind {
            if proc.index.is_some() || target.len() != 1 || !target[0].is(&proc.name) {
                return false;
            }
        }
        stmt.children().iter().all(|child| sends_only_to_self(proc, child))
    })
}

fn fifo_only(body: &[Stmt]) -> bool {
    body.iter().all(|stmt| {
        if let StmtKind::Receive { defers, timeout, .. } = &stmt.kind {
            if !defers.is_empty() || timeout.is_some() {
                return false;
            }
        }
        stmt.children().iter().all(|child| fifo_only(child))
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Delivery {
    Shared,
    Batched,
    Range,
    Private,
    Direct,
}

// Each pair starts and ends with an empty queue. Check each lexical block
// separately so a branch, break, or loop backedge cannot split a pair.
fn paired(body: &[Stmt]) -> bool {
    let mut pending = false;
    for stmt in body {
        match &stmt.kind {
            StmtKind::Send { .. } if !pending => pending = true,
            StmtKind::Receive { .. } if pending => pending = false,
            StmtKind::Send { .. } | StmtKind::Receive { .. } => return false,
            _ if pending => return false,
            _ => {}
        }
        if !stmt.children().iter().all(|child| paired(child)) {
            return false;
        }
    }
    !pending
}

fn delivery(proc: &Proc, private: bool) -> Delivery {
    let reliable = proc.mailbox.as_ref().is_some_and(|m| !m.unordered && !m.lossy && !m.duplicating);
    if !reliable || !fifo_only(&proc.body) {
        Delivery::Shared
    } else if !private || proc.index.is_some() {
        Delivery::Batched
    } else if paired(&proc.body) {
        Delivery::Direct
    } else {
        Delivery::Private
    }
}

struct Burst<'a> {
    target: &'a str,
    var: &'a str,
    iter: String,
    limit: &'a str,
    message: String,
}

impl Burst<'_> {
    fn publish(&self, single: bool) -> String {
        let Self { target, var, iter, message, .. } = self;
        if single {
            // Publish a real first message, preserving blocking and sender identity.
            // In particular an empty producer never unblocks a receive.
            format!("if let Some({var}) = ({iter}).next() {{ __mailboxes.send_fifo(pid::{target}().index(), __me, __addressed(pid::{target}(), {message}).1); }}")
        } else {
            format!("__mailboxes.send_batch(pid::{target}().index(), __me, ({iter}).map(|{var}| __addressed(pid::{target}(), {message}).1));")
        }
    }

    fn reader(&self, out: &mut String) {
        let Self { target, var, limit, message, .. } = self;
        // Reconstruct outside receive arms, where local names could shadow the constructor.
        writeln!(out, "
fn __dg_next(__mailboxes: &danger_rt::native::Mailboxes<__Message>, __me: usize,
             __cursor: &mut (usize, std::ops::Range<u64>)) -> (usize, __Message) {{
    if let Some({var}) = __cursor.1.next() {{
        return (__cursor.0, __addressed(pid::{target}(), {message}).1);
    }}
    let __first = __mailboxes.receive(__me, |_| true, None).unwrap();
    *__cursor = (__first.0, 1u64..{limit});
    __first
}}").unwrap();
    }
}

fn no_sends(body: &[Stmt]) -> bool {
    body.iter().all(|s| !matches!(s.kind, StmtKind::Send { .. })
        && s.children().iter().all(|child| no_sends(child)))
}

// Only a complete finite producer with a plain integer tuple constructor.
// A call, custom iterator or computed address could wait on the recipient.
fn bulk_producer<'a>(proc: &'a Proc, program: &Program, fifo: &BTreeSet<String>) -> Option<Burst<'a>> {
    if proc.daemon || proc.dormant || proc.mailbox.is_some() || program.unwinds {
        return None;
    }
    let [Stmt { kind: StmtKind::For { var, iter, body }, .. }] = proc.body.as_slice() else { return None };
    let [lo, range, limit] = iter.as_slice() else { return None };
    if lo.text != "0" || !range.is("..") ||
        !program.params.iter().any(|p| limit.is(&p.name) && render(&p.ty) == "u64") {
        return None;
    }
    let [Stmt { kind: StmtKind::Send { target, message, .. }, .. }] = body.as_slice() else { return None };
    let [to] = target.as_slice() else { return None };
    if !fifo.contains(&to.text) || !program.procs.iter().any(|p| to.is(&p.name) && p.index.is_none()) {
        return None;
    }
    let [ty, path, variant, open, field, close] = message.as_slice() else { return None };
    if !path.is("::") || !open.is("(") || !field.is(var) || !close.is(")") { return None; }
    let [item] = program.rust_items.as_slice() else { return None };
    let [keyword, name, left, variants @ .., right] = item.body.as_slice() else { return None };
    if !item.attrs.is_empty() || !keyword.is("enum") || !name.is(&ty.text)
        || !left.is("{") || !right.is("}") || !crate::sugar::split_top(variants, ",").iter().any(|v|
            matches!(v.as_slice(), [tag, l, t, r] if tag.is(&variant.text) && l.is("(") && t.is("u64") && r.is(")")))
    {
        return None;
    }
    Some(Burst { target: &to.text, var, iter: render(iter), limit: &limit.text, message: render(message) })
}

/// An index that a proof keeps in range. A debug build checks it all the same.
const IN_RANGE: &str = "#[inline(always)]
fn __in_range<T>(all: &[T], at: usize) -> &T {
    if cfg!(debug_assertions) { &all[at] } else { unsafe { all.get_unchecked(at) } }
}
";

/// A lock that is never waited for. A debug build takes it all the same.
const ALONE: &str = "#[cfg(debug_assertions)]
use std::sync::Mutex as __Alone;
#[cfg(not(debug_assertions))]
pub struct __Alone<T>(std::cell::UnsafeCell<T>);
#[cfg(not(debug_assertions))]
unsafe impl<T: Send> Sync for __Alone<T> {}
#[cfg(not(debug_assertions))]
impl<T> __Alone<T> {
    pub fn new(value: T) -> Self { __Alone(std::cell::UnsafeCell::new(value)) }
    #[inline(always)]
    pub fn lock(&self) -> Result<&mut T, ()> { Ok(unsafe { &mut *self.0.get() }) }
}
";

/// A word that no two processes use at once. It has the methods of an atomic one, whose orderings
/// have nothing to order. A debug build has the atomic one.
fn plain(prims: &BTreeSet<&str>) -> String {
    let mut out = String::from("#[cfg(not(debug_assertions))]
pub struct __Plain<T>(std::cell::UnsafeCell<T>);
#[cfg(not(debug_assertions))]
unsafe impl<T: Send> Sync for __Plain<T> {}
#[cfg(not(debug_assertions))]
impl<T: Copy + PartialEq> __Plain<T> {
    pub fn new(value: T) -> Self { __Plain(std::cell::UnsafeCell::new(value)) }
    #[inline(always)]
    pub fn load(&self, _: std::sync::atomic::Ordering) -> T { unsafe { *self.0.get() } }
    #[inline(always)]
    pub fn store(&self, value: T, _: std::sync::atomic::Ordering) { unsafe { *self.0.get() = value; } }
    #[inline(always)]
    pub fn swap(&self, value: T, order: std::sync::atomic::Ordering) -> T { let old = self.load(order); self.store(value, order); old }
    #[inline(always)]
    pub fn compare_exchange(&self, old: T, new: T, order: std::sync::atomic::Ordering, _: std::sync::atomic::Ordering) -> Result<T, T> {
        let found = self.load(order);
        if found == old { self.store(new, order); Ok(found) } else { Err(found) }
    }
    #[inline(always)]
    pub fn compare_exchange_weak(&self, old: T, new: T, order: std::sync::atomic::Ordering, failure: std::sync::atomic::Ordering) -> Result<T, T> {
        self.compare_exchange(old, new, order, failure)
    }
}
");
    for prim in prims {
        writeln!(out, "#[cfg(not(debug_assertions))]\nimpl __Plain<{prim}> {{").unwrap();
        for kind in [FetchOp::Add, FetchOp::Sub, FetchOp::And, FetchOp::Or, FetchOp::Xor] {
            let new = match kind {
                FetchOp::Add | FetchOp::Sub if *prim == "bool" => continue,
                FetchOp::Add => "old.wrapping_add(value)",
                FetchOp::Sub => "old.wrapping_sub(value)",
                FetchOp::And => "old & value",
                FetchOp::Or => "old | value",
                FetchOp::Xor => "old ^ value",
            };
            writeln!(out, "    #[inline(always)]\n    pub fn {}(&self, value: {prim}, order: std::sync::atomic::Ordering) -> {prim} {{ let old = self.load(order); self.store({new}, order); old }}", kind.method()).unwrap();
        }
        out.push_str("}\n");
    }
    out
}

pub fn generate(program: &Program, symbols: &Symbols, facts: &Facts, name: &str, lib: bool) -> String {
    let mut out = String::from(gen::LINT_ALLOWS);
    out.push_str("use danger_rt::{Pid, Sender};\nmacro_rules! log { ($($t:tt)*) => { println!($($t)*) } }\n");
    out.push_str("fn __dg_choose<T: TryFrom<u128> + TryInto<u128> + Copy>(range: std::ops::Range<T>) -> T { danger_rt::native::choose_range(range) }\n\n");
    out.push_str(&gen::rust_items_native(program, facts.in_range && !lib));
    if !symbols.message_types.is_empty() {
        out.push_str(&gen::envelope(program, symbols));
    }
    out.push_str(&gen::pid_module(program));

    let mut waits = BTreeSet::new();
    // Count processes, not lock sites. An indexed declaration can have
    // many runtime owners even when its checked model has just one.
    let mut owners = BTreeMap::new();
    for proc in &program.procs {
        let mut used = BTreeSet::new();
        collect_locks(&proc.body, &mut waits, &mut used);
        for lock in used {
            let eligible = proc.index.is_none() && !proc.may_panic && !program.unwinds;
            owners.entry(lock).and_modify(|unique| *unique = false).or_insert(eligible);
        }
    }
    let exclusive: BTreeSet<_> = owners.into_iter()
        .filter_map(|(lock, unique)| (unique && !waits.contains(&lock)).then_some(lock))
        .collect();
    for s in &program.shared {
        if let Some(align) = s.align {
            writeln!(out, "#[repr(align({align}))]\npub struct __Aligned_{}<T>(pub T);", s.name).unwrap();
        }
    }
    if facts.in_range {
        out.push_str(IN_RANGE);
    }
    if !facts.alone.locks.is_empty() {
        out.push_str(ALONE);
    }
    let alone = |s: &Shared| facts.alone.words.contains(&s.name);
    let cell = |s: &Shared, prim: &str| if alone(s) { format!("__Plain_{}", s.name) } else { atomic_type(prim) };
    let words: Vec<(&str, &str)> = program.shared.iter().filter(|s| alone(s)).filter_map(|s| match &s.kind {
        SharedKind::Atomic { prim } | SharedKind::AtomicArray { prim, .. } => Some((s.name.as_str(), prim.as_str())),
        SharedKind::Mutex { .. } => None,
    }).collect();
    if !words.is_empty() {
        out.push_str(&plain(&words.iter().map(|(_, prim)| *prim).collect()));
        for (name, prim) in words {
            writeln!(out, "#[cfg(debug_assertions)]\ntype __Plain_{name} = {};\n#[cfg(not(debug_assertions))]\ntype __Plain_{name} = __Plain<{prim}>;", atomic_type(prim)).unwrap();
        }
    }
    out.push_str("\npub struct __Globals {\n");
    for s in &program.shared {
        let ty = match &s.kind {
            SharedKind::Atomic { prim } => cell(s, prim),
            SharedKind::AtomicArray { prim, len } => format!("[{}; {}]", cell(s, prim), render(len)),
            SharedKind::Mutex { inner, len: None } if facts.alone.locks.contains(&s.name) => format!("__Alone<{}>", render(inner)),
            SharedKind::Mutex { inner, len } => gen::array_of(format!("std::sync::Mutex<{}>", render(inner)), len),
        };
        let ty = match s.align {
            Some(_) => format!("__Aligned_{}<{ty}>", s.name),
            None => ty,
        };
        writeln!(out, "    pub {}: {ty},", s.name).unwrap();
        if waits.contains(&s.name) {
            let SharedKind::Mutex { len, .. } = &s.kind else { unreachable!("only a lock is waited for") };
            writeln!(out, "    pub {}__released: {},", s.name, gen::array_of("std::sync::Condvar".into(), len)).unwrap();
        }
    }
    out.push_str("}\n\nimpl __Globals {\n    fn new() -> Self {\n        __Globals {\n");
    for s in &program.shared {
        let init = render(&s.init);
        let value = match &s.kind {
            SharedKind::Atomic { prim } => format!("{}::new({init})", cell(s, prim)),
            SharedKind::AtomicArray { prim, .. } if s.init_by_index() => {
                format!("std::array::from_fn(|__k| {}::new(({init})(__k)))", cell(s, prim))
            }
            SharedKind::AtomicArray { prim, len } => {
                format!("{{ let values: [{prim}; {}] = {init}; values.map(|value| {}::new(value)) }}", render(len), cell(s, prim))
            }
            SharedKind::Mutex { len: None, .. } if facts.alone.locks.contains(&s.name) => format!("__Alone::new({init})"),
            SharedKind::Mutex { len: None, .. } => format!("std::sync::Mutex::new({init})"),
            SharedKind::Mutex { inner, len: len @ Some(_) } if !s.init_by_index() => {
                format!("{{ let values: {} = {init}; values.map(std::sync::Mutex::new) }}", gen::array_of(render(inner), len))
            }
            SharedKind::Mutex { .. } => format!("std::array::from_fn(|__k| std::sync::Mutex::new(({init})(__k)))"),
        };
        let value = match s.align {
            Some(_) => format!("__Aligned_{}({value})", s.name),
            None => value,
        };
        writeln!(out, "            {}: {value},", s.name).unwrap();
        if waits.contains(&s.name) {
            let value = match &s.kind {
                SharedKind::Mutex { len: Some(_), .. } => "std::array::from_fn(|_| std::sync::Condvar::new())",
                _ => "std::sync::Condvar::new()",
            };
            writeln!(out, "            {}__released: {value},", s.name).unwrap();
        }
    }
    out.push_str("        }\n    }\n}\n\n");

    // Omit unused runtime services from both startup and the thread captures.
    // A library's host posts to any mailbox, so each one is read where a post lands.
    let private = !lib && program.procs.iter().all(|p| sends_only_to_self(p, &p.body));
    let batched: BTreeSet<_> = program.procs.iter()
        .filter(|p| delivery(p, private) == Delivery::Batched)
        .map(|p| p.name.clone())
        .collect();
    let mail = program.procs.iter().any(|p| p.mailbox.is_some() && delivery(p, private) != Delivery::Direct);
    let producers: BTreeMap<_, _> = program.procs.iter()
        .filter(|_| !lib)
        .filter_map(|p| bulk_producer(p, program, &batched).map(|code| (&p.name, code))).collect();
    // With a single sender, a finite, pure sequence can be represented by its
    // first element and a cursor. An indexed producer could run more than once.
    let range = producers.first_key_value().and_then(|(sender, burst)| {
        program.procs.iter().all(|p| if &p.name == *sender {
            p.index.is_none()
        } else {
            no_sends(&p.body)
        }).then_some(burst)
    });
    if let Some(burst) = range {
        burst.reader(&mut out);
    }
    let transport = if !lib && producers.is_empty() && !batched.is_empty() && program.procs.iter()
        .filter(|p| p.mailbox.is_some()).all(|p| batched.contains(&p.name))
    {
        "Streams"
    } else {
        "Mailboxes"
    };
    let gated = program.procs.iter().any(|p| p.dormant);
    let mut params = String::new();
    let mut args = String::new();
    if mail {
        write!(params, ", __mailboxes: &'static danger_rt::native::{transport}<__Message>").unwrap();
        args.push_str(", mailboxes");
    }
    if gated {
        params.push_str(", __gates: &'static danger_rt::native::Gates");
        args.push_str(", gates");
    }
    let channel = crate::single_slot::find(program);
    let folds = crate::fold::Budget::default();
    let aligned: Vec<String> = program.shared.iter().filter(|s| s.align.is_some()).map(|s| s.name.clone()).collect();
    for proc in &program.procs {
        if specialize(proc) {
            out.push_str("#[inline(always)]\n");
        }
        let index = proc.index.as_ref().map(|(var, _, _)| format!(", {var}: usize")).unwrap_or_default();
        writeln!(
            out,
            "fn proc_{}(__g: &'static __Globals{params}, __me: usize{index}) {{",
            proc.name
        )
        .unwrap();
        if proc.dormant {
            out.push_str("    __gates.wait(__me);\n");
        }
        writeln!(out, "    let me = Pid::<{}>::new(__me);", gen::message_type(proc)).unwrap();
        let delivery = if range.is_some_and(|burst| burst.target == proc.name) {
            Delivery::Range
        } else {
            delivery(proc, private)
        };
        if delivery == Delivery::Range {
            out.push_str("    let mut __inbox = (0usize, 0u64..0u64);\n");
        } else if delivery == Delivery::Batched {
            out.push_str("    let __inbox = __mailboxes.reader(__me);\n");
        } else if delivery == Delivery::Private {
            // Like the global mailbox, never drop messages left queued at exit or on unwind.
            out.push_str("    let __inbox: &mut std::collections::VecDeque<(usize, __Message)> = Box::leak(Box::new(std::collections::VecDeque::new()));\n");
        }
        let mut emitter = Emitter {
            out: String::new(), depth: 1, symbols, program, proc, aligned: &aligned, waits: &waits, exclusive: &exclusive, batched: &batched, delivery, channel, folds: &folds, facts, fresh: 0, lib,
        };
        if let Some(burst) = producers.get(&proc.name) {
            emitter.line(&burst.publish(range.is_some()));
        } else {
            emitter.stmts(&proc.body);
        }
        out.push_str(&emitter.out);
        out.push_str("}\n\n");
    }

    if lib {
        out.push_str(&crate::hosted::entries(program, name, crate::hosted::Runtime { mail, gated, transport, args: &args, waits: &waits }));
        return out;
    }
    // The processes start in `__dg_start`, which `main` calls, and which a host links as the C symbol
    // `{name}_danger_start` (`danger build FILE.dg --lib` writes a static library): it spawns every
    // process, waits for the non-daemon ones and returns 0, with the daemons still running.
    writeln!(out, "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_danger_start() -> i32 {{ __dg_start() }}\n").unwrap();
    out.push_str("fn main() { std::process::exit(__dg_start()) }\n\n");
    out.push_str("fn __dg_start() -> i32 {\n    let started = std::time::Instant::now();\n");
    out.push_str("    let globals: &'static __Globals = Box::leak(Box::new(__Globals::new()));\n");
    if mail {
        writeln!(out, "    let mailboxes: &'static danger_rt::native::{transport}<__Message> = Box::leak(Box::new(danger_rt::native::{transport}::new(pid::total())));").unwrap();
    }
    if gated {
        out.push_str("    let gates: &'static danger_rt::native::Gates = Box::leak(Box::new(danger_rt::native::Gates::new(pid::total())));\n");
    }
    out.push_str("    let mut waited_for: Vec<std::thread::JoinHandle<()>> = Vec::new();\n    let mut dormant: Vec<(usize, std::thread::JoinHandle<()>)> = Vec::new();\n");
    for proc in &program.procs {
        let n = &proc.name;
        let start = gen::index_start(proc);
        // Separate spawn sites give rustc a constant worker index inside each closure.
        let fixed = specialize(proc);
        for k in 0..if fixed { 2 } else { 1 } {
            if fixed {
                writeln!(out, "    {{ let k = {k}usize;").unwrap();
            } else {
                writeln!(out, "    for k in 0..pid::count_{n}() {{").unwrap();
            }
            let offset = if fixed { format!("{k}usize") } else { "k".to_owned() };
            let call = if proc.index.is_some() {
                format!("proc_{n}(globals{args}, pid::base_{n}() + {offset}, {start} + {offset})")
            } else {
                format!("proc_{n}(globals{args}, pid::base_{n}())")
            };
            writeln!(out, "        let handle = std::thread::Builder::new().name(format!(\"{n}[{{k}}]\")).spawn(move || {call}).unwrap();").unwrap();
            if proc.dormant && !proc.daemon {
                writeln!(out, "        dormant.push((pid::base_{n}() + k, handle));").unwrap();
            } else if !proc.daemon {
                out.push_str("        waited_for.push(handle);\n");
            }
            out.push_str("    }\n");
        }
    }
    out.push_str("    for handle in waited_for { handle.join().expect(\"a process panicked\"); }\n");
    if gated {
        out.push_str("    while let Some(at) = dormant.iter().position(|(pid, _)| gates.is_open(*pid)) {\n        dormant.swap_remove(at).1.join().expect(\"a process panicked\");\n    }\n");
    }
    writeln!(out, "    eprintln!(\"{name}: all non-daemon processes finished in {{:?}}\", started.elapsed());").unwrap();
    out.push_str("    0\n}\n");
    out
}

// Keep code growth bounded. Other ranges retain their original runtime bounds.
fn specialize(proc: &Proc) -> bool {
    matches!(&proc.index, Some((_, lo, hi)) if render(lo) == "0" && render(hi) == "2")
}

// Only repeated atomic probes with independent exits. Single-load handoffs
// have different latency costs, and loops doing useful work should never pause.
fn polling_loop(body: &[Stmt]) -> bool {
    let (pairs, tail) = body.as_chunks::<2>();
    pairs.len() >= 2 && tail.is_empty() && pairs.iter().all(|pair| matches!(&pair[0].kind,
            StmtKind::Let { rhs: Rhs::Op(Op::Load { until: None, .. }), aux: false, .. })
            && matches!(&pair[1].kind, StmtKind::If { then, otherwise: None, .. }
                if matches!(then.as_slice(), [Stmt { kind: StmtKind::Break, .. }])))
}

struct Emitter<'a> {
    out: String,
    depth: usize,
    symbols: &'a Symbols,
    program: &'a Program,
    proc: &'a Proc,
    aligned: &'a [String],
    waits: &'a BTreeSet<String>,
    exclusive: &'a BTreeSet<String>,
    batched: &'a BTreeSet<String>,
    delivery: Delivery,
    channel: Option<crate::single_slot::Channel<'a>>,
    folds: &'a crate::fold::Budget,
    facts: &'a Facts,
    fresh: usize,
    /// A library's process stops at each operation once its host cancels it.
    lib: bool,
}

impl Emitter<'_> {
    fn place(&self, place: &Place) -> String {
        let root = if self.aligned.contains(&place.name) { format!("__g.{}.0", place.name) } else { format!("__g.{}", place.name) };
        match &place.index {
            Some(index) if self.facts.in_range => format!("__in_range(&{root}, ({}) as usize)", render(index)),
            Some(index) => format!("{root}[({}) as usize]", render(index)),
            None => root,
        }
    }

    /// `load S until |v| COND`: spins, then yields, until a load satisfies `COND`. Every store is
    /// visible to some later load, so no wake-up can be lost.
    fn load_until(&self, place: &Place, order: Ordering, name: &str, cond: &[Token]) -> String {
        format!(
            "{{ let mut __attempt = 0u32; loop {{ let {name} = {}.load({}); if {} {{ break {name}; }} danger_rt::native::spin_wait(&mut __attempt); }} }}",
            self.place(place),
            order.rust(),
            render(cond)
        )
    }

    /// The operation, and what a proof says about the value it returns.
    fn op(&self, op: &Op) -> String {
        let code = self.operation(op);
        let (Op::Load { place, .. } | Op::Swap { place, .. } | Op::Fetch { place, .. }) = op else { return code };
        match self.facts.range(self.program, &place.name, "__dg_value") {
            Some(range) => format!(
                "{{ let __dg_value = {code}; if !cfg!(debug_assertions) {{ unsafe {{ std::hint::assert_unchecked({range}); }} }} __dg_value }}"
            ),
            None => code,
        }
    }

    fn operation(&self, op: &Op) -> String {
        match op {
            Op::Load { place, order, until: Some((name, cond)), .. } => self.load_until(place, *order, name, cond),
            Op::Load { place, order, until: None, .. } => format!("{}.load({})", self.place(place), order.rust()),
            Op::Store { place, order, value, .. } => format!("{}.store({}, {})", self.place(place), render(value), order.rust()),
            Op::Swap { place, order, value, .. } => format!("{}.swap({}, {})", self.place(place), render(value), order.rust()),
            Op::Fetch { place, order, kind, value, .. } => match kind.checked() {
                Some(check) => format!(
                    "{{ let __value = {}; let __previous = {}.{}(__value, {}); if cfg!(debug_assertions) {{ __previous.{check}(__value).expect(\"fetch {}= overflowed\"); }} __previous }}",
                    render(value),
                    self.place(place),
                    kind.method(),
                    order.rust(),
                    if *kind == FetchOp::Add { "+" } else { "-" }
                ),
                None => format!("{}.{}({}, {})", self.place(place), kind.method(), render(value), order.rust()),
            },
            Op::Cas { place, success, failure, weak, old, new, .. } => format!(
                "{}.{}({}, {}, {}, {})",
                self.place(place),
                if *weak { "compare_exchange_weak" } else { "compare_exchange" },
                render(old),
                render(new),
                success.rust(),
                failure.rust()
            ),
            Op::Fence { order, .. } => format!("std::sync::atomic::fence({})", order.rust()),
            Op::Choose(range) => format!("__dg_choose({})", render(range)),
        }
    }

    /// The check of `ensures NAME on return { P }` at a return, from its aux statement
    /// `__dg_ret_NAME |= !(P);`, when `P` reads only what the process holds: its index, its locals
    /// and the params. One that reads `shared` or `aux` state is not checked here: the model judges it
    /// in the state of the returning step, and another thread may change that state before a check.
    fn return_contract(&self, tokens: &[Token]) -> Option<String> {
        let name = tokens.first()?.text.strip_prefix(crate::parser::RETURN_BROKE)?;
        let [_, or, not, open, expr @ .., close, semi] = tokens else { return None };
        if !(or.is("|=") && not.is("!") && open.is("(") && close.is(")") && semi.is(";")) {
            return None;
        }
        let state = |t: &Token| t.is_ident() && (self.program.shared.iter().any(|g| g.name == t.text) || self.program.auxes.iter().any(|a| a.name == t.text));
        if expr.iter().any(state) {
            return Some(String::new());
        }
        Some(format!("if !({}) {{ danger_rt::native::contract_broken({:?}, {name:?}); }}", render(expr), self.proc.name))
    }

    fn line(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.out.push_str("    ");
        }
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn block(&mut self, head: &str, body: &[Stmt]) {
        self.line(&format!("{head} {{"));
        self.depth += 1;
        self.stmts(body);
        self.depth -= 1;
        self.line("}");
    }

    fn single_slot(&mut self, stmt: &Stmt, var: &str, iter: &[Token], body: &[Stmt]) -> bool {
        let Some(c) = self.channel else { return false };
        let sending = std::ptr::eq(stmt, c.send);
        if !sending && !std::ptr::eq(stmt, c.receive) { return false; }

        let gate = c.disabled_by.map(|v| format!(" && !{v}")).unwrap_or_default();
        let head = format!("for {var} in {}", render(iter));
        let slot = self.place(c.payload);
        let sc = "std::sync::atomic::Ordering::SeqCst";
        self.line(&format!("if !cfg!(debug_assertions){gate} {{"));
        self.depth += 1;
        if c.matched_range {
            // A nonempty transfer has one real publication. The initial
            // empty cell and the final acknowledgement stay the same.
            self.line(&format!("let __dg_batch = {};", render(iter)));
            self.line("if __dg_batch.start < __dg_batch.end {");
            self.depth += 1;
            if sending {
                self.line(&format!("{slot}.store(__dg_batch.start + 1, {sc});"));
            } else {
                self.line(&format!("while {slot}.load({sc}) == 0 {{ std::hint::spin_loop(); }}"));
                self.line("for __dg_index in __dg_batch {");
                self.depth += 1;
                self.line(&format!("let {var} = __dg_index;"));
                self.line(&format!("let {} = __dg_index;", c.binding));
                self.stmts(c.work);
                self.depth -= 1;
                self.line("}");
                self.line(&format!("{slot}.store(0, {sc});"));
            }
            self.depth -= 1;
            self.line("}");
        } else {
            self.packed_slot(c, sending, &head, var, &slot, sc);
        }
        self.depth -= 1;
        self.line("} else {");
        self.depth += 1;
        self.block(&head, body);
        self.depth -= 1;
        self.line("}");
        true
    }

    fn packed_slot(&mut self, c: crate::single_slot::Channel<'_>, sending: bool, head: &str, var: &str, slot: &str, sc: &str) {
        self.line(&format!("{head} {{"));
        self.depth += 1;
        // Poll tightly for a nearby peer. Longer waits benefit from
        // reducing pressure on the shared cache line on x86-64.
        self.line("#[cfg(target_arch = \"x86_64\")] let mut __dg_spins = 0u8;");
        let hints = "std::hint::spin_loop(); ".repeat(4);
        let retry = format!("#[cfg(target_arch = \"x86_64\")] {{ if __dg_spins < 64 {{ __dg_spins += 1; }} else {{ {hints}}} }}");
        if sending {
            self.line(&format!("while {slot}.load({sc}) != 0 {{"));
            self.depth += 1;
            self.line(&retry);
            self.depth -= 1;
            self.line("}");
            self.line(&format!("{slot}.store({var} + 1, {sc});"));
        } else {
            self.line(&format!("let {} = loop {{", c.binding));
            self.depth += 1;
            self.line(&format!("let __dg_word = {slot}.load({sc});"));
            self.line("if __dg_word != 0 { break __dg_word - 1; }");
            self.line(&retry);
            self.depth -= 1;
            self.line("};");
            self.stmts(c.work);
            self.line(&format!("{slot}.store(0, {sc});"));
        }
        self.depth -= 1;
        self.line("}");
    }

    // Keep the guard across backedges only for a plain, single-owner
    // lock that is the entire loop body. Never evaluate the bounds twice.
    // Restrict the range to integers so iterator code cannot run under the lock.
    fn locked_range(&mut self, var: &str, iter: &[Token], body: &[Stmt]) -> bool {
        let [Stmt { kind: StmtKind::Lock { guard, lock, index: None, until: None, body }, .. }] = body else {
            return false;
        };
        let [start, dots, end] = iter else { return false };
        if !self.exclusive.contains(lock) || !dots.is("..") || start.text != "0"
            || self.aligned.contains(lock)
            || !(end.text.parse::<u64>().is_ok() || self.symbols.params.contains_key(&end.text)) {
            return false;
        }
        self.line("{");
        self.depth += 1;
        self.line(&format!("let __range = {};", render(iter)));
        self.line("if !__range.is_empty() {");
        self.depth += 1;
        self.line(&format!("let mut __held = __g.{lock}.lock().unwrap();"));
        self.line(&format!("for {var} in __range {{"));
        self.depth += 1;
        // The protected reference must still expire on each iteration.
        self.line("let mut __scope = Some(&mut *__held);");
        self.line(&format!("let {guard} = __scope.as_deref_mut().unwrap();"));
        self.stmts(body);
        for _ in 0..3 {
            self.depth -= 1;
            self.line("}");
        }
        true
    }

    /// A loop whose release build may perform all its counter updates at once.
    fn counted(&mut self, stmt: &Stmt, head: &str, body: &[Stmt]) {
        let reductions = crate::reduction::find(self.program, self.proc, stmt);
        if reductions.is_empty() {
            return self.block(head, body);
        }
        for (k, r) in reductions.iter().enumerate() {
            let otherwise = if k == 0 { "" } else { "} else " };
            self.line(&format!("{otherwise}if !cfg!(debug_assertions){} {{", r.enabled));
            self.depth += 1;
            let after = match &r.trips {
                Trips::While { var, ty, limit } => {
                    self.line(&format!("let __dg_from = {var}; let __dg_to: {ty} = {};", render(limit)));
                    Some(format!("{var} = __dg_to;"))
                }
                Trips::Range { from, to } => {
                    self.line(&format!("let __dg_from = {}; let __dg_to = {};", render(from), render(to)));
                    None
                }
            };
            self.line("if __dg_from < __dg_to {");
            self.depth += 1;
            self.line("let __dg_trips = (__dg_to as u64).wrapping_sub(__dg_from as u64);");
            for u in &r.updates {
                let mut steps = u.steps.iter();
                let first = steps.next().map(|s| render(s)).unwrap_or_default();
                self.line(&format!("let __dg_step: {} = {first};", u.prim));
                for step in steps {
                    let next = render(step);
                    self.line(&format!("let __dg_step: {} = {};", u.prim, match u.kind {
                        FetchOp::And => format!("__dg_step & ({next})"),
                        FetchOp::Or => format!("__dg_step | ({next})"),
                        _ => format!("__dg_step.wrapping_add({next})"),
                    }));
                }
                let value = if u.kind.checked().is_some() {
                    format!("(__dg_trips as {}).wrapping_mul(__dg_step)", u.prim)
                } else {
                    "__dg_step".to_owned()
                };
                self.line(&format!("{}.{}({value}, {});", self.place(u.place), u.kind.method(), u.order.rust()));
            }
            if let Some(after) = after {
                self.line(&after);
            }
            self.depth -= 1;
            self.line("}");
            self.depth -= 1;
        }
        self.line("} else {");
        self.depth += 1;
        self.block(head, body);
        self.depth -= 1;
        self.line("}");
    }

    fn stmts(&mut self, mut stmts: &[Stmt]) {
        while let Some((s, tail)) = stmts.split_first() {
            stmts = tail;
            let forwarded = match tail {
                [receive, after @ ..] if self.delivery == Delivery::Direct =>
                    crate::repeat_payload::forward(self.program, self.proc, s, receive)
                        .map(|lines| (receive, after, lines)),
                _ => None,
            };
            if let Some((receive, after, lines)) = forwarded {
                // Keep Rust's original type and pattern checks in every build.
                self.line("if cfg!(debug_assertions) {");
                self.depth += 1;
                self.stmt(s);
                self.stmt(receive);
                self.depth -= 1;
                self.line("} else {");
                self.depth += 1;
                for line in lines {
                    self.line(&line);
                }
                self.depth -= 1;
                self.line("}");
                stmts = after;
                continue;
            }
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        if self.lib && matches!(&s.kind, StmtKind::Let { aux: false, rhs: Rhs::Op(_), .. } | StmtKind::Assign { .. } | StmtKind::OpStmt(_) | StmtKind::Lock { .. } | StmtKind::Send { .. } | StmtKind::Start { .. }) {
            self.line("danger_rt::native::life::point();");
        }
        if let StmtKind::Aux(tokens) = &s.kind {
            if let Some(check) = self.return_contract(tokens) {
                if !check.is_empty() {
                    self.line(&check);
                }
                return;
            }
        }
        match &s.kind {
            StmtKind::Let { aux: true, .. } | StmtKind::Aux(_) | StmtKind::Label(_) | StmtKind::Pause => {}
            StmtKind::Let { name, ty, mutable, rhs, .. } => {
                let ty = ty.as_ref().map(|t| format!(": {}", render(t))).unwrap_or_default();
                let value = match rhs {
                    Rhs::Expr(e) => {
                        crate::fold::specialize(self.program, self.proc, e, self.folds)
                            .unwrap_or_else(|| render(e))
                    }
                    Rhs::Op(op) => self.op(op),
                };
                let binding = if *mutable { "let mut" } else { "let" };
                self.line(&format!("{binding} {name}{ty} = {value};"));
            }
            StmtKind::Assign { name, op } => self.line(&format!("{name} = {};", self.op(op))),
            StmtKind::OpStmt(op) => self.line(&format!("{};", self.op(op))),
            StmtKind::Lock { guard, lock, index, until, body } => {
                self.fresh += 1;
                let held = format!("__held_{}", self.fresh);
                self.line("{");
                self.depth += 1;
                let at = index.as_ref().map(|i| format!("[{}]", render(i))).unwrap_or_default();
                let root = if self.aligned.contains(lock) { format!("__g.{lock}.0{at}") } else { format!("__g.{lock}{at}") };
                if self.waits.contains(lock) {
                    let inner = &self.symbols.mutexes[lock].0;
                    let condition = until.as_ref().map_or("true".to_string(), |c| render(c));
                    self.line(&format!(
                        "let mut {held} = danger_rt::native::lock(&{root}, &__g.{lock}__released{at}, |{guard}: &{inner}| {condition});"
                    ));
                } else {
                    let unwrap = if self.lib { "unwrap_or_else(|_| danger_rt::native::life::poisoned())" } else { "unwrap()" };
                    self.line(&format!("let mut {held} = {root}.lock().{unwrap};"));
                }
                self.line(&format!("let {guard} = &mut *{held};"));
                self.stmts(body);
                self.depth -= 1;
                self.line("}");
            }
            StmtKind::Send { target, message, .. } => {
                let address = gen::target(target, &self.symbols.procs);
                let value = render(message);
                match self.delivery {
                    Delivery::Range => unreachable!("a range receiver cannot send"),
                    Delivery::Direct => self.line(&format!("let (_, __pending) = __addressed({address}, {value});")),
                    Delivery::Private => self.line(&format!(
                        "{{ let (_, __message) = __addressed({address}, {value}); __inbox.push_back((__me, __message)); }}"
                    )),
                    Delivery::Shared | Delivery::Batched => {
                        // A computed Pid might address a selective mailbox.
                        let send = if target.len() == 1 && self.batched.contains(&target[0].text)
                            && !self.symbols.procs[&target[0].text].indexed {
                            "send_fifo"
                        } else {
                            "send"
                        };
                        self.line(&format!(
                            "{{ let (__to, __message) = __addressed({address}, {value}); __mailboxes.{send}(__to, __me, __message); }}"
                        ));
                    }
                }
            }
            StmtKind::Start { proc, member } => {
                self.line(&format!("__gates.open({}, \"{proc}\");", gen::start_target(proc, member)))
            }
            StmtKind::Receive { arms, defers, timeout, .. } => {
                let message = gen::message_type(self.proc);
                let deferred: String = defers.iter().map(|d| format!("{} => false, ", render(d))).collect();
                let wait = match timeout {
                    None => "None".to_string(),
                    Some(t) => match &t.duration {
                        Some(d) => format!("Some({})", render(d)),
                        None => "Some(std::time::Duration::from_millis(20))".to_string(),
                    },
                };
                // Only defer patterns can skip the head. Arm guards run after removal.
                let wanted = if defers.is_empty() {
                    "|_| true".to_owned()
                } else {
                    format!("|__m: &__Message| match <{message} as __Envelope>::peek(__m).clone() {{ {deferred}_ => true }}")
                };
                if self.delivery == Delivery::Direct {
                    self.line("match Some((__me, __pending)) {");
                } else if self.delivery == Delivery::Range {
                    self.line("match Some(__dg_next(__mailboxes, __me, &mut __inbox)) {");
                } else if self.delivery == Delivery::Batched {
                    self.line("match Some(__mailboxes.receive_fifo(__me, __inbox)) {");
                } else if self.delivery == Delivery::Private {
                    // Empty is a real blocking receive. Preserve the runtime's wait path.
                    self.line("match __inbox.pop_front().or_else(|| __mailboxes.receive(__me, |_| true, None)) {");
                } else {
                    self.line(&format!("match __mailboxes.receive(__me, {wanted}, {wait}) {{"));
                }
                self.depth += 1;
                self.line(&format!("Some((__from, __m)) => match <{message} as __Envelope>::unwrap(__m) {{"));
                self.depth += 1;
                for arm in arms {
                    let from = arm.from.as_ref().map(|f| gen::from_binding(self.proc, f)).unwrap_or_default();
                    let guard = arm.guard.as_ref().map(|g| format!(" if {{ {from} {} }}", render(g))).unwrap_or_default();
                    self.line(&format!("{}{guard} => {{", render(&arm.pattern)));
                    self.depth += 1;
                    if !from.is_empty() {
                        self.line(&from);
                    }
                    self.stmts(&arm.body);
                    self.depth -= 1;
                    self.line("}");
                }
                self.line(&format!("__other => panic!(\"{} received a message no arm handles: {{:?}}\", __other),", self.proc.name));
                self.depth -= 1;
                self.line("},");
                match timeout {
                    Some(t) => self.block("None =>", &t.body),
                    None => self.line("None => unreachable!(),"),
                }
                self.depth -= 1;
                self.line("}");
            }
            StmtKind::Goto(_) => unreachable!("the parser resolves goto"),
            StmtKind::If { cond, then, otherwise } => {
                self.block(&format!("if {}", render(cond)), then);
                if let Some(o) = otherwise {
                    self.block("else", o);
                }
            }
            StmtKind::While { cond, body } => {
                self.counted(s, &format!("while {}", render(cond)), body);
            }
            StmtKind::Loop { body } => {
                if polling_loop(body) {
                    // Most probes finish quickly. A later retry can afford a longer
                    // pause while another core acquires the line. The parser
                    // reserves names beginning with __ for compiler temporaries.
                    self.line("#[cfg(target_arch = \"x86_64\")] let mut __dg_retries = 0u8;");
                    self.line("loop {");
                    self.depth += 1;
                    self.stmts(body);
                    self.line("#[cfg(target_arch = \"x86_64\")] {");
                    self.depth += 1;
                    let extra = "std::hint::spin_loop(); ".repeat(5);
                    self.line(&format!("if __dg_retries >= 4 {{ {extra}}} else {{ __dg_retries += 1; }}"));
                    self.line("std::hint::spin_loop(); std::hint::spin_loop();");
                    self.depth -= 1;
                    self.line("}");
                    // A single ARM hint after a complete miss. Long bursts of ISBs
                    // delay observation of a remote store on Apple silicon.
                    self.line("#[cfg(target_arch = \"aarch64\")] { std::hint::spin_loop(); }");
                    self.depth -= 1;
                    self.line("}");
                } else {
                    let group = body.first().and_then(|first| match &first.kind {
                        StmtKind::Let { rhs: Rhs::Op(op @ Op::Fetch { .. }), .. } =>
                            crate::interleave::group(self.program, self.proc, s, &self.op(op)),
                        _ => None,
                    });
                    if let Some(code) = group {
                        self.line("if cfg!(debug_assertions) {");
                        self.block("loop", body);
                        self.line("} else {");
                        self.line(&code);
                        self.line("}");
                    } else {
                        self.block("loop", body);
                    }
                }
            }
            StmtKind::For { var, iter, body } => {
                if !self.single_slot(s, var, iter, body) && !self.locked_range(var, iter, body) {
                    self.counted(s, &format!("for {var} in {}", render(iter)), body);
                }
            }
            StmtKind::Match { scrutinee, arms, .. } => {
                self.line(&format!("match {} {{", render(scrutinee)));
                self.depth += 1;
                for (pattern, body) in arms {
                    self.block(&format!("{} =>", render(pattern)), body);
                }
                self.depth -= 1;
                self.line("}");
            }
            StmtKind::Block(body) => self.block("", body),
            StmtKind::Break => self.line("break;"),
            StmtKind::Continue => self.line("continue;"),
            StmtKind::Return => self.line("return;"),
            StmtKind::Rust(tokens) => self.line(&render(tokens)),
        }
    }
}

pub fn escape(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"").replace('{', "{{").replace('}', "}}")
}
