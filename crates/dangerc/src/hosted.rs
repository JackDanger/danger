//! A program as a static library that a host links (`danger build FILE.dg --lib`): its C entries
//! and the bytes in which the host posts a message to a process.
//!
//! ```text
//! int32_t  STEM_start(void);                 spawns every process and returns: 0, or -3 if it runs
//! int32_t  STEM_join(void);                  waits for the processes that are not daemons, then
//!                                            ends the run; after a shutdown, its status
//! int32_t  STEM_shutdown(int32_t mode);      0 drains, 1 cancels; returns once every thread ended
//! int32_t  STEM_post(uint32_t pid, const uint8_t *msg, size_t len);
//! int32_t  STEM_call(uint32_t pid, const uint8_t *msg, size_t len, uint64_t *reply);
//!                                            posts, then waits for the reply sent to the call
//! uint32_t STEM_pid_PROC(uint32_t index);    the pid of PROC[index], or UINT32_MAX
//! int32_t  STEM_cancelled(void);             1 once a shutdown cancels, for the host's effects
//! int32_t  STEM_danger_start(void);          start, then join: what `main` does
//! ```
//!
//! A message is posted in the wire form [`Shape`] gives it: little-endian integers of the type's own
//! width (`usize` and `isize` as 8 bytes), a `bool` as one byte, 0 or 1, an array's items in order, a
//! tuple's or struct's fields in order, an enum as its variant's index (u32, in declaration order)
//! and then that variant's fields, `Option` as a byte 0 or 1 and then the value, a `Vec` or `String`
//! as its length (u32) and then its items or UTF-8 bytes, and a `Pid` as a u32. `danger emit FILE.dg
//! --abi cpp` writes a C++ function per message that encodes it and posts it.

use std::fmt::Write;

use crate::ast::{Only, Program, Proc};
use crate::gen;
use crate::lexer::{render, Token};
use crate::sugar::split_top;

/// How a value travels from the host.
#[derive(Debug, Clone, PartialEq)]
pub enum Shape {
    /// An integer: its Rust name, its width in bytes and whether it is signed.
    Int(String, usize, bool),
    Bool,
    /// An array of the shape, as long as the expression says.
    Array(Box<Shape>, String),
    Tuple(Vec<Shape>),
    Option(Box<Shape>),
    Vec(Box<Shape>),
    Str,
    Pid,
    /// A struct or enum of the program, by name.
    Named(String),
}

/// The fields of a struct or of a variant, by name.
pub type Fields = Vec<(String, Shape)>;

/// A struct or enum of the program that a message may carry.
#[derive(Debug, Clone)]
pub enum Item {
    /// Named fields, or a tuple struct's (named `0`, `1`, ..).
    Struct { name: String, fields: Fields, tuple: bool },
    /// Each variant, with its fields, and whether they are named.
    Enum { name: String, variants: Vec<(String, Fields, bool)> },
}

impl Item {
    pub fn name(&self) -> &str {
        match self {
            Item::Struct { name, .. } | Item::Enum { name, .. } => name,
        }
    }
}

fn int(name: &str) -> Option<Shape> {
    let (width, signed) = match name {
        "u8" => (1, false),
        "u16" => (2, false),
        "u32" => (4, false),
        "u64" | "usize" => (8, false),
        "i8" => (1, true),
        "i16" => (2, true),
        "i32" => (4, true),
        "i64" | "isize" => (8, true),
        _ => return None,
    };
    Some(Shape::Int(name.to_string(), width, signed))
}

/// The shape of the type `tokens` names, when it has one: `items` are the program's structs and enums.
pub fn shape(tokens: &[Token], items: &[Item]) -> Option<Shape> {
    let text: Vec<&str> = tokens.iter().map(|t| t.text.as_str()).collect();
    match text.as_slice() {
        [one] => int(one).or_else(|| match *one {
            "bool" => Some(Shape::Bool),
            "String" => Some(Shape::Str),
            name => items.iter().any(|i| i.name() == name).then(|| Shape::Named(name.to_string())),
        }),
        ["(", ")"] => Some(Shape::Tuple(Vec::new())),
        ["Pid", "<", .., ">"] | ["danger_rt", "::", "Pid", "<", .., ">"] => Some(Shape::Pid),
        ["Option", "<", .., ">"] => Some(Shape::Option(Box::new(shape(&tokens[2..tokens.len() - 1], items)?))),
        ["Vec", "<", .., ">"] => Some(Shape::Vec(Box::new(shape(&tokens[2..tokens.len() - 1], items)?))),
        ["[", .., "]"] => {
            let inner = &tokens[1..tokens.len() - 1];
            let parts = split_top(inner, ";");
            let [item, len] = parts.as_slice() else { return None };
            Some(Shape::Array(Box::new(shape(item, items)?), render(len)))
        }
        ["(", .., ")"] => {
            let parts = split_top(&tokens[1..tokens.len() - 1], ",");
            let parts: Vec<_> = parts.into_iter().filter(|p| !p.is_empty()).collect();
            Some(Shape::Tuple(parts.iter().map(|p| shape(p, items)).collect::<Option<Vec<_>>>()?))
        }
        _ => None,
    }
}

/// The program's structs and enums whose fields all have a shape, without generics.
pub fn items(program: &Program) -> Vec<Item> {
    // Names first, so that a field may name an item declared after it; then drop any item a field of
    // which has no shape, until none goes.
    let mut parsed: Vec<(String, Vec<Token>)> = Vec::new();
    for item in &program.rust_items {
        if item.only == Some(Only::Model) || !(item.keyword == "struct" || item.keyword == "enum") {
            continue;
        }
        if let Some(name) = &item.name {
            parsed.push((name.clone(), item.body.clone()));
        }
    }
    let mut names: Vec<String> = parsed.iter().map(|(n, _)| n.clone()).collect();
    loop {
        let known: Vec<Item> = names.iter().map(|n| Item::Struct { name: n.clone(), fields: Vec::new(), tuple: false }).collect();
        let built: Vec<Item> = parsed.iter().filter(|(n, _)| names.contains(n)).filter_map(|(_, body)| item(body, &known)).collect();
        if built.len() == names.len() {
            return built;
        }
        names = built.iter().map(|i| i.name().to_string()).collect();
    }
}

/// Fields `a: T, ..` or `T, ..`, with their shapes.
fn fields(tokens: &[Token], named: bool, items: &[Item]) -> Option<Fields> {
    let mut out = Vec::new();
    for (k, part) in split_top(tokens, ",").into_iter().enumerate() {
        let mut part: &[Token] = &part;
        while part.first().is_some_and(|t| t.is("#")) {
            let close = part.iter().position(|t| t.is("]"))?;
            part = &part[close + 1..];
        }
        if part.first().is_some_and(|t| t.is("pub")) {
            part = &part[1..];
        }
        if part.is_empty() {
            continue;
        }
        if named {
            let colon = part.iter().position(|t| t.is(":"))?;
            out.push((render(&part[..colon]), shape(&part[colon + 1..], items)?));
        } else {
            out.push((k.to_string(), shape(part, items)?));
        }
    }
    Some(out)
}

fn item(body: &[Token], items: &[Item]) -> Option<Item> {
    let mut at = 0;
    while body.get(at).is_some_and(|t| t.is("pub") || t.is("(") || t.is("crate") || t.is(")")) {
        at += 1;
    }
    let keyword = body.get(at)?.text.clone();
    let name = body.get(at + 1)?.text.clone();
    let open = body.get(at + 2)?;
    if open.is("<") {
        return None;
    }
    let inner = |close: &str| -> Option<&[Token]> {
        let end = body.iter().rposition(|t| t.is(close))?;
        Some(&body[at + 3..end])
    };
    match (keyword.as_str(), open.text.as_str()) {
        ("struct", "{") => Some(Item::Struct { name, fields: fields(inner("}")?, true, items)?, tuple: false }),
        ("struct", "(") => Some(Item::Struct { name, fields: fields(inner(")")?, false, items)?, tuple: true }),
        ("struct", ";") => Some(Item::Struct { name, fields: Vec::new(), tuple: false }),
        ("enum", "{") => {
            let mut variants = Vec::new();
            for part in split_top(inner("}")?, ",") {
                let mut part: &[Token] = &part;
                while part.first().is_some_and(|t| t.is("#")) {
                    let close = part.iter().position(|t| t.is("]"))?;
                    part = &part[close + 1..];
                }
                match part {
                    [] => {}
                    [v] => variants.push((v.text.clone(), Vec::new(), false)),
                    [v, open, rest @ .., close] if open.is("(") && close.is(")") => variants.push((v.text.clone(), fields(rest, false, items)?, false)),
                    [v, open, rest @ .., close] if open.is("{") && close.is("}") => variants.push((v.text.clone(), fields(rest, true, items)?, true)),
                    _ => return None,
                }
            }
            Some(Item::Enum { name, variants })
        }
        _ => None,
    }
}

/// Rust: how a value of the shape is read from `__b`, as an expression of type `Option<T>`.
fn decode(shape: &Shape) -> String {
    match shape {
        Shape::Int(name, width, _) => format!("__dg_take(__b, {width}).map(|__x| {name}::from_le_bytes(__x.try_into().unwrap()))"),
        Shape::Bool => "__dg_take(__b, 1).and_then(|__x| match __x[0] { 0 => Some(false), 1 => Some(true), _ => None })".into(),
        Shape::Array(item, len) => format!(
            "(|| {{ let mut __v = Vec::with_capacity(({len}) as usize); for _ in 0..({len}) as usize {{ __v.push({}?); }} __v.try_into().ok() }})()",
            decode(item)
        ),
        Shape::Tuple(parts) => {
            let lets: String = parts.iter().enumerate().map(|(k, p)| format!("let __t{k} = {}?; ", decode(p))).collect();
            let names: Vec<String> = (0..parts.len()).map(|k| format!("__t{k}")).collect();
            let tuple = if parts.len() == 1 { format!("({},)", names[0]) } else { format!("({})", names.join(", ")) };
            format!("(|| {{ {lets}Some({tuple}) }})()")
        }
        Shape::Option(inner) => format!(
            "__dg_take(__b, 1).and_then(|__x| match __x[0] {{ 0 => Some(None), 1 => {}.map(Some), _ => None }})",
            decode(inner)
        ),
        Shape::Vec(inner) => format!(
            "(|| {{ let __n = u32::from_le_bytes(__dg_take(__b, 4)?.try_into().unwrap()) as usize; if __n > __b.len() {{ return None; }} let mut __v = Vec::with_capacity(__n); for _ in 0..__n {{ __v.push({}?); }} Some(__v) }})()",
            decode(inner)
        ),
        Shape::Str => "(|| { let __n = u32::from_le_bytes(__dg_take(__b, 4)?.try_into().unwrap()) as usize; String::from_utf8(__dg_take(__b, __n)?.to_vec()).ok() })()".into(),
        Shape::Pid => "__dg_take(__b, 4).and_then(|__x| { let __p = u32::from_le_bytes(__x.try_into().unwrap()) as usize; (__p <= pid::total()).then(|| danger_rt::Pid::new(__p)) })".into(),
        Shape::Named(name) => format!("<{name} as __DgWire>::read(__b)"),
    }
}

/// Rust: how a value of the shape is encoded into `__b: &mut Vec<u8>`, given an expression `expr` of type `&T`.
fn encode(shape: &Shape, expr: &str) -> String {
    match shape {
        Shape::Int(name, _, _) => match name.as_str() {
            "usize" => format!("__b.extend_from_slice(&((*({expr})) as u64).to_le_bytes());"),
            "isize" => format!("__b.extend_from_slice(&((*({expr})) as i64).to_le_bytes());"),
            _ => format!("__b.extend_from_slice(&({expr}).to_le_bytes());"),
        },
        Shape::Bool => format!("__b.push(u8::from(*({expr})));"),
        Shape::Pid => format!("__b.extend_from_slice(&(({expr}).index() as u32).to_le_bytes());"),
        Shape::Str => format!("{{ let __s: &str = ({expr}).as_str(); __b.extend_from_slice(&(__s.len() as u32).to_le_bytes()); __b.extend_from_slice(__s.as_bytes()); }}"),
        Shape::Array(item, _) => format!("for __e in ({expr}).iter() {{ {} }}", encode(item, "__e")),
        Shape::Vec(item) => format!("{{ let __v = ({expr}); __b.extend_from_slice(&(__v.len() as u32).to_le_bytes()); for __e in __v.iter() {{ {} }} }}", encode(item, "__e")),
        Shape::Option(inner) => format!("match ({expr}) {{ None => __b.push(0), Some(__e) => {{ __b.push(1); {} }} }}", encode(inner, "__e")),
        Shape::Tuple(parts) => {
            if parts.is_empty() {
                format!("let _ = ({expr});")
            } else {
                let body: String = parts.iter().enumerate().map(|(k, p)| encode(p, &format!("&__t.{k}"))).collect();
                format!("{{ let __t = ({expr}); {body} }}")
            }
        }
        Shape::Named(name) => format!("<{name} as __DgWire>::write({expr}, __b);"),
    }
}

/// Rust: the `__DgWire` reader and writer of each item, and `__dg_take`.
pub fn readers(items: &[Item]) -> String {
    let mut out = String::from(
        "#[allow(dead_code)]\nfn __dg_take<'a>(__b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> { if __b.len() < n { return None; } let (__h, __t) = __b.split_at(n); *__b = __t; Some(__h) }\n\
         pub trait __DgWire: Sized { fn read(__b: &mut &[u8]) -> Option<Self>; fn write(&self, __b: &mut Vec<u8>); }\n",
    );
    for item in items {
        match item {
            Item::Struct { name, fields, tuple } => {
                let lets: String = fields.iter().enumerate().map(|(k, (_, s))| format!("let __f{k} = {}?; ", decode(s))).collect();
                let (built, pat, write_body) = if fields.is_empty() {
                    (name.clone(), String::new(), String::new())
                } else if *tuple {
                    let binds = (0..fields.len()).map(|k| format!("__f{k}")).collect::<Vec<_>>().join(", ");
                    let puts: String = fields.iter().enumerate().map(|(k, (_, s))| encode(s, &format!("__f{k}"))).collect();
                    (format!("{name}({binds})"), format!("let {name}({binds}) = self; "), puts)
                } else {
                    let binds = fields.iter().enumerate().map(|(k, (f, _))| format!("{f}: __f{k}")).collect::<Vec<_>>().join(", ");
                    let puts: String = fields.iter().enumerate().map(|(k, (_, s))| encode(s, &format!("__f{k}"))).collect();
                    (format!("{name} {{ {binds} }}"), format!("let {name} {{ {binds} }} = self; "), puts)
                };
                let buf = if fields.is_empty() { "_b" } else { "__b" };
                writeln!(
                    out,
                    "#[allow(dead_code)] impl __DgWire for {name} {{ fn read(__b: &mut &[u8]) -> Option<Self> {{ {lets}Some({built}) }} fn write(&self, {buf}: &mut Vec<u8>) {{ {pat}{write_body} }} }}"
                )
                .unwrap();
            }
            Item::Enum { name, variants } => {
                let mut arms = String::new();
                let mut write_arms = String::new();
                for (k, (v, fields, named)) in variants.iter().enumerate() {
                    let lets: String = fields.iter().enumerate().map(|(j, (_, s))| format!("let __f{j} = {}?; ", decode(s))).collect();
                    let puts: String = fields.iter().enumerate().map(|(j, (_, s))| encode(s, &format!("__f{j}"))).collect();
                    let (built, pat) = if fields.is_empty() {
                        (format!("{name}::{v}"), format!("{name}::{v}"))
                    } else if *named {
                        let binds = fields.iter().enumerate().map(|(j, (f, _))| format!("{f}: __f{j}")).collect::<Vec<_>>().join(", ");
                        (format!("{name}::{v} {{ {binds} }}"), format!("{name}::{v} {{ {binds} }}"))
                    } else {
                        let binds = (0..fields.len()).map(|j| format!("__f{j}")).collect::<Vec<_>>().join(", ");
                        (format!("{name}::{v}({binds})"), format!("{name}::{v}({binds})"))
                    };
                    write!(arms, "{k} => {{ {lets}Some({built}) }} ").unwrap();
                    write!(write_arms, "{pat} => {{ __b.extend_from_slice(&({k}u32).to_le_bytes()); {puts} }} ").unwrap();
                }
                writeln!(
                    out,
                    "#[allow(dead_code)] impl __DgWire for {name} {{ fn read(__b: &mut &[u8]) -> Option<Self> {{ let __tag = u32::from_le_bytes(__dg_take(__b, 4)?.try_into().unwrap()); match __tag {{ {arms}_ => None }} }} fn write(&self, __b: &mut Vec<u8>) {{ match self {{ {write_arms}}} }} }}"
                )
                .unwrap();
            }
        }
    }
    out
}

/// What of the native runtime the library's start makes.
pub struct Runtime<'a> {
    pub mail: bool,
    pub gated: bool,
    pub transport: &'a str,
    /// The arguments after `globals` of each process's function: `, mailboxes`, `, gates`.
    pub args: &'a str,
    /// The locks a `lock .. until` waits for, whose condition variables a cancel wakes.
    pub waits: &'a std::collections::BTreeSet<String>,
}

/// The processes that have a mailbox the host can post to, with the shape of their message.
pub fn postable<'a>(program: &'a Program, items: &[Item]) -> Vec<(&'a Proc, Option<Shape>)> {
    program.procs.iter().filter_map(|p| p.mailbox.as_ref().map(|m| (p, shape(&m.message, items)))).collect()
}

/// How a reply of the type widens to the `uint64_t` that `STEM_call` gives the host, if it does:
/// an integer (a signed one sign-extended) or a bool.
fn widened(reply: &str) -> Option<&'static str> {
    match reply {
        "u8" | "u16" | "u32" | "u64" | "usize" | "bool" => Some(" as u64"),
        "i8" | "i16" | "i32" | "i64" | "isize" => Some(" as i64 as u64"),
        _ => None,
    }
}

/// The processes the host may call (`STEM_call`): a mailbox it can post to, whose `reply` is a word.
pub fn callable<'a>(program: &'a Program, items: &[Item]) -> Vec<(&'a Proc, Shape, String)> {
    postable(program, items)
        .into_iter()
        .filter_map(|(p, shape)| {
            let reply = render(p.mailbox.as_ref()?.reply.as_ref()?);
            widened(&reply)?;
            Some((p, shape?, reply))
        })
        .collect()
}

/// The processes the host may call (`STEM_call_bytes`): a mailbox it can post to, whose `reply` has a wire form.
pub fn callable_bytes<'a>(program: &'a Program, items: &[Item]) -> Vec<(&'a Proc, Shape, Shape, String)> {
    postable(program, items)
        .into_iter()
        .filter_map(|(p, msg_shape)| {
            let reply_ty = p.mailbox.as_ref()?.reply.as_ref()?;
            let reply_shape = shape(reply_ty, items)?;
            Some((p, msg_shape?, reply_shape, render(reply_ty)))
        })
        .collect()
}

/// The pids past the host's own at which callers wait for replies, as many calls at once.
const CALL_SLOTS: usize = 64;

/// The library's C entries: its life (start, join, shutdown), the post and each process's pid.
pub fn entries(program: &Program, name: &str, rt: Runtime) -> String {
    let items = items(program);
    let mut out = String::new();
    out.push_str(&readers(&items));
    // The host is one pid past the processes: a message it posts comes from there, and its mailbox,
    // which nobody reads, takes what a process sends back to the sender of a post.
    let transport = rt.transport;
    out.push_str("\nmod __dg_lib {\nuse super::*;\nuse danger_rt::native::life;\nuse std::sync::atomic::{AtomicBool, Ordering::SeqCst};\nuse std::thread::JoinHandle;\n\n");
    // A run is started, then ended by its processes (`join`) or by the host (`shutdown`); its status
    // stays until the next start, so a join after a shutdown gives it. Starts and ends take `LIFE`.
    out.push_str("#[derive(Default)]\npub struct Run { pub generation: u64, pub waited: Vec<JoinHandle<()>>, pub others: Vec<JoinHandle<()>> }\n");
    out.push_str("pub enum State { Idle, Running(Run), Ending(u64), Done(u64, i32) }\n");
    out.push_str("pub static RUN: std::sync::Mutex<State> = std::sync::Mutex::new(State::Idle);\npub static LIFE: std::sync::Mutex<u64> = std::sync::Mutex::new(0);\npub static PANICKED: AtomicBool = AtomicBool::new(false);\n");
    let calls = if rt.mail { callable(program, &items) } else { Vec::new() };
    let byte_calls = if rt.mail { callable_bytes(program, &items) } else { Vec::new() };
    if rt.mail {
        writeln!(out, "pub static MAILBOXES: std::sync::RwLock<Option<&'static danger_rt::native::{transport}<__Message>>> = std::sync::RwLock::new(None);").unwrap();
    }
    if !byte_calls.is_empty() {
        // Each call waits at a pid of its own past the host's, so that a reply finds its caller.
        writeln!(out, "pub const CALL_SLOTS: usize = {CALL_SLOTS};").unwrap();
        out.push_str(
            "/// The pids at which no call waits, and whether the run that made them has ended.
             pub struct Calls { pub free: std::sync::Mutex<Vec<usize>>, pub freed: std::sync::Condvar, pub ended: AtomicBool }
             pub static CALLS: std::sync::RwLock<Option<&'static Calls>> = std::sync::RwLock::new(None);
             fn take_slot(calls: &Calls) -> Option<usize> {
             \x20   let mut free = calls.free.lock().unwrap_or_else(|e| e.into_inner());
             \x20   loop {
             \x20       if calls.ended.load(SeqCst) { return None; }
             \x20       if let Some(slot) = free.pop() { return Some(slot); }
             \x20       free = calls.freed.wait(free).unwrap_or_else(|e| e.into_inner());
             \x20   }
}
             fn give_slot(calls: &Calls, slot: usize) { calls.free.lock().unwrap_or_else(|e| e.into_inner()).push(slot); calls.freed.notify_one(); }
\n",
        );
    }
    out.push_str(
        "/// Spawns a process: it is alive until its function returns, and a cancel ends it quietly.\n\
         pub fn spawn(name: String, run: impl FnOnce() + Send + 'static) -> JoinHandle<()> {\n\
         \x20   life::ALIVE.fetch_add(1, SeqCst);\n\
         \x20   std::thread::Builder::new().name(name).spawn(move || {\n\
         \x20       let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));\n\
         \x20       if let Err(why) = ended { if !why.is::<life::Cancelled>() { PANICKED.store(true, SeqCst); } }\n\
         \x20       life::ALIVE.fetch_sub(1, SeqCst);\n\
         \x20       life::EPOCH.fetch_add(1, SeqCst);\n\
         \x20   }).unwrap()\n}\n\n",
    );
    // A cancelled process unwinds with `life::Cancelled`, which no panic message announces.
    out.push_str(
        "pub fn quiet_cancels() {\n    static ONCE: std::sync::Once = std::sync::Once::new();\n    ONCE.call_once(|| {\n        let report = std::panic::take_hook();\n        std::panic::set_hook(Box::new(move |info| if !info.payload().is::<life::Cancelled>() { report(info) }));\n    });\n}\n\n",
    );
    out.push_str("pub fn start() -> i32 {\n    let mut generation = LIFE.lock().unwrap_or_else(|e| e.into_inner());\n    let mut run = RUN.lock().unwrap_or_else(|e| e.into_inner());\n    if matches!(*run, State::Running(_)) { return -3; }\n    *generation += 1;\n    quiet_cancels();\n    life::reset();\n    PANICKED.store(false, SeqCst);\n");
    out.push_str("    let globals: &'static __Globals = Box::leak(Box::new(__Globals::new()));\n");
    if rt.mail {
        let slots = if byte_calls.is_empty() { "" } else { " + CALL_SLOTS" };
        writeln!(out, "    let mailboxes: &'static danger_rt::native::{transport}<__Message> = Box::leak(Box::new(danger_rt::native::{transport}::new(pid::total() + 1{slots})));").unwrap();
        out.push_str("    *MAILBOXES.write().unwrap_or_else(|e| e.into_inner()) = Some(mailboxes);\n    life::on_cancel(Box::new(move || mailboxes.wake_all()));\n");
        if !byte_calls.is_empty() {
            // A cancel ends every call at once: it marks the run's calls ended, then wakes each wait.
            out.push_str(
                "    let calls: &'static Calls = Box::leak(Box::new(Calls { free: std::sync::Mutex::new((pid::total() + 1..pid::total() + 1 + CALL_SLOTS).rev().collect()), freed: std::sync::Condvar::new(), ended: AtomicBool::new(false) }));\n\
                 \x20   *CALLS.write().unwrap_or_else(|e| e.into_inner()) = Some(calls);\n\
                 \x20   life::on_cancel(Box::new(move || { calls.ended.store(true, SeqCst); drop(calls.free.lock()); calls.freed.notify_all(); mailboxes.wake_all(); }));\n",
            );
        }
    }
    if rt.gated {
        out.push_str("    let gates: &'static danger_rt::native::Gates = Box::leak(Box::new(danger_rt::native::Gates::new(pid::total())));\n    life::on_cancel(Box::new(move || gates.wake_all()));\n");
    }
    for lock in rt.waits {
        let shared = program.shared.iter().find(|s| &s.name == lock);
        let indexed = shared.is_some_and(|s| matches!(&s.kind, crate::ast::SharedKind::Mutex { len: Some(_), .. }));
        let root = if shared.is_some_and(|s| s.align.is_some()) { format!("globals.{lock}.0") } else { format!("globals.{lock}") };
        if indexed {
            writeln!(out, "    life::on_cancel(Box::new(move || for (__m, __c) in {root}.iter().zip(globals.{lock}__released.iter()) {{ drop(__m.lock()); __c.notify_all(); }}));").unwrap();
        } else {
            writeln!(out, "    life::on_cancel(Box::new(move || {{ drop({root}.lock()); globals.{lock}__released.notify_all(); }}));").unwrap();
        }
    }
    out.push_str("    let mut started = Run { generation: *generation, ..Run::default() };\n");
    for proc in &program.procs {
        let n = &proc.name;
        let start = gen::index_start(proc);
        let call = if proc.index.is_some() {
            format!("proc_{n}(globals{}, pid::base_{n}() + k, {start} + k)", rt.args)
        } else {
            format!("proc_{n}(globals{}, pid::base_{n}())", rt.args)
        };
        let list = if proc.daemon || proc.dormant { "others" } else { "waited" };
        writeln!(out, "    for k in 0..pid::count_{n}() {{ started.{list}.push(spawn(format!(\"{n}[{{k}}]\"), move || {call})); }}").unwrap();
    }
    out.push_str("    life::OPEN.store(true, SeqCst);\n    *run = State::Running(started);\n    0\n}\n\n");
    out.push_str(
        "/// Ends a run: no more posts, a drain if asked, then a cancel, and every thread joined. Takes `LIFE`.\n\
         fn end(run: Run, drain: bool) -> i32 {\n\
         \x20   life::OPEN.store(false, SeqCst);\n\
         \x20   while life::POSTING.load(SeqCst) != 0 { std::thread::yield_now(); }\n\
         \x20   if drain { while !life::quiescent(std::time::Duration::from_millis(10)) {} }\n\
         \x20   life::cancel();\n\
         \x20   for handle in run.waited.into_iter().chain(run.others) { let _ = handle.join(); }\n\
         \x20   // A concurrent join holds the handles it waits for: wait for those threads to end too.\n\
         \x20   while life::ALIVE.load(SeqCst) != 0 { std::thread::sleep(std::time::Duration::from_millis(1)); }\n",
    );
    if rt.mail {
        out.push_str("    *MAILBOXES.write().unwrap_or_else(|e| e.into_inner()) = None;\n");
    }
    out.push_str("    if PANICKED.load(SeqCst) { -4 } else { 0 }\n}\n\n");
    out.push_str(
        "/// Waits for the processes that are not daemons; when they end, the run ends (its daemons are\n\
         /// cancelled). After a shutdown, the run's status.\n\
         pub fn join() -> i32 {\n\
         \x20   let found = match &mut *RUN.lock().unwrap_or_else(|e| e.into_inner()) {\n\
         \x20       State::Running(run) => Some((run.generation, std::mem::take(&mut run.waited))),\n\
         \x20       State::Done(_, status) => return *status,\n\
         \x20       State::Idle => return -3,\n\
         \x20       State::Ending(_) => None,\n\
         \x20   };\n\
         \x20   // A shutdown is ending the run: its status, once it has (`RUN` is not held while `LIFE` is awaited).\n\
         \x20   let Some((generation, waited)) = found else {\n\
         \x20       let _life = LIFE.lock().unwrap_or_else(|e| e.into_inner());\n\
         \x20       return match &*RUN.lock().unwrap_or_else(|e| e.into_inner()) { State::Done(_, status) => *status, _ => -3 };\n\
         \x20   };\n\
         \x20   for handle in waited { let _ = handle.join(); }\n\
         \x20   let _life = LIFE.lock().unwrap_or_else(|e| e.into_inner());\n\
         \x20   let mut state = RUN.lock().unwrap_or_else(|e| e.into_inner());\n\
         \x20   match std::mem::replace(&mut *state, State::Ending(generation)) {\n\
         \x20       State::Running(run) if run.generation == generation => { drop(state); let status = end(run, false); *RUN.lock().unwrap_or_else(|e| e.into_inner()) = State::Done(generation, status); status }\n\
         \x20       State::Done(g, status) if g == generation => { *state = State::Done(g, status); status }\n\
         \x20       // A shutdown ended this run and another started: this run's status went with it.\n\
         \x20       other => { *state = other; if PANICKED.load(SeqCst) { -4 } else { 0 } }\n\
         \x20   }\n}\n\n",
    );
    out.push_str(
        "pub fn shutdown(mode: i32) -> i32 {\n\
         \x20   if mode != 0 && mode != 1 { return -1; }\n\
         \x20   let _life = LIFE.lock().unwrap_or_else(|e| e.into_inner());\n\
         \x20   let mut state = RUN.lock().unwrap_or_else(|e| e.into_inner());\n\
         \x20   let run = match std::mem::replace(&mut *state, State::Idle) { State::Running(run) => run, other => { *state = other; return -3; } };\n\
         \x20   *state = State::Ending(run.generation);\n\
         \x20   drop(state);\n\
         \x20   let generation = run.generation;\n\
         \x20   let status = end(run, mode == 0);\n\
         \x20   *RUN.lock().unwrap_or_else(|e| e.into_inner()) = State::Done(generation, status);\n\
         \x20   status\n}\n\n",
    );
    // The post: decoded for the process it is addressed to.
    out.push_str("pub fn post(to: usize, mut bytes: &[u8]) -> i32 {\n");
    if rt.mail {
        out.push_str("    let __b = &mut bytes;\n    let message: Option<__Message> = ");
        let mut chain = String::new();
        for (proc, shape) in postable(program, &items) {
            let n = &proc.name;
            let read = match &shape {
                Some(shape) => format!("{{ let __m = {}; if __b.is_empty() {{ __m }} else {{ None }} }}", decode(shape)),
                None => "None".into(),
            };
            write!(chain, "if to >= pid::base_{n}() && to < pid::base_{n}() + pid::count_{n}() {{ let __m: Option<{}> = {read}; match __m {{ Some(m) => Some(__Envelope::wrap(m)), None => return -2 }} }} else ", gen::message_type(proc)).unwrap();
        }
        chain.push_str("{ return -1 };\n");
        out.push_str(&chain);
        out.push_str("    let Some(message) = message else { return -2 };\n    let Some(mailboxes) = *MAILBOXES.read().unwrap_or_else(|e| e.into_inner()) else { return -3 };\n    mailboxes.send(to, pid::total(), message);\n    0\n}\n");
    } else {
        out.push_str("    let _ = (to, &mut bytes);\n    -1\n}\n");
    }
    // The call: the post from a pid of its own, and the wait for the reply sent to it.
    out.push_str("pub fn call(to: usize, mut bytes: &[u8], reply: &mut u64) -> i32 {\n");
    if calls.is_empty() {
        out.push_str("    let _ = (to, &mut bytes, reply);\n    -1\n}\n");
    } else {
        out.push_str("    let __b = &mut bytes;\n    let Some(mailboxes) = *MAILBOXES.read().unwrap_or_else(|e| e.into_inner()) else { return -3 };\n    let Some(calls) = *CALLS.read().unwrap_or_else(|e| e.into_inner()) else { return -3 };\n");
        for (proc, shape, ty) in &calls {
            let n = &proc.name;
            writeln!(
                out,
                "    if to >= pid::base_{n}() && to < pid::base_{n}() + pid::count_{n}() {{\n\
                 \x20       let __m: Option<{msg}> = {{ let __m = {read}; if __b.is_empty() {{ __m }} else {{ None }} }};\n\
                 \x20       let Some(message) = __m else {{ return -2 }};\n\
                 \x20       let Some(slot) = take_slot(calls) else {{ return -3 }};\n\
                 \x20       life::POSTING.fetch_add(1, SeqCst);\n\
                 \x20       if !life::OPEN.load(SeqCst) {{ life::POSTING.fetch_sub(1, SeqCst); give_slot(calls, slot); return -3; }}\n\
                 \x20       mailboxes.clear(slot);\n\
                 \x20       mailboxes.send(to, slot, __Envelope::wrap(message));\n\
                 \x20       life::POSTING.fetch_sub(1, SeqCst);\n\
                 \x20       let got = mailboxes.await_reply(slot, &calls.ended);\n\
                 \x20       give_slot(calls, slot);\n\
                 \x20       return match got {{ Some((_, m)) => {{ *reply = (<{ty} as __Envelope>::unwrap(m)){wide}; 0 }} None => -3 }};\n\
                 \x20   }}",
                msg = gen::message_type(proc),
                read = decode(shape),
                wide = widened(ty).unwrap(),
            )
            .unwrap();
        }
        out.push_str("    -1\n}\n");
    }
    out.push_str("pub fn call_bytes(to: usize, mut bytes: &[u8]) -> Result<Vec<u8>, i32> {\n");
    if byte_calls.is_empty() {
        out.push_str("    let _ = (to, &mut bytes);\n    Err(-1)\n}\n");
    } else {
        out.push_str("    let __b = &mut bytes;\n    let Some(mailboxes) = *MAILBOXES.read().unwrap_or_else(|e| e.into_inner()) else { return Err(-3) };\n    let Some(calls) = *CALLS.read().unwrap_or_else(|e| e.into_inner()) else { return Err(-3) };\n");
        for (proc, msg_shape, reply_shape, ty) in &byte_calls {
            let n = &proc.name;
            writeln!(
                out,
                "    if to >= pid::base_{n}() && to < pid::base_{n}() + pid::count_{n}() {{\n\
                 \x20       let __m: Option<{msg}> = {{ let __m = {read}; if __b.is_empty() {{ __m }} else {{ None }} }};\n\
                 \x20       let Some(message) = __m else {{ return Err(-2) }};\n\
                 \x20       let Some(slot) = take_slot(calls) else {{ return Err(-3) }};\n\
                 \x20       life::POSTING.fetch_add(1, SeqCst);\n\
                 \x20       if !life::OPEN.load(SeqCst) {{ life::POSTING.fetch_sub(1, SeqCst); give_slot(calls, slot); return Err(-3); }}\n\
                 \x20       mailboxes.clear(slot);\n\
                 \x20       mailboxes.send(to, slot, __Envelope::wrap(message));\n\
                 \x20       life::POSTING.fetch_sub(1, SeqCst);\n\
                 \x20       let got = mailboxes.await_reply(slot, &calls.ended);\n\
                 \x20       give_slot(calls, slot);\n\
                 \x20       return match got {{\n\
                 \x20           Some((_, m)) => {{\n\
                 \x20               let __reply: {ty} = <{ty} as __Envelope>::unwrap(m);\n\
                 \x20               let mut __out = Vec::new();\n\
                 \x20               {{ let __b: &mut Vec<u8> = &mut __out; {write} }}\n\
                 \x20               Ok(__out)\n\
                 \x20           }}\n\
                 \x20           None => Err(-3),\n\
                 \x20       }};\n\
                 \x20   }}",
                msg = gen::message_type(proc),
                read = decode(msg_shape),
                write = encode(reply_shape, "&__reply"),
            )
            .unwrap();
        }
        out.push_str("    Err(-1)\n}\n");
    }
    out.push_str("}\n\n");
    // The C entries.
    writeln!(out, "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_start() -> i32 {{ __dg_lib::start() }}").unwrap();
    writeln!(out, "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_join() -> i32 {{ __dg_lib::join() }}").unwrap();
    writeln!(out, "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_shutdown(mode: i32) -> i32 {{ __dg_lib::shutdown(mode) }}").unwrap();
    writeln!(out, "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_cancelled() -> i32 {{ danger_rt::native::life::CANCEL.load(std::sync::atomic::Ordering::SeqCst) as i32 }}").unwrap();
    writeln!(out, "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_danger_start() -> i32 {{ match __dg_lib::start() {{ 0 => __dg_lib::join(), failed => failed }} }}").unwrap();
    writeln!(
        out,
        "/// # Safety\n/// `msg` points at `len` bytes, or `len` is 0.\n#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {name}_post(pid: u32, msg: *const u8, len: usize) -> i32 {{\n\
         \x20   use std::sync::atomic::Ordering::SeqCst;\n\
         \x20   use danger_rt::native::life;\n\
         \x20   life::POSTING.fetch_add(1, SeqCst);\n\
         \x20   let posted = if !life::OPEN.load(SeqCst) {{ -3 }} else {{\n\
         \x20       let bytes: &[u8] = if len == 0 || msg.is_null() {{ &[] }} else {{ unsafe {{ std::slice::from_raw_parts(msg, len) }} }};\n\
         \x20       __dg_lib::post(pid as usize, bytes)\n\
         \x20   }};\n\
         \x20   life::POSTING.fetch_sub(1, SeqCst);\n\
         \x20   posted\n}}"
    )
    .unwrap();
    writeln!(
        out,
        "/// # Safety\n/// `msg` points at `len` bytes, or `len` is 0; `reply` is null or points at a `u64`.\n#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {name}_call(pid: u32, msg: *const u8, len: usize, reply: *mut u64) -> i32 {{\n\
         \x20   let bytes: &[u8] = if len == 0 || msg.is_null() {{ &[] }} else {{ unsafe {{ std::slice::from_raw_parts(msg, len) }} }};\n\
         \x20   let mut got: u64 = 0;\n\
         \x20   let called = __dg_lib::call(pid as usize, bytes, &mut got);\n\
         \x20   if called == 0 && !reply.is_null() {{ unsafe {{ *reply = got; }} }}\n\
         \x20   called\n}}"
    )
    .unwrap();
    writeln!(
        out,
        "/// # Safety\n/// `msg` points at `len` bytes, or `len` is 0; if `put` is `Some`, it accepts `(slot, ptr, len)`.\n#[unsafe(no_mangle)]\npub unsafe extern \"C\" fn {name}_call_bytes(pid: u32, msg: *const u8, len: usize, put: Option<unsafe extern \"C\" fn(*mut core::ffi::c_void, *const u8, usize)>, slot: *mut core::ffi::c_void) -> i32 {{\n\
         \x20   let bytes: &[u8] = if len == 0 || msg.is_null() {{ &[] }} else {{ unsafe {{ std::slice::from_raw_parts(msg, len) }} }};\n\
         \x20   match __dg_lib::call_bytes(pid as usize, bytes) {{\n\
         \x20       Ok(reply) => {{\n\
         \x20           if let Some(put) = put {{\n\
         \x20               unsafe {{ put(slot, reply.as_ptr(), reply.len()); }}\n\
         \x20           }}\n\
         \x20           0\n\
         \x20       }}\n\
         \x20       Err(code) => code,\n\
         \x20   }}\n}}"
    )
    .unwrap();
    for proc in &program.procs {
        let n = &proc.name;
        let start = gen::index_start(proc);
        writeln!(
            out,
            "#[unsafe(no_mangle)]\npub extern \"C\" fn {name}_pid_{n}(index: u32) -> u32 {{ let k = (index as usize).wrapping_sub({start}); if k < pid::count_{n}() {{ (pid::base_{n}() + k) as u32 }} else {{ u32::MAX }} }}"
        )
        .unwrap();
    }
    out
}

/// C++: the type of a parameter that carries the shape, when a wrapper can take it.
fn cpp_type(shape: &Shape) -> Option<String> {
    Some(match shape {
        Shape::Int(name, width, signed) => match name.as_str() {
            "usize" => "std::uint64_t".into(),
            "isize" => "std::int64_t".into(),
            _ => format!("std::{}int{}_t", if *signed { "" } else { "u" }, width * 8),
        },
        Shape::Bool => "bool".into(),
        Shape::Pid => "std::uint32_t".into(),
        Shape::Str => "std::string_view".into(),
        Shape::Array(item, len) => format!("const std::array<{}, {len}> &", cpp_type(item)?),
        Shape::Option(item) => format!("const std::optional<{}> &", cpp_value(item)?),
        Shape::Vec(item) => format!("const std::vector<{}> &", cpp_value(item)?),
        Shape::Tuple(_) | Shape::Named(_) => return None,
    })
}

/// C++: the value type of an element, for a container.
fn cpp_value(shape: &Shape) -> Option<String> {
    match shape {
        Shape::Array(item, len) => Some(format!("std::array<{}, {len}>", cpp_value(item)?)),
        Shape::Option(_) | Shape::Vec(_) | Shape::Str | Shape::Tuple(_) | Shape::Named(_) => None,
        other => cpp_type(other),
    }
}

/// C++ statements that append `value`, of the shape, to the vector `b`.
fn cpp_put(shape: &Shape, value: &str, depth: usize) -> String {
    match shape {
        Shape::Int(..) | Shape::Pid => format!("danger_wire::put<{}>(b, {value});", cpp_type(shape).unwrap()),
        Shape::Bool => format!("b.push_back({value} ? 1 : 0);"),
        Shape::Str => format!("danger_wire::put<std::uint32_t>(b, static_cast<std::uint32_t>({value}.size())); b.insert(b.end(), {value}.begin(), {value}.end());"),
        Shape::Array(item, _) => format!("for (const auto & x{depth} : {value}) {{ {} }}", cpp_put(item, &format!("x{depth}"), depth + 1)),
        Shape::Vec(item) => format!(
            "danger_wire::put<std::uint32_t>(b, static_cast<std::uint32_t>({value}.size())); for (const auto & x{depth} : {value}) {{ {} }}",
            cpp_put(item, &format!("x{depth}"), depth + 1)
        ),
        Shape::Option(item) => format!("b.push_back({value} ? 1 : 0); if ({value}) {{ {} }}", cpp_put(item, &format!("(*{value})"), depth + 1)),
        Shape::Tuple(_) | Shape::Named(_) => unreachable!("a wrapper takes no tuple or item field"),
    }
}

/// Standalone C99/C++ header declaring the `STEM_*` ABI entries written beside a `--lib` archive.
pub fn c_header(program: &Program, stem: &str, exports: &[String]) -> String {
    let upper: String = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' })
        .collect();
    let guard = format!("DANGER_LIB_{upper}_H");
    let mut standard = std::collections::BTreeSet::new();
    let mut out = String::new();
    writeln!(out, "#ifndef {guard}\n#define {guard}\n\n#include <stddef.h>\n#include <stdint.h>\n\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n").unwrap();
    out.push_str("#ifndef DANGER_PUT_DEFINED\n#define DANGER_PUT_DEFINED\ntypedef void (*danger_put)(void *slot, const uint8_t *bytes, size_t len);\n#endif\n\n");
    for (ret, f, args) in [
        ("int32_t", "start", "void"),
        ("int32_t", "join", "void"),
        ("int32_t", "shutdown", "int32_t mode"),
        ("int32_t", "cancelled", "void"),
        ("int32_t", "danger_start", "void"),
        ("int32_t", "post", "uint32_t pid, const uint8_t *msg, size_t len"),
        ("int32_t", "call", "uint32_t pid, const uint8_t *msg, size_t len, uint64_t *reply"),
        ("int32_t", "call_bytes", "uint32_t pid, const uint8_t *msg, size_t len, danger_put put, void *slot"),
    ] {
        let sym = format!("{stem}_{f}");
        standard.insert(sym.clone());
        writeln!(out, "{ret} {sym}({args});").unwrap();
    }
    for proc in &program.procs {
        let sym = format!("{stem}_pid_{}", proc.name);
        standard.insert(sym.clone());
        writeln!(out, "uint32_t {sym}(uint32_t index);").unwrap();
    }
    let extra: Vec<&str> = exports.iter().map(String::as_str).filter(|s| !standard.contains(*s)).collect();
    if !extra.is_empty() {
        writeln!(out, "\n/* Additional exported symbols: {} */", extra.join(", ")).unwrap();
    }
    out.push_str("\n#ifdef __cplusplus\n}\n#endif\n\n#endif\n");
    out
}

/// C++ for `danger emit --abi cpp`: the library's C entries (`decls`, outside any namespace), and, in
/// the header's namespace, the tag of each message enum and a function per message that encodes and
/// posts it, `STEM_post_PROC_VARIANT(index, fields..)` (`STEM_post_PROC` for a message that is no
/// enum), which returns what `STEM_post` does.
pub fn cpp(program: &Program, stem: &str) -> (String, String) {
    if program.procs.is_empty() && program.effects.is_empty() {
        return (String::new(), String::new());
    }
    let items = items(program);
    let mut decls = String::from("// The entries of `danger build FILE.dg --lib`: see docs/cli.md, \"A runtime that a host links\".\nextern \"C\" {\n");
    decls.push_str("#ifndef DANGER_PUT_DEFINED\n#define DANGER_PUT_DEFINED\n// Takes a reply or effect result in the wire form: the callee calls it once, and it copies the bytes.\ntypedef void (*danger_put)(void *slot, const std::uint8_t *bytes, std::size_t len);\n#endif\n");
    for (ret, f, args) in [
        ("std::int32_t", "start", "void"),
        ("std::int32_t", "join", "void"),
        ("std::int32_t", "shutdown", "std::int32_t mode"),
        ("std::int32_t", "cancelled", "void"),
        ("std::int32_t", "danger_start", "void"),
        ("std::int32_t", "post", "std::uint32_t pid, const std::uint8_t *msg, std::size_t len"),
        ("std::int32_t", "call", "std::uint32_t pid, const std::uint8_t *msg, std::size_t len, std::uint64_t *reply"),
        ("std::int32_t", "call_bytes", "std::uint32_t pid, const std::uint8_t *msg, std::size_t len, danger_put put, void *slot"),
    ] {
        writeln!(decls, "{ret} {stem}_{f}({args});").unwrap();
    }
    for proc in &program.procs {
        writeln!(decls, "std::uint32_t {stem}_pid_{}(std::uint32_t index);", proc.name).unwrap();
    }
    decls.push_str(&effect_prototypes(program));
    decls.push_str("}\n\n");
    let mut body = String::from(
        "\n// Messages that the host posts to a process of the library, in its wire form (src/hosted.rs).\n\
         namespace danger_wire {\n\
         static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, \"the wire form is little-endian\");\n\
         template <class T> inline void put(std::vector<std::uint8_t> & b, T v) { unsigned char raw[sizeof(T)]; std::memcpy(raw, &v, sizeof(T)); b.insert(b.end(), raw, raw + sizeof(T)); }\n\
         inline void put_vec(void *slot, const std::uint8_t *bytes, std::size_t len) { auto *out = static_cast<std::vector<std::uint8_t> *>(slot); if (out) { out->assign(bytes, bytes + len); } }\n\
         } // namespace danger_wire\n\
         constexpr std::int32_t POST_OK = 0, POST_NO_MAILBOX = -1, POST_MALFORMED = -2, POST_NOT_RUNNING = -3;\n\
         constexpr std::int32_t SHUTDOWN_DRAIN = 0, SHUTDOWN_CANCEL = 1;\n",
    );
    let mut tagged = std::collections::BTreeSet::new();
    let calls: Vec<String> = callable(program, &items).iter().map(|(p, _, _)| p.name.clone()).collect();
    let byte_calls: Vec<String> = callable_bytes(program, &items).iter().map(|(p, _, _, _)| p.name.clone()).collect();
    for (proc, shape) in postable(program, &items) {
        let p = &proc.name;
        let wrapper = |name: &str, fields: &[(String, Shape)], tag: Option<usize>, mode: &str| -> String {
            let mut params = vec!["std::uint32_t index".to_string()];
            let mut puts = String::new();
            if let Some(tag) = tag {
                puts.push_str(&format!("danger_wire::put<std::uint32_t>(b, {tag}u); "));
            }
            for (k, (f, s)) in fields.iter().enumerate() {
                let arg = if f.chars().all(|c| c.is_ascii_digit()) { format!("f{k}") } else { f.clone() };
                let Some(ty) = cpp_type(s) else {
                    return format!("// {name}: a field of type {s:?} has no C++ parameter: encode it and call {stem}_post\n");
                };
                params.push(format!("{ty} {arg}"));
                puts.push_str(&cpp_put(s, &arg, 0));
                puts.push(' ');
            }
            let (entry, reply) = match mode {
                "word" => {
                    params.push("std::uint64_t *reply".into());
                    ("call", ", reply")
                }
                "wire_put" => {
                    params.push("danger_put put".into());
                    params.push("void *slot".into());
                    ("call_bytes", ", put, slot")
                }
                "wire_vec" => {
                    params.push("std::vector<std::uint8_t> *reply".into());
                    ("call_bytes", ", danger_wire::put_vec, reply")
                }
                _ => ("post", ""),
            };
            format!(
                "inline std::int32_t {name}({}) {{ std::vector<std::uint8_t> b; {puts}return {stem}_{entry}({stem}_pid_{p}(index), b.data(), b.size(){reply}); }}\n",
                params.join(", ")
            )
        };
        let post = |name: &str, fields: &[(String, Shape)], tag: Option<usize>| -> String {
            let mut out = wrapper(name, fields, tag, "post");
            if calls.contains(p) {
                let call_name = name.replacen(&format!("{stem}_post_"), &format!("{stem}_call_"), 1);
                out.push_str(&wrapper(&call_name, fields, tag, "word"));
            } else if byte_calls.contains(p) {
                let call_name = name.replacen(&format!("{stem}_post_"), &format!("{stem}_call_"), 1);
                out.push_str(&wrapper(&call_name, fields, tag, "wire_put"));
                out.push_str(&wrapper(&call_name, fields, tag, "wire_vec"));
            }
            if byte_calls.contains(p) {
                let bytes_name = name.replacen(&format!("{stem}_post_"), &format!("{stem}_call_bytes_"), 1);
                out.push_str(&wrapper(&bytes_name, fields, tag, "wire_put"));
            }
            out
        };
        match &shape {
            None => writeln!(body, "// {p}: its message `{}` has no wire form, so the host cannot post to it", render(&proc.mailbox.as_ref().unwrap().message)).unwrap(),
            Some(Shape::Named(n)) => match items.iter().find(|i| i.name() == n) {
                Some(Item::Enum { name, variants }) => {
                    if tagged.insert(name.clone()) {
                        let members: String = variants.iter().enumerate().map(|(k, (v, _, _))| format!("{v} = {k}, ")).collect();
                        writeln!(body, "enum class {name}Tag : std::uint32_t {{ {members}}};").unwrap();
                    }
                    for (k, (v, fields, _)) in variants.iter().enumerate() {
                        body.push_str(&post(&format!("{stem}_post_{p}_{v}"), fields, Some(k)));
                    }
                }
                Some(Item::Struct { fields, .. }) => body.push_str(&post(&format!("{stem}_post_{p}"), fields, None)),
                None => unreachable!("a named shape is an item"),
            },
            Some(Shape::Tuple(parts)) => {
                let fields: Fields = parts.iter().enumerate().map(|(k, s)| (k.to_string(), s.clone())).collect();
                body.push_str(&post(&format!("{stem}_post_{p}"), &fields, None));
            }
            Some(other) => body.push_str(&post(&format!("{stem}_post_{p}"), &[("value".into(), other.clone())], None)),
        }
    }
    (decls, body)
}

/// C: the type of a scalar of an effect.
fn c_scalar(rust: &str) -> String {
    match rust {
        "bool" => "bool".into(),
        "usize" => "std::size_t".into(),
        "isize" => "std::ptrdiff_t".into(),
        other => format!("std::{}int{}_t", if other.starts_with('i') { "" } else { "u" }, &other[1..]),
    }
}

/// C: the function each effect calls, which the host defines. A scalar passes by value and an array
/// as a pointer to its items; a scalar result is returned, and an array's or a tuple's parts are
/// written through pointers after the arguments. Any other value crosses in the wire form of a post:
/// an argument as a pointer to its bytes and their length, a result as bytes the host hands to
/// `put(slot, bytes, len)`, which copies them, before it returns.
pub fn effect_prototypes(program: &Program) -> String {
    use crate::parser::effects_abi::{abi, parts, words, Abi};
    let mut out = String::new();
    if program.effects.iter().any(|e| e.params.iter().any(|(_, t)| abi(t).is_none()) || e.ret.as_ref().is_some_and(|r| !words(r))) {
        out.push_str("#ifndef DANGER_PUT_DEFINED\n#define DANGER_PUT_DEFINED\n// Takes an effect's result in the wire form: the host calls it once, and it copies the bytes.\ntypedef void (*danger_put)(void *slot, const std::uint8_t *bytes, std::size_t len);\n#endif\n");
    }
    for e in &program.effects {
        let mut params = Vec::new();
        for (p, ty) in &e.params {
            match abi(ty) {
                Some(Abi::Scalar(t)) => params.push(format!("{} {p}", c_scalar(&t))),
                Some(Abi::Array(t, len)) => params.push(format!("const {} *{p} /* [{}] */", c_scalar(&t), render(&len))),
                None => params.push(format!("const std::uint8_t *{p} /* {} in the wire form */, std::size_t {p}_len", render(ty))),
            }
        }
        let mut ret = "void".to_string();
        if let Some(r) = &e.ret {
            if !words(r) {
                params.push(format!("danger_put put /* {} in the wire form */, void *slot", render(r)));
            } else {
                match abi(r) {
                    Some(Abi::Scalar(t)) => ret = c_scalar(&t),
                    _ => {
                        for (k, part) in parts(r).iter().enumerate() {
                            match abi(part) {
                                Some(Abi::Scalar(t)) => params.push(format!("{} *out{k}", c_scalar(&t))),
                                Some(Abi::Array(t, len)) => params.push(format!("{} *out{k} /* [{}] */", c_scalar(&t), render(&len))),
                                None => unreachable!("a result of words has a C form"),
                            }
                        }
                    }
                }
            }
        }
        writeln!(out, "// effect {} by {}.{}: the host defines it.\n{ret} {}({});", e.name, e.spec, e.action, e.name, if params.is_empty() { "void".to_string() } else { params.join(", ") }).unwrap();
    }
    out
}
