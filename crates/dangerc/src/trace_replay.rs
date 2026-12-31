//! `danger replay FILE.dg --trace TRACE.jsonl [--spec S]`: checks a trace that an adapter recorded
//! against the program's own functions and the actions of its spec, natively, and names the first
//! step where the two differ.
//!
//! An adapter outside Danger maps what the real system did to the model's words and writes one JSON
//! object per line:
//!
//! ```text
//! {"call": "ex_multi", "args": [[..], [..], 3], "result": [..]}       a function of the program
//! {"action": "answer", "args": [2], "before": {..}, "after": {..}}    an action of the spec
//! ```
//!
//! A `call` runs the function on the arguments and compares what it returns with `result`. An
//! `action` sets the spec variables `before` names (the others keep their values from the steps
//! before it, starting at the spec's initial state), checks that each argument is in the action's
//! domain and that its guard holds, runs it, and compares the variables `after` names. `result`,
//! `before` and `after` are optional, and an object compares only the fields it names. A panic of
//! the model (an `assert!`, an overflow) at a step is a divergence too.
//!
//! The program is compiled with `rustc` as `danger emit --functions` writes it, with each variant
//! false unless `--variant` names it. Values are JSON by type, the program's structs and enums
//! included (`program_types`); a function that takes `&mut`, `self` or a generic cannot be called from
//! a trace.

use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::ast::{Only, Program, Spec};
use crate::lexer::{render, Token};

/// The JSON reader and the comparison that the generated replayer runs.
const RUNTIME: &str = r##"
#[derive(Clone, Debug, PartialEq)]
pub enum Json { Null, Bool(bool), Num(String), Str(String), Arr(Vec<Json>), Obj(Vec<(String, Json)>) }

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self { Json::Obj(fields) => fields.iter().find(|(k, _)| k == key).map(|(_, v)| v), _ => None }
    }
    fn show(&self) -> String {
        match self {
            Json::Null => "null".into(),
            Json::Bool(b) => b.to_string(),
            Json::Num(n) => n.clone(),
            Json::Str(s) => format!("{s:?}"),
            Json::Arr(items) => format!("[{}]", items.iter().map(Json::show).collect::<Vec<_>>().join(", ")),
            Json::Obj(fields) => format!("{{{}}}", fields.iter().map(|(k, v)| format!("{k:?}: {}", v.show())).collect::<Vec<_>>().join(", ")),
        }
    }
    fn to_json(&self) -> String {
        match self {
            Json::Null => "null".into(),
            Json::Bool(b) => b.to_string(),
            Json::Num(n) => n.clone(),
            Json::Str(s) => json_str(s),
            Json::Arr(items) => format!("[{}]", items.iter().map(Json::to_json).collect::<Vec<_>>().join(", ")),
            Json::Obj(fields) => format!("{{{}}}", fields.iter().map(|(k, v)| format!("{}: {}", json_str(k), v.to_json())).collect::<Vec<_>>().join(", ")),
        }
    }
}

struct Reader<'a> { s: &'a [u8], at: usize }

impl Reader<'_> {
    fn hex4(&mut self) -> Result<u32, String> {
        let hex = std::str::from_utf8(self.s.get(self.at..self.at + 4).ok_or("a short \\u")?).map_err(|e| e.to_string())?;
        self.at += 4;
        u32::from_str_radix(hex, 16).map_err(|e| format!("\\u{hex}: {e}"))
    }
    fn ws(&mut self) { while self.at < self.s.len() && (self.s[self.at] as char).is_ascii_whitespace() { self.at += 1; } }
    fn value(&mut self) -> Result<Json, String> {
        self.ws();
        let c = *self.s.get(self.at).ok_or("the line ends inside a value")?;
        match c {
            b'{' => {
                self.at += 1;
                let mut fields = Vec::new();
                self.ws();
                if self.s.get(self.at) == Some(&b'}') { self.at += 1; return Ok(Json::Obj(fields)); }
                loop {
                    self.ws();
                    let Json::Str(k) = self.value()? else { return Err("an object's key is a string".into()) };
                    self.ws();
                    if self.s.get(self.at) != Some(&b':') { return Err(format!("`:` after the key {k:?}")); }
                    self.at += 1;
                    let v = self.value()?;
                    fields.push((k, v));
                    self.ws();
                    match self.s.get(self.at) {
                        Some(b',') => self.at += 1,
                        Some(b'}') => { self.at += 1; return Ok(Json::Obj(fields)); }
                        _ => return Err("`,` or `}` in an object".into()),
                    }
                }
            }
            b'[' => {
                self.at += 1;
                let mut items = Vec::new();
                self.ws();
                if self.s.get(self.at) == Some(&b']') { self.at += 1; return Ok(Json::Arr(items)); }
                loop {
                    items.push(self.value()?);
                    self.ws();
                    match self.s.get(self.at) {
                        Some(b',') => self.at += 1,
                        Some(b']') => { self.at += 1; return Ok(Json::Arr(items)); }
                        _ => return Err("`,` or `]` in an array".into()),
                    }
                }
            }
            b'"' => {
                self.at += 1;
                let mut out = String::new();
                loop {
                    let c = *self.s.get(self.at).ok_or("a string is not closed")?;
                    self.at += 1;
                    match c {
                        b'"' => return Ok(Json::Str(out)),
                        b'\\' => {
                            let e = *self.s.get(self.at).ok_or("a string is not closed")?;
                            self.at += 1;
                            out.push(match e {
                                b'n' => '\n', b't' => '\t', b'r' => '\r', b'b' => '\u{8}', b'f' => '\u{c}', b'"' => '"', b'\\' => '\\', b'/' => '/',
                                b'u' => {
                                    let unit = self.hex4()?;
                                    // A UTF-16 surrogate pair is one character, written as two escapes.
                                    if (0xD800..0xDC00).contains(&unit) && self.s.get(self.at..self.at + 2) == Some(&b"\\u"[..]) {
                                        self.at += 2;
                                        let low = self.hex4()?;
                                        if !(0xDC00..0xE000).contains(&low) { return Err(format!("\\u{unit:04x} is not followed by a low surrogate")); }
                                        char::from_u32(0x10000 + ((unit - 0xD800) << 10) + (low - 0xDC00)).ok_or("a bad surrogate pair")?
                                    } else {
                                        char::from_u32(unit).ok_or_else(|| format!("\\u{unit:04x} is a lone surrogate"))?
                                    }
                                }
                                other => return Err(format!("\\{} is no JSON escape", other as char)),
                            });
                        }
                        _ => {
                            let start = self.at - 1;
                            let mut end = self.at;
                            while end < self.s.len() && self.s[end] != b'"' && self.s[end] != b'\\' { end += 1; }
                            out.push_str(std::str::from_utf8(&self.s[start..end]).map_err(|e| e.to_string())?);
                            self.at = end;
                        }
                    }
                }
            }
            b't' if self.s[self.at..].starts_with(b"true") => { self.at += 4; Ok(Json::Bool(true)) }
            b'f' if self.s[self.at..].starts_with(b"false") => { self.at += 5; Ok(Json::Bool(false)) }
            b'n' if self.s[self.at..].starts_with(b"null") => { self.at += 4; Ok(Json::Null) }
            b'-' | b'0'..=b'9' => {
                let start = self.at;
                self.at += 1;
                while self.at < self.s.len() && matches!(self.s[self.at], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-') { self.at += 1; }
                Ok(Json::Num(String::from_utf8_lossy(&self.s[start..self.at]).into_owned()))
            }
            other => Err(format!("unexpected `{}`", other as char)),
        }
    }
}

pub fn parse(line: &str) -> Result<Json, String> {
    let mut r = Reader { s: line.as_bytes(), at: 0 };
    let v = r.value()?;
    r.ws();
    if r.at != r.s.len() { return Err("text after the value".into()); }
    Ok(v)
}

pub trait J: Sized {
    fn from_j(j: &Json) -> Result<Self, String>;
    fn to_j(&self) -> Json;
}

macro_rules! ints { ($($t:ty),*) => { $(impl J for $t {
    fn from_j(j: &Json) -> Result<Self, String> {
        match j {
            Json::Num(n) => n.parse::<$t>().map_err(|_| format!("{n} is no {}", stringify!($t))),
            Json::Str(s) if s.starts_with("0x") => <$t>::from_str_radix(&s[2..], 16).map_err(|_| format!("{s} is no {}", stringify!($t))),
            other => Err(format!("{} is no {}", other.show(), stringify!($t))),
        }
    }
    fn to_j(&self) -> Json { Json::Num(self.to_string()) }
})* } }
ints!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize);

impl J for bool {
    fn from_j(j: &Json) -> Result<Self, String> { match j { Json::Bool(b) => Ok(*b), other => Err(format!("{} is no bool", other.show())) } }
    fn to_j(&self) -> Json { Json::Bool(*self) }
}
impl<T: J> J for Vec<T> {
    fn from_j(j: &Json) -> Result<Self, String> {
        match j { Json::Arr(items) => items.iter().enumerate().map(|(k, v)| T::from_j(v).map_err(|e| format!("[{k}]: {e}"))).collect(), other => Err(format!("{} is no array", other.show())) }
    }
    fn to_j(&self) -> Json { Json::Arr(self.iter().map(J::to_j).collect()) }
}
impl<T: J + Ord> J for std::collections::BTreeSet<T> {
    fn from_j(j: &Json) -> Result<Self, String> { Vec::<T>::from_j(j).map(|v| v.into_iter().collect()) }
    fn to_j(&self) -> Json { Json::Arr(self.iter().map(J::to_j).collect()) }
}
// A map is an array of its `[key, value]` pairs, in the order of its keys.
impl<K: J + Ord, V: J> J for std::collections::BTreeMap<K, V> {
    fn from_j(j: &Json) -> Result<Self, String> { Vec::<(K, V)>::from_j(j).map(|v| v.into_iter().collect()) }
    fn to_j(&self) -> Json { Json::Arr(self.iter().map(|(k, v)| Json::Arr(vec![k.to_j(), v.to_j()])).collect()) }
}
impl<T: J, const N: usize> J for [T; N] {
    fn from_j(j: &Json) -> Result<Self, String> {
        let items: Vec<T> = Vec::from_j(j)?;
        let len = items.len();
        items.try_into().map_err(|_| format!("an array of {len}, where the model's has {N}"))
    }
    fn to_j(&self) -> Json { Json::Arr(self.iter().map(J::to_j).collect()) }
}
impl<T: J> J for Option<T> {
    fn from_j(j: &Json) -> Result<Self, String> { match j { Json::Null => Ok(None), other => T::from_j(other).map(Some) } }
    fn to_j(&self) -> Json { self.as_ref().map_or(Json::Null, J::to_j) }
}
impl J for String {
    fn from_j(j: &Json) -> Result<Self, String> { match j { Json::Str(s) => Ok(s.clone()), other => Err(format!("{} is no string", other.show())) } }
    fn to_j(&self) -> Json { Json::Str(self.clone()) }
}
impl J for char {
    fn from_j(j: &Json) -> Result<Self, String> {
        match j { Json::Str(s) if s.chars().count() == 1 => Ok(s.chars().next().unwrap()), other => Err(format!("{} is no char", other.show())) }
    }
    fn to_j(&self) -> Json { Json::Str(self.to_string()) }
}
impl<T: J> J for Box<T> {
    fn from_j(j: &Json) -> Result<Self, String> { T::from_j(j).map(Box::new) }
    fn to_j(&self) -> Json { (**self).to_j() }
}
impl<T: J, E: J> J for Result<T, E> {
    fn from_j(j: &Json) -> Result<Self, String> {
        match j {
            Json::Obj(fs) if fs.len() == 1 && fs[0].0 == "Ok" => T::from_j(&fs[0].1).map(Ok).map_err(|e| format!("Ok: {e}")),
            Json::Obj(fs) if fs.len() == 1 && fs[0].0 == "Err" => E::from_j(&fs[0].1).map(Err).map_err(|e| format!("Err: {e}")),
            other => Err(format!("{} is no Result: {{\"Ok\": ..}} or {{\"Err\": ..}}", other.show())),
        }
    }
    fn to_j(&self) -> Json {
        match self { Ok(v) => Json::Obj(vec![("Ok".into(), v.to_j())]), Err(e) => Json::Obj(vec![("Err".into(), e.to_j())]) }
    }
}
impl J for () {
    fn from_j(_: &Json) -> Result<Self, String> { Ok(()) }
    fn to_j(&self) -> Json { Json::Null }
}
macro_rules! tuples { ($(($($n:tt $t:ident),*)),*) => { $(impl<$($t: J),*> J for ($($t,)*) {
    fn from_j(j: &Json) -> Result<Self, String> {
        match j { Json::Arr(items) if items.len() == [$($n),*].len() => Ok(($($t::from_j(&items[$n])?,)*)), other => Err(format!("{} is no tuple", other.show())) }
    }
    fn to_j(&self) -> Json { Json::Arr(vec![$(self.$n.to_j()),*]) }
})* } }
tuples!((0 T0, 1 T1), (0 T0, 1 T1, 2 T2), (0 T0, 1 T1, 2 T2, 3 T3), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9, 10 T10), (0 T0, 1 T1, 2 T2, 3 T3, 4 T4, 5 T5, 6 T6, 7 T7, 8 T8, 9 T9, 10 T10, 11 T11));

/// The first place where `model` is not what the trace says, as `PATH: trace X, model Y`.
fn differ(path: &str, trace: &Json, model: &Json) -> Option<String> {
    let same_num = |a: &str, b: &str| {
        a.parse::<i128>().ok().zip(b.parse::<i128>().ok()).is_some_and(|(x, y)| x == y)
            || a.parse::<u128>().ok().zip(b.parse::<u128>().ok()).is_some_and(|(x, y)| x == y)
    };
    let same_hex = |hex: &str, dec: &str| {
        let h = &hex[2..];
        i128::from_str_radix(h, 16).ok().zip(dec.parse::<i128>().ok()).is_some_and(|(x, y)| x == y)
            || u128::from_str_radix(h, 16).ok().zip(dec.parse::<u128>().ok()).is_some_and(|(x, y)| x == y)
    };
    match (trace, model) {
        (Json::Num(a), Json::Num(b)) if same_num(a, b) => None,
        (Json::Str(s), Json::Num(b)) if s.starts_with("0x") && same_hex(s, b) => None,
        (Json::Arr(a), Json::Arr(b)) => {
            if a.len() != b.len() { return Some(format!("{path}: the trace has {} items, the model {}", a.len(), b.len())); }
            a.iter().zip(b).enumerate().find_map(|(k, (x, y))| differ(&format!("{path}[{k}]"), x, y))
        }
        (Json::Obj(fields), Json::Obj(_)) => fields.iter().find_map(|(k, v)| match model.get(k) {
            Some(m) => differ(&format!("{path}.{k}"), v, m),
            None => Some(format!("{path}.{k}: the model has no such field")),
        }),
        (a, b) if a == b => None,
        (a, b) => Some(format!("{path}: trace {}, model {}", a.show(), b.show())),
    }
}

fn arg<T: J>(args: &[Json], k: usize, what: &str) -> Result<T, String> {
    T::from_j(args.get(k).ok_or_else(|| format!("{what} takes more arguments than the trace gives"))?).map_err(|e| format!("argument {k} of {what}: {e}"))
}

/// What a step did: its new value, as JSON, or that the model would not take it.
enum Done { Value(Json), Refused(String) }

fn caught<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|p| {
        p.downcast_ref::<String>().cloned().or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_else(|| "a panic".into())
    })
}

fn invalid(n: usize, why: String) -> ! { println!("INVALID: line {n}: {why}"); std::process::exit(4) }

/// `trace.S.P.jsonl`: the start and the part of a file that a writer rotates, to put files in order.
fn rotated(path: &str) -> Option<(u64, u64)> {
    let name = path.rsplit('/').next()?;
    let mut parts = name.strip_prefix("trace.")?.strip_suffix(".jsonl")?.split('.');
    let start = parts.next()?.parse().ok()?;
    let part = parts.next()?.parse().ok()?;
    parts.next().is_none().then_some((start, part))
}

fn number(j: &Json) -> Option<i128> {
    match j {
        Json::Num(n) => n.parse().ok(),
        Json::Str(s) if s.starts_with("0x") => i128::from_str_radix(&s[2..], 16).ok(),
        _ => None,
    }
}

/// The verdict names the file and line always, `FILE:N`, where the other messages of one file say `line N`.
fn verdict_fail(place: &str, step: usize) -> ! { println!("VERDICT FAIL first={place} step={step}"); std::process::exit(1) }

pub fn main() {
    // A spec's state may be large: replay on a stack of its own that has room for it.
    let ran = std::thread::Builder::new().stack_size(1 << 30).spawn(replay).unwrap().join();
    if ran.is_err() { println!("INVALID: the replayer failed"); std::process::exit(4) }
}

fn replay() {
    std::panic::set_hook(Box::new(|_| {}));
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut files: Vec<String> = Vec::new();
    let mut order: Vec<String> = Vec::new();
    let mut it = args.iter();
    let (mut history, mut spec, mut by, mut budget, mut tries, mut unbounded, mut write_to) = (None, String::new(), None, 2_000_000usize, 200usize, Vec::<String>::new(), None::<String>);
    while let Some(a) = it.next() {
        match a.as_str() {
            "--order" => order = it.next().map(|o| o.split(',').map(str::to_string).collect()).unwrap_or_default(),
            "--history" => history = it.next().cloned(),
            "--write" => write_to = it.next().cloned(),
            "--spec-name" => spec = it.next().cloned().unwrap_or_default(),
            "--by" => by = it.next().cloned(),
            "--budget" => budget = it.next().and_then(|n| n.parse().ok()).unwrap_or(budget),
            "--core-tries" => tries = it.next().and_then(|n| n.parse().ok()).unwrap_or(tries),
            "--unbounded" => unbounded = it.next().map(|o| o.split(',').map(str::to_string).collect()).unwrap_or_default(),
            _ => files.push(a.clone()),
        }
    }
    if let Some(file) = history {
        history_main(&file, &spec, by.as_deref(), &unbounded, budget, tries);
        return;
    }
    if files.iter().all(|f| rotated(f).is_some()) { files.sort_by_key(|f| rotated(f).unwrap()); }
    let several = files.len() > 1;
    // Each record with where it is, and the keys it is ordered by: a line without a key keeps the key
    // of the line before it in its file, so that a file's own order stands.
    let mut headers: Vec<String> = Vec::new();
    let mut records: Vec<(String, String, Json, Vec<i128>)> = Vec::new();
    let mut dropped = false;
    for file in &files {
        let text = std::fs::read_to_string(file).unwrap_or_else(|e| { println!("INVALID: cannot read {file}: {e}"); std::process::exit(4) });
        let lines: Vec<&str> = text.lines().collect();
        let torn_end = !text.is_empty() && !text.ends_with('\n');
        let mut keys = vec![0i128; order.len()];
        for (k, line) in lines.iter().enumerate() {
            let n = k + 1;
            let at = if several { format!("{file}:{n}") } else { format!("line {n}") };
            if line.trim().is_empty() { continue; }
            let j = match parse(line) {
                Ok(j) => j,
                Err(_) if torn_end && k + 1 == lines.len() => continue,
                Err(e) => { println!("INVALID: {at}: {e}"); std::process::exit(4) }
            };
            if j.get("trace").is_some() {
                if j.get("dropped") == Some(&Json::Bool(true)) { dropped = true; }
                headers.push(line.to_string());
                continue;
            }
            for (key, value) in order.iter().zip(keys.iter_mut()) {
                match j.get(key) {
                    Some(v) => *value = number(v).unwrap_or_else(|| { println!("INVALID: {at}: `{key}` is no number"); std::process::exit(4) }),
                    None => {}
                }
            }
            records.push((at, format!("{file}:{n}"), j, keys.clone()));
        }
    }
    if !order.is_empty() { records.sort_by(|a, b| a.3.cmp(&b.3)); }
    let mut state = initial();
    let mut effects = Effects::new(dropped);
    let mut steps = 0usize;
    let mut out_lines: Vec<String> = Vec::new();
    for (at, place, j, _) in &records {
        let invalid = |why: String| -> ! { println!("INVALID: {at}: {why}"); std::process::exit(4) };
        let args = match j.get("args") { Some(Json::Arr(a)) => a.clone(), None => Vec::new(), Some(_) => invalid("`args` is an array".into()) };
        let (kind, what, done, expected) = if let Some(Json::Str(name)) = j.get("call") {
            ("call", format!("call {name}"), call(name, &args), j.get("result").cloned())
        } else if let Some(Json::Str(name)) = j.get("action") {
            let (before_j, before_strict) = match j.get("concrete_before") { Some(v) => (Some(v), true), None => (j.get("before"), false) };
            if let Some(before) = before_j {
                let before = abstract_json(before, before_strict).unwrap_or_else(|e| invalid(format!("before: {e}")));
                set(&mut state, &before).unwrap_or_else(|e| invalid(format!("before: {e}")));
            }
            let done = step(&mut state, name, &args).map(|d| match d { Done::Value(_) => Done::Value(view(&state)), refused => refused });
            let (after_j, after_strict) = match j.get("concrete_after") { Some(v) => (Some(v), true), None => (j.get("after"), false) };
            let expected = after_j.map(|a| abstract_json(a, after_strict).unwrap_or_else(|e| invalid(format!("after: {e}"))));
            ("action", format!("action {name}"), done, expected)
        } else if let Some(Json::Str(name)) = j.get("effect") {
            let (before_j, before_strict) = match j.get("concrete_before") { Some(v) => (Some(v), true), None => (j.get("before"), false) };
            let before_v = before_j.map(|b| abstract_json(b, before_strict).unwrap_or_else(|e| invalid(format!("before: {e}"))));
            let (after_j, after_strict) = match j.get("concrete_after") { Some(v) => (Some(v), true), None => (j.get("after"), false) };
            let after_v = after_j.map(|a| abstract_json(a, after_strict).unwrap_or_else(|e| invalid(format!("after: {e}"))));
            ("effect", format!("effect {name}"), effects.step(name, &args, j.get("result"), before_v.as_ref(), after_v.as_ref()), None)
        } else {
            invalid("each line has a string `call`, `action` or `effect`".into())
        };
        steps += 1;
        match done {
            Err(why) if why.starts_with("PANIC ") => { println!("DIVERGED: {at}: {what}: the model panics: {}", &why[6..]); verdict_fail(place, steps) }
            Err(why) => invalid(why),
            Ok(Done::Refused(why)) => { println!("DIVERGED: {at}: {what}: {why}"); verdict_fail(place, steps) }
            Ok(Done::Value(got)) => {
                if let Some(d) = expected.as_ref().and_then(|e| differ(if kind == "call" { "result" } else { "after" }, e, &got)) {
                    println!("DIVERGED: {at}: {what}: {d}");
                    verdict_fail(place, steps)
                }
                if kind == "action" {
                    if let Some(sched) = j.get("schedule") {
                        let mut apply_and_check = |var: &str, val: u64| {
                            let mut obs = state.clone();
                            set(&mut obs, &Json::Obj(vec![(var.to_string(), Json::Num(val.to_string()))]))?;
                            Ok(check_invariants(&obs))
                        };
                        match check_schedule(sched, &got, &mut apply_and_check) {
                            Err(why) => invalid(format!("schedule: {why}")),
                            Ok(Some(why)) => {
                                println!("DIVERGED: {at}: {what}: {why}");
                                verdict_fail(place, steps)
                            }
                            Ok(None) => {}
                        }
                    }
                }
                if write_to.is_some() {
                    let Json::Obj(mut fields) = j.clone() else { invalid("each line is a JSON object".into()) };
                    match kind {
                        "call" => if j.get("result").is_none() { fields.push(("result".into(), got)); },
                        "action" => if j.get("after").is_none() && j.get("concrete_after").is_none() { fields.push(("after".into(), got)); },
                        _ => if let Json::Obj(extra) = got {
                            for (k, v) in extra {
                                if j.get(&k).is_none() { fields.push((k, v)); }
                            }
                        },
                    }
                    out_lines.push(Json::Obj(fields).to_json());
                }
            }
        }
    }
    if let Some(dest) = write_to {
        let mut all = headers;
        all.extend(out_lines);
        let body = if all.is_empty() { String::new() } else { format!("{}\n", all.join("\n")) };
        let dest_path = std::path::Path::new(&dest);
        let parent = dest_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| std::path::Path::new("."));
        let tmp = parent.join(format!(".danger-replay-{}.tmp", std::process::id()));
        if let Err(e) = std::fs::write(&tmp, body.as_bytes()).and_then(|()| std::fs::rename(&tmp, dest_path)) {
            let _ = std::fs::remove_file(&tmp);
            println!("INVALID: cannot write {dest}: {e}");
            std::process::exit(4);
        }
    }
    println!("REPLAYED: {steps} steps, no divergence");
    println!("VERDICT PASS checked={} unchecked={}", steps - effects.unchecked, effects.unchecked);
}

fn parse_u64_json(j: &Json) -> Option<u64> {
    match j {
        Json::Num(s) => s.parse::<u64>().ok(),
        Json::Str(s) => s.strip_prefix("0x").and_then(|h| u64::from_str_radix(h, 16).ok()),
        _ => None,
    }
}

fn check_schedule(
    sched: &Json,
    state_after: &Json,
    apply_and_check: &mut dyn FnMut(&str, u64) -> Result<Option<&'static str>, String>,
) -> Result<Option<String>, String> {
    let Json::Obj(_) = sched else {
        return Err("expected an object with `ops` and `depth` or `work`".into());
    };
    let Some(Json::Arr(ops)) = sched.get("ops") else {
        return Err("schedule requires an `ops` array".into());
    };
    let depth_spec = sched.get("depth");
    let work_spec = sched.get("work");
    if depth_spec.is_none() && work_spec.is_none() {
        return Err("schedule needs `depth` or `work`".into());
    }
    let mut ids = Vec::with_capacity(ops.len());
    let mut costs = Vec::with_capacity(ops.len());
    let mut after_raw = Vec::with_capacity(ops.len());
    let mut id_to_idx = std::collections::BTreeMap::new();
    for (k, op) in ops.iter().enumerate() {
        let Json::Obj(_) = op else {
            return Err(format!("ops[{k}] must be an object"));
        };
        let Some(Json::Str(id)) = op.get("id") else {
            return Err(format!("ops[{k}] requires a string `id`"));
        };
        if id.is_empty() {
            return Err(format!("ops[{k}] has an empty `id`"));
        }
        if id_to_idx.insert(id.clone(), k).is_some() {
            return Err(format!("duplicate op id `{id}`"));
        }
        let cost = match op.get("cost") {
            None => 1u64,
            Some(c) => parse_u64_json(c).ok_or_else(|| format!("ops[{k}] (`{id}`): `cost` must be a non-negative u64"))?,
        };
        let deps = match op.get("after") {
            None => Vec::new(),
            Some(Json::Arr(items)) => items
                .iter()
                .map(|d| match d {
                    Json::Str(s) => Ok(s.clone()),
                    _ => Err(format!("ops[{k}] (`{id}`): `after` entries must be strings")),
                })
                .collect::<Result<Vec<_>, String>>()?,
            Some(_) => return Err(format!("ops[{k}] (`{id}`): `after` must be an array of strings")),
        };
        ids.push(id.clone());
        costs.push(cost);
        after_raw.push(deps);
    }
    let n = ops.len();
    let mut deps_idx = vec![Vec::new(); n];
    let mut adj = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    for u in 0..n {
        for dep in &after_raw[u] {
            let &v = id_to_idx.get(dep).ok_or_else(|| format!("op `{}` depends on unknown id `{dep}`", ids[u]))?;
            deps_idx[u].push(v);
            adj[v].push(u);
            indeg[u] += 1;
        }
    }
    let mut queue = std::collections::VecDeque::new();
    for (u, &deg) in indeg.iter().enumerate() {
        if deg == 0 {
            queue.push_back(u);
        }
    }
    let mut order = Vec::with_capacity(n);
    while let Some(u) = queue.pop_front() {
        order.push(u);
        for &w in &adj[u] {
            indeg[w] -= 1;
            if indeg[w] == 0 {
                queue.push_back(w);
            }
        }
    }
    if order.len() != n {
        return Err("schedule has a dependency cycle".into());
    }
    let mut dp = vec![0u64; n];
    let mut pred: Vec<Option<usize>> = vec![None; n];
    let mut observed_depth = 0u64;
    let mut end_node: Option<usize> = None;
    let mut observed_work = 0u64;
    for u in order {
        let mut best_prev = 0u64;
        let mut best_idx = None;
        for &v in &deps_idx[u] {
            if dp[v] > best_prev || (best_idx.is_none() && dp[v] == 0) {
                best_prev = dp[v];
                best_idx = Some(v);
            }
        }
        dp[u] = costs[u].checked_add(best_prev).ok_or_else(|| "schedule depth overflows u64".to_string())?;
        pred[u] = best_idx;
        if dp[u] > observed_depth || (end_node.is_none() && dp[u] == 0) {
            observed_depth = dp[u];
            end_node = Some(u);
        }
        observed_work = observed_work.checked_add(costs[u]).ok_or_else(|| "schedule work overflows u64".to_string())?;
    }
    let mut chain = Vec::new();
    let mut cur = end_node;
    while let Some(u) = cur {
        chain.push(ids[u].as_str());
        cur = pred[u];
    }
    chain.reverse();
    let path_str = chain.join(" -> ");
    for (label, observed, spec_val) in [("depth", observed_depth, depth_spec), ("work", observed_work, work_spec)] {
        let Some(spec_val) = spec_val else { continue };
        let path_note = if label == "depth" && !path_str.is_empty() {
            format!(" (critical path: {path_str})")
        } else {
            String::new()
        };
        if let Some(budget) = parse_u64_json(spec_val) {
            if observed > budget {
                return Ok(Some(format!("observed schedule {label} {observed} exceeds budget ({budget}){path_note}")));
            }
        } else if let Json::Str(var) = spec_val {
            let model_budget = state_after
                .get(var)
                .and_then(parse_u64_json)
                .ok_or_else(|| format!("spec variable `{var}` is not a u64 in state after action"))?;
            let broken = apply_and_check(var, observed)?;
            if observed > model_budget || broken.is_some() {
                let inv_note = match broken {
                    Some(inv) => format!(", violates `{inv}`"),
                    None => String::new(),
                };
                return Ok(Some(format!(
                    "observed schedule {label} {observed} exceeds {var} ({model_budget}){inv_note}{path_note}"
                )));
            }
        } else {
            return Err(format!("`{label}` must be a u64 or spec variable name"));
        }
    }
    Ok(None)
}
"##;

/// `>>` as two `>`, so that a type's angle brackets can be counted.
fn angles(tokens: &[Token]) -> Vec<Token> {
    let mut out = Vec::new();
    for t in tokens {
        if t.is(">>") {
            let mut one = t.clone();
            one.text = ">".into();
            out.push(one.clone());
            out.push(one);
        } else {
            out.push(t.clone());
        }
    }
    out
}

/// The parts of `tokens` between the `sep`s outside any bracket, without empty ones.
fn parts<'a>(tokens: &'a [Token], sep: &str) -> Vec<&'a [Token]> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for k in 0..=tokens.len() {
        let end = k == tokens.len();
        if !end {
            match tokens[k].text.as_str() {
                "(" | "[" | "<" | "{" => depth += 1,
                ")" | "]" | ">" | "}" => depth -= 1,
                _ => {}
            }
        }
        if end || (depth == 0 && tokens[k].is(sep)) {
            if k > start {
                out.push(&tokens[start..k]);
            }
            start = k + 1;
        }
    }
    out
}

/// Whether `tokens` is a type that the replayer's `J` trait implements: the plain values, `String`,
/// `Vec`, arrays, `Option`, `Result`, `Box`, tuples, and the program's own structs and enums that
/// `known` names.
fn j_type(tokens: &[Token], known: &BTreeSet<String>) -> bool {
    let tokens = angles(tokens);
    let generic = |name: &str, arity: usize| -> Option<Vec<Vec<Token>>> {
        match tokens.as_slice() {
            [n, lt, inner @ .., gt] if n.is(name) && lt.is("<") && gt.is(">") => {
                let args: Vec<Vec<Token>> = parts(inner, ",").into_iter().map(<[Token]>::to_vec).collect();
                (args.len() == arity).then_some(args)
            }
            _ => None,
        }
    };
    for (name, arity) in [("Vec", 1), ("Option", 1), ("Box", 1), ("Result", 2), ("BTreeSet", 1), ("BTreeMap", 2)] {
        if let Some(args) = generic(name, arity) {
            return args.iter().all(|a| j_type(a, known));
        }
    }
    match tokens.as_slice() {
        [] => false,
        [t] => {
            matches!(
                t.text.as_str(),
                "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize" | "bool" | "char" | "String"
            ) || known.contains(&t.text)
        }
        [a, b] if a.is("(") && b.is(")") => true,
        [open, inner @ .., close] if open.is("[") && close.is("]") => {
            let halves = parts(inner, ";");
            matches!(halves.as_slice(), [ty, _] if j_type(ty, known))
        }
        [open, inner @ .., close] if open.is("(") && close.is(")") => {
            let items = parts(inner, ",");
            (2..=12).contains(&items.len()) && items.into_iter().all(|p| j_type(p, known))
        }
        _ => false,
    }
}

/// A parameter's type as the replayer reads it from a trace, and whether the function borrows it:
/// `&str` is read as a `String`, `&[T]` as a `Vec<T>` and `&T` as a `T`, and each is passed as `&`.
fn param_type(ty: &[Token], known: &BTreeSet<String>) -> Option<(String, bool)> {
    match ty {
        [amp, rest @ ..] if amp.is("&") => {
            if rest.first().is_some_and(|t| t.is("mut") || t.text.starts_with('\'')) {
                return None;
            }
            match rest {
                [t] if t.is("str") => Some(("String".into(), true)),
                [open, inner @ .., close] if open.is("[") && close.is("]") && !inner.iter().any(|t| t.is(";")) => {
                    j_type(inner, known).then(|| (format!("Vec<{}>", render(inner)), true))
                }
                _ => j_type(rest, known).then(|| (render(rest), true)),
            }
        }
        _ => j_type(ty, known).then(|| (render(ty), false)),
    }
}

/// `fn NAME(a: T, ..) -> R`: the types of a function's parameters, whether each is borrowed, and
/// what it returns, when a trace can give each of them.
#[allow(clippy::type_complexity)]
fn signature(body: &[Token], known: &BTreeSet<String>) -> Option<(String, Vec<(String, bool)>, String)> {
    let at = body.iter().position(|t| t.is("fn"))?;
    let name = body.get(at + 1)?.text.clone();
    if !body.get(at + 2)?.is("(") {
        return None;
    }
    let mut depth = 0i32;
    let mut close = None;
    for (k, t) in body.iter().enumerate().skip(at + 2) {
        match t.text.as_str() {
            "(" | "[" => depth += 1,
            ")" | "]" => {
                depth -= 1;
                if depth == 0 {
                    close = Some(k);
                    break;
                }
            }
            _ => {}
        }
    }
    let close = close?;
    let inside = &body[at + 3..close];
    if inside.iter().any(|t| t.is("&&") || t.is("impl") || t.is("self")) {
        return None;
    }
    let mut params = Vec::new();
    for part in parts(inside, ",") {
        let colon = part.iter().position(|t| t.is(":"))?;
        params.push(param_type(&part[colon + 1..], known)?);
    }
    let open = (close..body.len()).find(|&k| body[k].is("{") || body[k].is("where"))?;
    let ret_tokens = if body.get(close + 1).is_some_and(|t| t.is("->")) { Some(&body[close + 2..open]) } else { None };
    if let Some(rt) = ret_tokens {
        if !j_type(rt, known) {
            return None;
        }
    }
    let ret = ret_tokens.map_or_else(|| "()".to_string(), render);
    Some((name, params, ret))
}

/// A struct's or a variant's fields: by name, by position, or none.
#[derive(Debug)]
pub(crate) enum Fields {
    Named(Vec<(String, Vec<Token>)>),
    Tuple(Vec<Vec<Token>>),
    Unit,
}

impl Fields {
    pub(crate) fn types(&self) -> Vec<&[Token]> {
        match self {
            Fields::Named(f) => f.iter().map(|(_, t)| t.as_slice()).collect(),
            Fields::Tuple(f) => f.iter().map(Vec::as_slice).collect(),
            Fields::Unit => Vec::new(),
        }
    }
}

/// A struct or an enum of the program, without generics.
#[derive(Debug)]
pub(crate) enum TypeDef {
    Struct(String, Fields),
    Enum(String, Vec<(String, Fields)>),
}

/// Without attributes (`#[..]`) and visibility (`pub`, `pub(crate)`).
fn bare(tokens: &[Token]) -> &[Token] {
    let mut at = 0;
    loop {
        if tokens.get(at).is_some_and(|t| t.is("#")) && tokens.get(at + 1).is_some_and(|t| t.is("[")) {
            let mut depth = 0;
            let mut k = at + 1;
            while k < tokens.len() {
                if tokens[k].is("[") { depth += 1 }
                if tokens[k].is("]") { depth -= 1; if depth == 0 { break } }
                k += 1;
            }
            at = k + 1;
        } else if tokens.get(at).is_some_and(|t| t.is("pub")) {
            at += 1;
            if tokens.get(at).is_some_and(|t| t.is("(")) {
                while at < tokens.len() && !tokens[at].is(")") { at += 1 }
                at += 1;
            }
        } else {
            return &tokens[at.min(tokens.len())..];
        }
    }
}

fn fields(tokens: &[Token]) -> Option<Fields> {
    match tokens {
        [] => Some(Fields::Unit),
        [open, inner @ .., close] if open.is("{") && close.is("}") => {
            let mut out = Vec::new();
            for part in parts(inner, ",") {
                let part = bare(part);
                let [name, colon, ty @ ..] = part else { return None };
                if !colon.is(":") || ty.is_empty() {
                    return None;
                }
                out.push((name.text.clone(), ty.to_vec()));
            }
            Some(Fields::Named(out))
        }
        [open, inner @ .., close] if open.is("(") && close.is(")") => Some(Fields::Tuple(parts(inner, ",").into_iter().map(|p| bare(p).to_vec()).collect())),
        _ => None,
    }
}

pub(crate) fn type_def(body: &[Token]) -> Option<TypeDef> {
    let body = bare(body);
    let [keyword, name, rest @ ..] = body else { return None };
    if rest.first().is_some_and(|t| t.is("<")) {
        return None;
    }
    let rest = match rest.last() {
        Some(t) if t.is(";") => &rest[..rest.len() - 1],
        _ => rest,
    };
    match keyword.text.as_str() {
        "struct" => Some(TypeDef::Struct(name.text.clone(), fields(rest)?)),
        "enum" => {
            let [open, inner @ .., close] = rest else { return None };
            if !open.is("{") || !close.is("}") {
                return None;
            }
            let mut variants = Vec::new();
            for part in parts(inner, ",") {
                let part = bare(part);
                let [v, tail @ ..] = part else { return None };
                // `A = 3`: a discriminant, which a trace does not name.
                let tail = match tail.iter().position(|t| t.is("=")) { Some(eq) => &tail[..eq], None => tail };
                variants.push((v.text.clone(), fields(tail)?));
            }
            Some(TypeDef::Enum(name.text.clone(), variants))
        }
        _ => None,
    }
}

/// The program's structs and enums whose fields a trace can give, each time over those found, and
/// `impl J` for each: a struct with named fields is an object by field, one with positions an array;
/// an enum's variant is its name, or an object of its name with what it holds.
fn program_types(program: &Program) -> (BTreeSet<String>, String) {
    let defs: Vec<TypeDef> = program.rust_items.iter().filter(|i| i.keyword == "struct" || i.keyword == "enum").filter_map(|i| type_def(&i.body)).collect();
    let mut known = BTreeSet::new();
    loop {
        let before = known.len();
        for d in &defs {
            let (name, all): (&String, Vec<&[Token]>) = match d {
                TypeDef::Struct(n, f) => (n, f.types()),
                TypeDef::Enum(n, vs) => (n, vs.iter().flat_map(|(_, f)| f.types()).collect()),
            };
            if !known.contains(name) {
                let mut with = known.clone();
                with.insert(name.clone());
                if all.iter().all(|t| j_type(t, &with)) {
                    known.insert(name.clone());
                }
            }
        }
        if known.len() == before {
            break;
        }
    }
    let mut out = String::new();
    // Building a value: each field read from JSON, by name or position.
    let build = |path: &str, f: &Fields, from: &str| -> String {
        match f {
            Fields::Unit => path.to_string(),
            Fields::Named(fs) => {
                let each: Vec<String> = fs.iter().map(|(n, t)| format!("{n}: <{}>::from_j({from}.get(\"{n}\").unwrap_or(&Json::Null)).map_err(|e| format!(\"{n}: {{e}}\"))?", render(t))).collect();
                format!("{path} {{ {} }}", each.join(", "))
            }
            Fields::Tuple(ts) if ts.len() == 1 => format!("{path}(<{}>::from_j({from}).map_err(|e| format!(\"0: {{e}}\"))?)", render(&ts[0])),
            Fields::Tuple(ts) => {
                let each: Vec<String> = ts.iter().enumerate().map(|(k, t)| format!("<{}>::from_j(danger_items.get({k}).unwrap_or(&Json::Null)).map_err(|e| format!(\"{k}: {{e}}\"))?", render(t))).collect();
                format!("{{ let Json::Arr(danger_items) = {from} else {{ return Err(format!(\"{{}} is no array\", {from}.show())) }}; {path}({}) }}", each.join(", "))
            }
        }
    };
    // Writing one: the fields bound by the pattern, as JSON.
    let pattern = |path: &str, f: &Fields| -> (String, String) {
        match f {
            Fields::Unit => (path.to_string(), "Json::Null".into()),
            Fields::Named(fs) => {
                let names: Vec<&str> = fs.iter().map(|(n, _)| n.as_str()).collect();
                let obj: Vec<String> = names.iter().map(|n| format!("(\"{n}\".to_string(), {n}.to_j())")).collect();
                (format!("{path} {{ {} }}", names.join(", ")), format!("Json::Obj(vec![{}])", obj.join(", ")))
            }
            Fields::Tuple(ts) if ts.len() == 1 => (format!("{path}(danger_0)"), "danger_0.to_j()".into()),
            Fields::Tuple(ts) => {
                let names: Vec<String> = (0..ts.len()).map(|k| format!("danger_{k}")).collect();
                (format!("{path}({})", names.join(", ")), format!("Json::Arr(vec![{}])", names.iter().map(|n| format!("{n}.to_j()")).collect::<Vec<_>>().join(", ")))
            }
        }
    };
    for d in &defs {
        match d {
            TypeDef::Struct(n, f) if known.contains(n) => {
                let built = build(&format!("super::{n}"), f, "j");
                let (pat, json) = pattern(&format!("super::{n}"), f);
                let check = if matches!(f, Fields::Named(_)) { format!("if !matches!(j, Json::Obj(_)) {{ return Err(format!(\"{{}} is no `{n}`, an object of its fields\", j.show())); }} ") } else { String::new() };
                writeln!(out, "impl J for super::{n} {{\n    fn from_j(j: &Json) -> Result<Self, String> {{ {check}Ok({built}) }}\n    #[allow(unused_variables)]\n    fn to_j(&self) -> Json {{ let {pat} = self; {json} }}\n}}").unwrap();
            }
            TypeDef::Enum(n, vs) if known.contains(n) => {
                let mut from = String::new();
                let mut to = String::new();
                for (v, f) in vs {
                    let path = format!("super::{n}::{v}");
                    if matches!(f, Fields::Unit) {
                        write!(from, "Json::Str(s) if s == \"{v}\" => Ok({path}), ").unwrap();
                        write!(to, "{path} => Json::Str(\"{v}\".into()), ").unwrap();
                    } else {
                        write!(from, "Json::Obj(fs) if fs.len() == 1 && fs[0].0 == \"{v}\" => {{ let danger_v = &fs[0].1; Ok({}) }} ", build(&path, f, "danger_v")).unwrap();
                        let (pat, json) = pattern(&path, f);
                        write!(to, "{pat} => Json::Obj(vec![(\"{v}\".to_string(), {json})]), ").unwrap();
                    }
                }
                let names: Vec<&str> = vs.iter().map(|(v, _)| v.as_str()).collect();
                writeln!(out, "impl J for super::{n} {{\n    fn from_j(j: &Json) -> Result<Self, String> {{ match j {{ {from}other => Err(format!(\"{{}} is no `{n}`: a variant's name, or an object of one ({})\", other.show())) }} }}\n    #[allow(unused_variables)]\n    fn to_j(&self) -> Json {{ match self {{ {to}}} }}\n}}", names.join(", ")).unwrap();
            }
            _ => {}
        }
    }
    (known, out)
}

pub(crate) fn replay_param_type(
    program: &Program,
    spec: &Spec,
    a: &crate::ast::Action,
    k: usize,
    domain: &crate::ast::Tokens,
    known: &BTreeSet<String>,
) -> Option<String> {
    if let Some(Some(ty)) = a.types.get(k) {
        return Some(render(ty));
    }
    if let Some(ty) = crate::spec_proof::param_type(program, spec, a, k, domain) {
        return Some(ty);
    }
    for (i, t) in domain.iter().enumerate() {
        if known.contains(&t.text)
            && domain.get(i + 1).is_some_and(|next| next.is("::") || next.is("{") || next.is("("))
        {
            return Some(t.text.clone());
        }
    }
    if domain.iter().any(|t| t.is("true") || t.is("false")) {
        return Some("bool".to_string());
    }
    let name = a.params[k].0.as_str();
    let var_type = |id: &str| {
        spec.vars
            .iter()
            .find(|v| v.name == id)
            .map(|v| render(&v.ty))
            .filter(|ty| ty == "bool" || known.contains(ty.as_str()))
    };
    const OPS: [&str; 4] = ["==", "!=", "=", "+="];
    for code in a.guard.iter().chain([&a.body]) {
        for (i, t) in code.iter().enumerate() {
            if t.text != name {
                continue;
            }
            if i >= 2 && OPS.iter().any(|op| code[i - 1].is(op)) {
                if let Some(ty) = var_type(&code[i - 2].text) {
                    return Some(ty);
                }
            }
            if let (Some(op), Some(rhs)) = (code.get(i + 1), code.get(i + 2)) {
                if OPS.iter().any(|w| op.is(w)) {
                    if let Some(ty) = var_type(&rhs.text) {
                        return Some(ty);
                    }
                }
            }
            if let Some(ty) = fn_arg_known_type(program, code, i, known) {
                return Some(ty);
            }
        }
    }
    None
}

fn fn_arg_known_type(program: &Program, code: &[Token], i: usize, known: &BTreeSet<String>) -> Option<String> {
    if !code.get(i + 1)?.is(",") && !code[i + 1].is(")") {
        return None;
    }
    let (mut depth, mut place) = (0i32, 0usize);
    let open = (0..i).rev().find(|&j| {
        let t = &code[j];
        depth += i32::from([")", "]", "}"].iter().any(|w| t.is(w))) - i32::from(["(", "[", "{"].iter().any(|w| t.is(w)));
        place += usize::from(depth == 0 && t.is(","));
        depth < 0
    })?;
    let before = if place == 0 { open + 1 == i } else { code[i - 1].is(",") };
    let called = code.get(open.checked_sub(1)?).filter(|_t| code[open].is("(") && before)?;
    let free = open < 2 || (!code[open - 2].is(".") && !code[open - 2].is("::"));
    let item = program.rust_items.iter().find(|item| free && item.keyword == "fn" && item.name.as_deref() == Some(called.text.as_str()))?;
    let from = item.body.iter().position(|t| t.is("("))? + 1;
    let mut depth = 0i32;
    let to = from + item.body[from..].iter().position(|t| {
        depth += i32::from(t.is("(")) - i32::from(t.is(")"));
        depth < 0
    })?;
    let param = crate::sugar::split_top(&item.body[from..to], ",").into_iter().nth(place)?;
    let ty = render(&param[param.iter().position(|t| t.is(":"))? + 1..]);
    (ty == "bool" || known.contains(&ty)).then_some(ty)
}

/// The replayer's Rust: the program's functions, the spec as a state and a function per action,
/// and the dispatch from a trace line to them.
fn replayer(program: &Program, spec: Option<&Spec>, abstract_fn: Option<&str>) -> Result<String, String> {
    let mut out = String::from("#![allow(warnings)]\n");
    out.push_str(&crate::gen::functions(program)?);
    // The replayer's own names live in modules of their own, so that none hides one of the program's.
    out.push_str("\nfn main() { danger_replay::main() }\n");
    let mut spec_mod = String::from("mod danger_spec {\nuse super::*;\n");
    out.push_str("mod danger_replay {\nuse super::*;\n");
    out.push_str(RUNTIME);
    let (known, impls) = program_types(program);
    out.push_str(&impls);
    // The functions a trace can call.
    out.push_str("\nfn call(name: &str, args: &[Json]) -> Result<Done, String> {\n    match name {\n");
    let mut callable = Vec::new();
    for item in &program.rust_items {
        if item.keyword != "fn" || item.inlined || item.only == Some(Only::Model) || item.name.as_deref().is_some_and(|n| n.starts_with("__dg")) {
            continue;
        }
        let Some((name, params, ret)) = signature(&item.body, &known) else { continue };
        let got: Vec<String> = (0..params.len()).map(|k| format!("let a{k}: {} = arg(args, {k}, \"`{name}`\")?;", params[k].0)).collect();
        let passed: Vec<String> = (0..params.len()).map(|k| if params[k].1 { format!("&a{k}") } else { format!("a{k}") }).collect();
        writeln!(
            out,
            "        \"{name}\" => {{ if args.len() != {0} {{ return Err(format!(\"`{name}` takes {0} arguments, the trace gives {{}}\", args.len())); }} {1} let r: {ret} = caught(move || super::{name}({2})).map_err(|p| format!(\"PANIC {{p}}\"))?; Ok(Done::Value(r.to_j())) }}",
            params.len(),
            got.join(" "),
            passed.join(", ")
        )
        .unwrap();
        callable.push(name);
    }
    writeln!(out, "        other => Err(format!(\"the program has no function `{{other}}` that a trace can call (it can: {})\")),\n    }}\n}}", callable.join(", ")).unwrap();
    let state = crate::spec_proof::STATE;
    match spec {
        None => {
            if abstract_fn.is_some() {
                return Err("--project requires --spec".into());
            }
            out.push_str("fn abstract_json(j: &Json, strict: bool) -> Result<Json, String> { if strict { return Err(\"concrete state requires `project SPEC(x: Type) { .. }` in the .dg file or `--project FN`\".into()); } Ok(j.clone()) }\n");
            out.push_str("fn history_main(_: &str, _: &str, _: Option<&str>, _: &[String], _: usize, _: usize) { println!(\"INVALID: a history needs --spec\"); std::process::exit(4) }\n#[derive(Clone)] struct NoSpec;\nfn initial() -> NoSpec { NoSpec }\nfn view(_: &NoSpec) -> Json { Json::Null }\nfn set(_: &mut NoSpec, _: &Json) -> Result<(), String> { Err(\"`before` needs --spec\".into()) }\nfn step(_: &mut NoSpec, name: &str, _: &[Json]) -> Result<Done, String> { Err(format!(\"`action {name}` needs --spec\")) }\nfn check_invariants(_: &NoSpec) -> Option<&'static str> { None }\n");
        }
        Some(spec) => {
            let ty = format!("{}State", spec.name);
            let lower = spec.name.to_lowercase();
            let copy = spec.vars.iter().all(|v| crate::spec_proof::copyable(program, &v.ty));
            spec_mod.push_str(&crate::spec_proof::state(spec, &ty, copy).1.replacen(" struct ", " pub(crate) struct ", 1));
            // Not `initial`, which would hide a function of the program that the spec's first state calls.
            writeln!(spec_mod, "\npub(crate) fn danger_initial() -> {ty} {{ {ty} {{ {} }} }}", crate::spec_proof::inits(spec)).unwrap();
            if let Some(fname) = abstract_fn {
                let item = program
                    .rust_items
                    .iter()
                    .find(|i| i.keyword == "fn" && i.name.as_deref() == Some(fname))
                    .ok_or_else(|| format!("--project: the program has no function `{fname}`"))?;
                let (_, params, _) = signature(&item.body, &known)
                    .ok_or_else(|| format!("--project `{fname}`: parameters and return type must be JSON-readable"))?;
                let [(in_ty, borrowed)] = params.as_slice() else {
                    return Err(format!("--project `{fname}` must take exactly one parameter, found {}", params.len()));
                };
                let pass = if *borrowed { "&danger_in" } else { "danger_in" };
                let wrap = if spec.vars.len() == 1 {
                    format!("Ok(Json::Obj(vec![(\"{}\".to_string(), other)]))", spec.vars[0].name)
                } else {
                    format!("Err(\"--project `{fname}` must return an object/struct for `spec {}`\".into())", spec.name)
                };
                writeln!(
                    out,
                    "fn abstract_json(j: &Json, _strict: bool) -> Result<Json, String> {{ let danger_in: {in_ty} = J::from_j(j)?; let danger_out = caught(move || super::{fname}({pass})).map_err(|p| format!(\"PANIC {{p}}\"))?; let danger_j = danger_out.to_j(); match danger_j {{ Json::Obj(_) => Ok(danger_j), other => {wrap}, }} }}"
                )
                .unwrap();
            } else if let Some(abs) = program.abstractions.iter().find(|a| a.spec == spec.name) {
                if !j_type(&abs.input_ty, &known) {
                    return Err(format!(
                        "line {}: `project {}`: input type `{}` is not JSON-readable",
                        abs.line,
                        abs.spec,
                        render(&abs.input_ty)
                    ));
                }
                let in_ty = render(&abs.input_ty);
                let struct_fields: Vec<String> = abs
                    .fields
                    .iter()
                    .map(|(f, _)| {
                        let v = spec
                            .vars
                            .iter()
                            .find(|v| &v.name == f)
                            .ok_or_else(|| format!("line {}: `project {}`: spec `{}` has no variable `{f}`", abs.line, abs.spec, spec.name))?;
                        Ok(format!("pub {f}: {}", render(&v.ty)))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                let assign_fields: Vec<String> = abs
                    .fields
                    .iter()
                    .map(|(f, expr)| format!("{f}: ({})", render(expr)))
                    .collect();
                let json_fields: Vec<String> = abs
                    .fields
                    .iter()
                    .map(|(f, _)| format!("(\"{f}\".to_string(), danger_abs.{f}.to_j())"))
                    .collect();
                let var_pats: Vec<String> = spec.vars.iter().map(|v| format!("\"{}\"", v.name)).collect();
                let is_model_key = if var_pats.is_empty() {
                    "false".to_string()
                } else {
                    format!("matches!(k.as_str(), {})", var_pats.join(" | "))
                };
                writeln!(
                    spec_mod,
                    "pub(crate) struct DangerAbstracted {{ {} }}\n#[allow(unused_variables, unused_parens, clippy::all)]\npub(crate) fn danger_abstract_{lower}({}: &{in_ty}) -> DangerAbstracted {{ DangerAbstracted {{ {} }} }}",
                    struct_fields.join(", "),
                    abs.param,
                    assign_fields.join(", ")
                )
                .unwrap();
                writeln!(
                    out,
                    "fn abstract_json(j: &Json, strict: bool) -> Result<Json, String> {{ match <{in_ty}>::from_j(j) {{ Ok(danger_raw) => {{ let danger_abs = caught(move || super::danger_spec::danger_abstract_{lower}(&danger_raw)).map_err(|p| format!(\"PANIC {{p}}\"))?; Ok(Json::Obj(vec![{}])) }} Err(concrete_err) => {{ if !strict {{ if let Json::Obj(fields) = j {{ if fields.iter().all(|(k, _)| {is_model_key}) {{ return Ok(j.clone()); }} }} }} Err(concrete_err) }} }} }}",
                    json_fields.join(", ")
                )
                .unwrap();
            } else {
                out.push_str("fn abstract_json(j: &Json, strict: bool) -> Result<Json, String> { if strict { return Err(\"concrete state requires `project SPEC(x: Type) { .. }` in the .dg file or `--project FN`\".into()); } Ok(j.clone()) }\n");
            }
            writeln!(out, "use super::danger_spec::{ty};\nfn initial() -> {ty} {{ super::danger_spec::danger_initial() }}").unwrap();
            let fields: Vec<String> = spec.vars.iter().map(|v| format!("(\"{0}\".to_string(), s.{0}.to_j())", v.name)).collect();
            writeln!(out, "fn view(s: &{ty}) -> Json {{ Json::Obj(vec![{}]) }}", fields.join(", ")).unwrap();
            let arms: String = spec.vars.iter().map(|v| format!("\"{0}\" => s.{0} = J::from_j(v).map_err(|e| format!(\"{0}: {{e}}\"))?, ", v.name)).collect();
            writeln!(out, "fn set(s: &mut {ty}, j: &Json) -> Result<(), String> {{ let Json::Obj(fields) = j else {{ return Err(\"an object of the spec's variables\".into()) }}; for (k, v) in fields {{ match k.as_str() {{ {arms}other => return Err(format!(\"`spec {}` has no variable `{{other}}`\")), }} }} Ok(()) }}", spec.name).unwrap();
            // Its own names are prefixed, since an action's parameter may be called `s`, `args` or `now`.
            writeln!(out, "fn step(danger_s: &mut {ty}, danger_name: &str, danger_args: &[Json]) -> Result<Done, String> {{\n    match danger_name {{").unwrap();
            for a in &spec.actions {
                let mut types = Vec::new();
                for (k, (p, domain)) in a.params.iter().enumerate() {
                    types.push(replay_param_type(program, spec, a, k, domain, &known).ok_or_else(|| format!("line {}: nothing says the type of parameter `{p}` of `{}`: write it, as in `{p}: T in {}`", a.line, a.name, render(domain)))?);
                }
                spec_mod.push_str(&crate::spec_proof::applied_with_types(spec, a, copy, &types).1.replacen("] fn ", "] pub(crate) fn ", 1));
                spec_mod.push('\n');
                let lets: String = spec.vars.iter().map(|v| format!("let {0}: {1} = {state}.{0}.clone(); ", v.name, render(&v.ty))).collect();
                let params: String = a.params.iter().zip(&types).map(|((p, _), t)| format!(", {p}: {t}")).collect();
                let guard = a.guard.as_ref().map_or_else(|| "true".to_string(), |g| render(g));
                writeln!(spec_mod, "#[allow(unused_variables)] pub(crate) fn guard_{lower}_{}({state}: &{ty}{params}) -> bool {{ {lets}{guard} }}", a.name).unwrap();
                let got: String = a.params.iter().zip(&types).enumerate().map(|(k, ((p, _), t))| format!("let {p}: {t} = arg(danger_args, {k}, \"`{}`\")?; ", a.name)).collect();
                let within: String = a
                    .params
                    .iter()
                    .filter(|(_, domain)| !domain.is_empty() && !crate::parser::effects::given_only(domain))
                    .map(|(p, domain)| format!("if !({}).contains(&{p}) {{ return Ok(Done::Refused(format!(\"`{p}` = {{:?}} is outside its domain `{}`\", {p}))); }} ", render(domain), render(domain).replace('{', "{{").replace('}', "}}")))
                    .collect();
                // A domain may read the spec's variables (`want in f(v)..f(v) + 1`).
                let read_by: Vec<Token> = a.params.iter().flat_map(|(_, d)| d.iter()).cloned().collect();
                let domain_lets: String = spec.vars.iter().map(|v| if crate::gen::is_copy_prim(&render(&v.ty)) { format!("#[allow(unused_variables)] let {0}: {1} = danger_s.{0}; ", v.name, render(&v.ty)) } else if crate::array_ref::guard_can_borrow_var(&read_by, &v.name) { format!("#[allow(unused_variables)] let {0}: &{1} = &danger_s.{0}; ", v.name, render(&v.ty)) } else { format!("#[allow(unused_variables)] let {0}: {1} = danger_s.{0}.clone(); ", v.name, render(&v.ty)) }).collect();
                let names: Vec<&str> = a.params.iter().map(|(p, _)| p.as_str()).collect();
                let pass: String = names.iter().map(|p| format!(", {p}")).collect();
                let cloned: String = names.iter().map(|p| format!(", {p}.clone()")).collect();
                writeln!(
                    out,
                    "        \"{0}\" => {{ if danger_args.len() != {1} {{ return Err(format!(\"`{0}` takes {1} arguments, the trace gives {{}}\", danger_args.len())); }} {got}{{ {domain_lets}{within}}} let danger_now = danger_s.clone(); if !caught(|| super::danger_spec::guard_{lower}_{0}(&danger_now{cloned})).map_err(|p| format!(\"PANIC {{p}}\"))? {{ return Ok(Done::Refused(\"its guard is false in the state before it\".into())); }} *danger_s = caught(move || super::danger_spec::spec_{lower}_{0}(danger_now{pass})).map_err(|p| format!(\"PANIC {{p}}\"))?; Ok(Done::Value(Json::Null)) }}",
                    a.name,
                    a.params.len()
                )
                .unwrap();
            }
            let names: Vec<&str> = spec.actions.iter().map(|a| a.name.as_str()).collect();
            writeln!(out, "        other => Err(format!(\"`spec {}` has no action `{{other}}` (it has: {})\")),\n    }}\n}}", spec.name, names.join(", ")).unwrap();
            let model_only: BTreeSet<String> = program
                .rust_items
                .iter()
                .filter(|i| i.only == Some(Only::Model))
                .filter_map(|i| i.name.clone())
                .collect();
            let mut inv_checks = String::new();
            for inv in &spec.invariants {
                if inv.expr.iter().any(|t| t.is_ident() && model_only.contains(&t.text)) {
                    continue;
                }
                let lets: String = spec.vars.iter().map(|v| format!("let {0}: {1} = {state}.{0}.clone(); ", v.name, render(&v.ty))).collect();
                writeln!(
                    spec_mod,
                    "#[allow(unused_variables, unused_parens, clippy::all)] pub(crate) fn inv_{lower}_{}({state}: &{ty}) -> bool {{ {lets}{} }}",
                    inv.name,
                    render(&inv.expr)
                )
                .unwrap();
                writeln!(
                    inv_checks,
                    "    let danger_obs = danger_s.clone(); if !caught(move || super::danger_spec::inv_{lower}_{0}(&danger_obs)).unwrap_or(false) {{ return Some(\"{0}\"); }}",
                    inv.name
                )
                .unwrap();
            }
            writeln!(out, "#[allow(unused_variables)]\nfn check_invariants(danger_s: &{ty}) -> Option<&'static str> {{\n{inv_checks}    None\n}}").unwrap();
            out.push_str(&crate::trace_history::effect_states(program, spec, &ty));
            out.push_str(&crate::trace_history::action_states(program, spec, &ty, &known)?);
            out.push_str(crate::trace_history::HISTORY);
        }
    }
    out.push_str(&effects(program, &known)?);
    out.push_str("}\n");
    spec_mod.push_str("}\n");
    out.push_str(&spec_mod);
    Ok(out)
}

/// The replayer's `Effects`: for each spec that effects are bound to, the states that agree with the
/// trace so far (a choice that `returns` hides may leave several), or none known after a trace whose
/// first parts were dropped; and the step of an `effect` line.
fn effects(program: &Program, known: &BTreeSet<String>) -> Result<String, String> {
    let mut out = String::new();
    let specs: Vec<&Spec> = program.specs.iter().filter(|s| program.effects.iter().any(|e| e.spec == s.name)).collect();
    out.push_str("struct Effects { unchecked: usize, ");
    for spec in &specs {
        write!(out, "{0}: Option<Vec<super::__dg_spec_{0}>>, ", spec.name).unwrap();
    }
    out.push_str("}\nimpl Effects {\n    fn new(dropped: bool) -> Self { Effects { unchecked: 0, ");
    for spec in &specs {
        write!(out, "{0}: if dropped {{ None }} else {{ Some(vec![super::__dg_spec_{0}_init()]) }}, ", spec.name).unwrap();
    }
    out.push_str("} }\n");
    out.push_str("    #[allow(unused_variables, unused_mut)]\n    fn step(&mut self, name: &str, args: &[Json], result: Option<&Json>, before: Option<&Json>, after: Option<&Json>) -> Result<Done, String> {\n        match name {\n");
    for spec in &specs {
        let s = &spec.name;
        // The state's variables as JSON, when each has a type a trace can give.
        let readable = spec.vars.iter().all(|v| j_type(&v.ty, known));
        let (view, set) = if readable {
            let fields: Vec<String> = spec.vars.iter().map(|v| format!("(\"{0}\".to_string(), danger_st.{0}.to_j())", v.name)).collect();
            let arms: String = spec.vars.iter().map(|v| format!("\"{0}\" => danger_st.{0} = J::from_j(v).map_err(|e| format!(\"{0}: {{e}}\"))?, ", v.name)).collect();
            (
                format!("Json::Obj(vec![{}])", fields.join(", ")),
                format!("{{ let Json::Obj(fields) = danger_j else {{ return Err(\"an object of the spec's variables\".into()) }}; for (k, v) in fields {{ match k.as_str() {{ {arms}other => return Err(format!(\"`spec {s}` has no variable `{{other}}`\")), }} }} }}"),
            )
        } else {
            ("Json::Null".to_string(), format!("return Err(\"a variable of `spec {s}` has a type that a trace cannot give\".into());"))
        };
        for e in program.effects.iter().filter(|e| &e.spec == s) {
            let n = &e.name;
            let got: String = e.params.iter().enumerate().map(|(k, (_, ty))| format!("let a{k}: {} = arg(args, {k}, \"`{n}`\")?; ", render(ty))).collect();
            let pass: String = (0..e.params.len()).map(|k| format!(", a{k}.clone()")).collect();
            let ret = e.ret.as_ref().map_or("()".to_string(), |r| render(r));
            writeln!(
                out,
                "            \"{n}\" => {{\n\
                 \x20               if args.len() != {np} {{ return Err(format!(\"`{n}` takes {np} arguments, the trace gives {{}}\", args.len())); }}\n\
                 \x20               {got}\n\
                 \x20               let mut known = match self.{s}.take() {{ Some(states) => states, None => match before {{ Some(_) => vec![super::__dg_spec_{s}_init()], None => {{ self.unchecked += 1; return Ok(Done::Value(Json::Obj(Vec::new()))); }} }} }};\n\
                 \x20               if let Some(danger_j) = before {{ for danger_st in known.iter_mut() {{ {set} }} }}\n\
                 \x20               let mut next: Vec<super::__dg_spec_{s}> = Vec::new();\n\
                 \x20               let mut allowed: Vec<String> = Vec::new();\n\
                 \x20               let mut results: Vec<Json> = Vec::new();\n\
                 \x20               let mut afters: Vec<Json> = Vec::new();\n\
                 \x20               for st in &known {{\n\
                 \x20                   let count = caught(|| super::__dg_eff_{n}_count(st{pass})).map_err(|p| format!(\"PANIC {{p}}\"))?;\n\
                 \x20                   for k in 0..count {{\n\
                 \x20                       let mut danger_st = st.clone();\n\
                 \x20                       let r: {ret} = caught(|| super::__dg_eff_{n}_take(&mut danger_st{pass}, k)).map_err(|p| format!(\"PANIC {{p}}\"))?;\n\
                 \x20                       let rj = r.to_j();\n\
                 \x20                       let aj = {view};\n\
                 \x20                       let same = result.map_or(true, |e| differ(\"result\", e, &rj).is_none());\n\
                 \x20                       let after_ok = after.map_or(true, |e| differ(\"after\", e, &aj).is_none());\n\
                 \x20                       if same && after_ok {{ if !next.contains(&danger_st) {{ next.push(danger_st); }} if !results.contains(&rj) {{ results.push(rj); }} if {readable} && !afters.contains(&aj) {{ afters.push(aj); }} }} else if allowed.len() < 6 {{ let shown = rj.show(); if !allowed.contains(&shown) {{ allowed.push(shown); }} }}\n\
                 \x20                   }}\n\
                 \x20               }}\n\
                 \x20               if next.is_empty() {{\n\
                 \x20                   self.{s} = Some(known);\n\
                 \x20                   let trace = result.map_or(\"no result\".to_string(), |r| r.show());\n\
                 \x20                   return Ok(Done::Refused(if allowed.is_empty() {{ format!(\"`{s}.{a}` allows no answer to these arguments, and the trace says {{trace}}\") }} else {{ format!(\"the trace's result {{trace}} is no answer `{s}.{a}` allows (it allows {{}})\", allowed.join(\", \")) }}));\n\
                 \x20               }}\n\
                 \x20               self.{s} = Some(next);\n\
                 \x20               let mut filled = Vec::new();\n\
                 \x20               if result.is_none() && results.len() == 1 {{ filled.push((\"result\".to_string(), results.pop().unwrap())); }}\n\
                 \x20               if after.is_none() && afters.len() == 1 {{ filled.push((\"after\".to_string(), afters.pop().unwrap())); }}\n\
                 \x20               Ok(Done::Value(Json::Obj(filled)))\n\
                 \x20           }}",
                np = e.params.len(),
                a = e.action,
            )
            .unwrap();
        }
    }
    let names: Vec<&str> = program.effects.iter().map(|e| e.name.as_str()).collect();
    writeln!(out, "            other => Err(format!(\"the program has no effect `{{other}}` (it has: {})\")),\n        }}\n    }}\n}}", names.join(", ")).unwrap();
    Ok(out)
}

pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    enum WriteMode { InPlace, To(PathBuf) }
    let (mut file, mut traces, mut spec, mut model, mut variants, mut json, mut order, mut write) = (None, Vec::<PathBuf>::new(), None, None, Vec::new(), false, None, None::<WriteMode>);
    let (mut history, mut searched, mut abstract_fn) = (None::<PathBuf>, Vec::<String>::new(), None::<String>);
    let mut it = args.iter().peekable();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--trace" => traces.push(PathBuf::from(it.next().ok_or("--trace takes the recorded trace, one JSON object a line")?)),
            "--order" => order = Some(it.next().ok_or("--order takes the keys that order the lines of several traces, as `zxid,t`")?.clone()),
            "--write" => {
                let next = it.peek().copied().filter(|n| !n.starts_with('-') && !(file.is_none() && n.ends_with(".dg")));
                write = Some(match next {
                    Some(path) => {
                        let path = path.clone();
                        it.next();
                        WriteMode::To(PathBuf::from(path))
                    }
                    None => WriteMode::InPlace,
                });
            }
            "--history" => history = Some(PathBuf::from(it.next().ok_or("--history takes the recorded history, one op a line")?)),
            "--by" | "--budget" | "--core-tries" | "--unbounded" => {
                let value = it.next().ok_or_else(|| format!("{arg} takes a value"))?;
                if !["--by", "--unbounded"].contains(&arg.as_str()) && value.parse::<usize>().is_err() {
                    return Err(format!("{arg} takes a number"));
                }
                searched.extend([arg.clone(), value.clone()]);
            }
            "--spec" => spec = Some(it.next().ok_or("--spec takes the name of a spec")?.clone()),
            "--project" => abstract_fn = Some(it.next().ok_or("--project takes the name of a function")?.clone()),
            "--abstract" => {
                crate::deprecations::record_cli("--abstract", "--project", "`--abstract` is deprecated; use `--project FN`");
                abstract_fn = Some(it.next().ok_or("--abstract takes the name of a function")?.clone());
            }
            "--variant" => variants.push(it.next().ok_or("--variant takes a name")?.clone()),
            "--model" => model = Some(it.next().ok_or("--model takes the name of a `model` block")?.clone()),
            "--json" | "--brief" => json = true,
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help replay`.")),
            a => {
                if file.replace(a.to_owned()).is_some() {
                    return Err("danger replay takes one .dg file".into());
                }
            }
        }
    }
    let usage = "usage: danger replay FILE.dg --trace TRACE.jsonl [--trace MORE.jsonl].. [--order KEY,..] [--write [OUT.jsonl]] [--spec S] [--project FN] [--model M] [--variant V].. [--json]\n       danger replay FILE.dg --spec S --history HISTORY.jsonl [--project FN] [--by KEY] [--unbounded NAME,..] [--budget N] [--core-tries N] [--model M] [--variant V].. [--json]";
    let file = file.ok_or(usage)?;
    if traces.is_empty() == history.is_none() {
        return Err(usage.into());
    }
    if history.is_some() && spec.is_none() {
        return Err("--history checks the history against a spec: name it with --spec S".into());
    }
    if history.is_none() && !searched.is_empty() {
        return Err(format!("{} goes with --history", searched[0]));
    }
    if write.is_some() && history.is_some() {
        return Err("--write goes with --trace, not --history".into());
    }
    if matches!(write, Some(WriteMode::InPlace)) && traces.len() > 1 {
        return Err("--write without an output path takes one --trace file; pass --write OUT.jsonl to write merged traces".into());
    }
    let write_path = match write {
        Some(WriteMode::To(path)) => Some(path),
        Some(WriteMode::InPlace) => traces.first().cloned(),
        None => None,
    };
    let trace = traces.first().or(history.as_ref()).unwrap().clone();
    let source = crate::Source::load(Path::new(&file))?;
    // The params as `danger check` sets them: the `model` block --model names, or the unnamed one.
    let mut program = source.program.clone();
    program.apply_model(model.as_deref()).map_err(|e| format!("{file}: {}", e.message))?;
    let program = &program;
    for v in &variants {
        if !source.variants.contains(v) {
            return Err(format!("{file} has no `variant {v};`"));
        }
    }
    let chosen = match &spec {
        Some(name) => Some(program.specs.iter().find(|s| &s.name == name).ok_or_else(|| format!("{file} has no `spec {name}`"))?),
        None => None,
    };
    let text = replayer(program, chosen, abstract_fn.as_deref()).map_err(|why| format!("{file}: {why}"))?;
    let dir = source.crate_dir.join("replay");
    std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    // A history's search runs many steps: it is worth an optimized build.
    let optimized = history.is_some();
    let key = crate::cli::toolchain::sha256_bytes(format!("{text}\n{variants:?}\n{optimized}").as_bytes());
    let bin = dir.join(format!("replay-{}", &key[..16]));
    if !bin.exists() {
        // Named by what it holds and by this process, so that two replays at once build apart. Not after a dot, since rustc drops an extension.
        let pid = std::process::id();
        let main = dir.join(format!("replay-{}-{pid}.rs", &key[..16]));
        let building = dir.join(format!("replay-{}-{pid}", &key[..16]));
        std::fs::write(&main, &text).map_err(|e| format!("cannot write {}: {e}", main.display()))?;
        let mut rustc = std::process::Command::new(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into()));
        rustc.args(["--edition", "2021", "-C", "overflow-checks=on"]);
        if optimized {
            rustc.args(["-C", "opt-level=2"]);
        }
        rustc.arg("-o").arg(&building).arg(&main);
        for v in &variants {
            rustc.args(["--cfg", &format!("feature=\"{v}\"")]);
        }
        let built = rustc.output().map_err(|e| format!("cannot run rustc: {e}"))?;
        if !built.status.success() {
            return Err(format!("{file}: the replayer does not compile ({}): {}", main.display(), String::from_utf8_lossy(&built.stderr).lines().take(12).collect::<Vec<_>>().join("\n")));
        }
        let _ = std::fs::remove_file(&main);
        std::fs::rename(&building, &bin).map_err(|e| format!("cannot move {} to {}: {e}", building.display(), bin.display()))?;
    }
    let mut command = std::process::Command::new(&bin);
    command.args(&traces);
    if let Some(history) = &history {
        command.arg("--history").arg(history).args(["--spec-name", spec.as_deref().unwrap_or_default()]).args(&searched);
    }
    if let Some(order) = &order {
        command.args(["--order", order]);
    }
    if let Some(dest) = &write_path {
        command.arg("--write").arg(dest);
    }
    let ran = command.output().map_err(|e| format!("cannot run {}: {e}", bin.display()))?;
    let mut said = String::from_utf8_lossy(&ran.stdout).trim().to_string();
    if said.is_empty() && !ran.status.success() {
        said = String::from_utf8_lossy(&ran.stderr).trim().to_string();
    }
    let code = ran.status.code().unwrap_or(4);
    let code = if [0, 1, 2, 4].contains(&code) { code } else { 4 };
    // The core of a history with no order, as the ops' own lines.
    let core = said.lines().find_map(|l| l.strip_prefix("CORE ")).map(str::to_string);
    said = said.lines().filter(|l| !l.starts_with("CORE ")).collect::<Vec<_>>().join("\n");
    if json {
        let q = crate::cli::quoted;
        let (said, verdict) = match said.split_once("\nVERDICT ") {
            Some((first, verdict)) => (first.to_string(), Some(format!("VERDICT {verdict}"))),
            None => (said.clone(), None),
        };
        let (outcome, detail) = match said.split_once(": ") {
            Some((head, rest)) => (head.to_lowercase(), rest.to_string()),
            None => ("error".into(), said.clone()),
        };
        let line = detail.strip_prefix("line ").and_then(|r| r.split(':').next()).and_then(|n| n.parse::<u64>().ok());
        crate::cli::brief::emit(&format!(
            "{{\"version\":1,\"command\":\"replay\",\"input\":{},\"trace\":{},\"traces\":[{}],\"outcome\":{},\"exit_code\":{code},\"line\":{},\"detail\":{},\"verdict\":{},\"core\":{}}}",
            q(&file),
            q(&trace.display().to_string()),
            traces.iter().map(|t| q(&t.display().to_string())).collect::<Vec<_>>().join(","),
            q(&outcome),
            line.map_or("null".into(), |l| l.to_string()),
            q(&detail),
            verdict.as_deref().map_or("null".into(), q),
            core.as_deref().unwrap_or("null")
        ));
    } else {
        println!("{said}");
    }
    Ok(ExitCode::from(code as u8))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_signature_gives_the_types_a_trace_passes() {
        let tokens = crate::lexer::lex("fn ex_multi(w: [u64; WN], out: [u64; OW], inc: u64) -> [u64; WR] { w }").unwrap();
        let none = BTreeSet::new();
        let (name, params, ret) = signature(&tokens, &none).unwrap();
        assert_eq!((name.as_str(), params.len(), ret.replace(' ', "")), ("ex_multi", 3, "[u64;WR]".to_string()));
        // A borrowed argument is read as what it borrows, and passed by reference.
        let (_, params, _) = signature(&crate::lexer::lex("fn f(w: &[u64], s: &str) -> u64 { 0 }").unwrap(), &none).unwrap();
        assert_eq!(params, vec![("Vec<u64>".to_string(), true), ("String".to_string(), true)]);
        assert!(signature(&crate::lexer::lex("fn f(w: &mut Vec<u64>) -> u64 { 0 }").unwrap(), &none).is_none());
        assert!(signature(&crate::lexer::lex("fn f(p: Part) -> u64 { 0 }").unwrap(), &none).is_none());
        let known: BTreeSet<String> = ["Part".to_string()].into();
        assert!(signature(&crate::lexer::lex("fn f(p: &Part) -> Result<Vec<Vec<Part>>, String> { 0 }").unwrap(), &known).is_some());
    }
}
