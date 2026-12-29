//! Random small programs that `--prove` can take, each with its own exhaustive
//! run, so a test can hold every accepted proof against what the program does.

use std::collections::HashSet;
use std::fmt::Write;

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % n as u64) as usize
    }

    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    pub fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len())]
    }
}

/// How a random program is written: the same runs in other types, with functions or with a monitor.
#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub struct Look {
    pub ty: &'static str,
    /// In wide types each number stands for that many `K`, so that arithmetic ends where it does in `u8`.
    bits: u32,
    calls: bool,
    /// The two words are one array, which operations index with a local.
    array: bool,
    /// A monitor keeps the ghost, and changes state with it.
    pub monitor: bool,
    /// A `lemma`, which need not hold.
    lemma: bool,
    given: Given,
    starts: Starts,
}

/// The numbers that the state of a program starts with.
#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub struct Starts {
    pub words: [u8; 2],
    pub locked: u8,
    pub ghost: u8,
    pub own: [u8; 2],
}

/// How a program gives a number a name.
#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub enum Given {
    Const,
    Param,
    /// A `param` with another value than the one that its `model` block gives it.
    Model,
}

#[allow(dead_code)]
impl Given {
    pub fn random(rng: &mut Rng) -> Self {
        rng.pick(&[Given::Const, Given::Param, Given::Model, Given::Model, Given::Model])
    }

    pub fn item(self, name: &str, ty: &str, value: u64) -> String {
        match self {
            Given::Const => format!("const {name}: {ty} = {value};"),
            Given::Param => format!("param {name}: {ty} = {value};"),
            Given::Model => format!("param {name}: {ty} = {};\nmodel {{ {name} = {value}; }}", value + 1),
        }
    }
}

#[allow(dead_code)]
impl Look {
    pub const PLAIN: Look = Look { ty: "u8", bits: 8, calls: false, array: false, monitor: false, lemma: false, given: Given::Const, starts: Starts { words: [0; 2], locked: 0, ghost: 0, own: [0; 2] } };

    pub fn random(rng: &mut Rng) -> Self {
        let (ty, bits) = rng.pick(&[("u8", 8), ("u16", 16), ("u32", 32), ("u64", 64), ("usize", 64), ("bool", 1)]);
        let mut look = Look { ty, bits, calls: rng.chance(50), array: rng.chance(30), monitor: rng.chance(40), lemma: rng.chance(30), given: Given::random(rng), ..Look::PLAIN };
        let base = usize::from(look.base());
        let mut start = || if rng.chance(60) { 0 } else { rng.below(base) as u8 };
        look.starts = Starts { words: [start(), start()], locked: start(), ghost: start(), own: [start(), start()] };
        look
    }

    pub fn starts(&self) -> Starts {
        let words = if self.array { [self.starts.words[0]; 2] } else { self.starts.words };
        Starts { words, ..self.starts }
    }

    /// The number without a name, as a start has to be.
    pub fn literal(&self, n: u8) -> String {
        Look { calls: false, ..*self }.number(n)
    }

    /// The same with a name for each word.
    pub fn with_words(self) -> Self {
        Look { array: false, ..self }
    }

    /// How many numbers there are.
    pub fn base(&self) -> u8 {
        if self.is_bool() { 2 } else { 3 }
    }

    pub fn is_bool(&self) -> bool {
        self.bits == 1
    }

    pub fn is_wide(&self) -> bool {
        self.bits > 8
    }

    /// In wide types one is `K`, and two is written out, so that a wrong `K` changes the runs.
    pub fn number(&self, n: u8) -> String {
        match n {
            _ if self.is_bool() => ["false", "true"][usize::from(n)].to_owned(),
            1 if self.is_wide() && self.calls => "K".to_owned(),
            3.. if self.is_wide() && self.calls => format!("{n} * K"),
            _ if self.is_wide() => (u64::from(n) << (self.bits - 8)).to_string(),
            _ => n.to_string(),
        }
    }

    /// The next number, and after the last one the first.
    pub fn next(&self, of: &str) -> String {
        if self.calls {
            format!("next({of})")
        } else {
            self.after(of)
        }
    }

    fn after(&self, of: &str) -> String {
        if self.is_bool() {
            format!("!{of}")
        } else {
            format!("({of} + {}) % {}", self.number(1), if self.is_wide() { format!("({})", self.number(3)) } else { "3".to_owned() })
        }
    }

    pub fn compare(&self, of: &str, op: &str, n: u8) -> String {
        if self.calls && op == "==" {
            format!("same({of}, {})", self.number(n))
        } else {
            format!("{of} {op} {}", self.number(n))
        }
    }

    /// Any number below `n`.
    pub fn choose(&self, to: &str, n: u8) -> String {
        if self.is_bool() {
            format!("{{ let v: u8 = choose(0..2); {to} = v == 1; }}")
        } else if self.is_wide() {
            format!("{{ let v: {} = choose(0..{n}); {to} = v * {}; }}", self.ty, self.number(1))
        } else {
            format!("{to} = choose(0..{n});")
        }
    }

    /// Gives a local a value through a `&mut`.
    pub fn through(&self, to: &str, value: &str) -> String {
        let last = if self.calls { format!("put(&mut {to}, v);") } else { format!("let r = &mut {to}; *r = v;") };
        format!("{{ let v: {} = {value}; {last} }}", self.ty)
    }

    /// One of the two words where code or a claim reads it.
    pub fn word(&self, w: usize) -> &'static str {
        if self.array { ["w[0]", "w[1]"][w] } else { ["x", "y"][w] }
    }

    /// An operation on one of the two words, which `op` writes with the word's name.
    pub fn access(&self, w: usize, op: impl Fn(&str) -> String) -> String {
        if self.array { format!("at = {w}; {}", op("w[at]")) } else { op(["x", "y"][w]) }
    }

    /// A plain store of a value. The functions have operations of their own.
    pub fn store(&self, w: usize, value: &str) -> String {
        match (self.calls, self.array) {
            (true, true) => format!("keep({w}, {value});"),
            (true, false) => format!("keep_{}({value});", ["x", "y"][w]),
            _ => self.access(w, |word| format!("store {word} = {value};")),
        }
    }

    pub fn load(&self, to: &str, w: usize) -> String {
        match (self.calls, self.array) {
            (true, true) => format!("{to} = seen({w});"),
            (true, false) => format!("{to} = seen_{}();", ["x", "y"][w]),
            _ => self.access(w, |word| format!("{to} = load {word};")),
        }
    }

    /// The ghost where code or a claim reads it.
    pub fn ghost(&self) -> &'static str {
        if self.monitor { "S.g" } else { "g" }
    }

    pub fn tell(&self, value: &str) -> String {
        if self.monitor { format!("announce(Told::G {{ n: {value} }});") } else { format!("g = {value};") }
    }

    /// The locals that every process has.
    pub fn locals(&self) -> String {
        let [a, b] = self.starts().own.map(|n| self.literal(n));
        let at = if self.array { "    let mut at: usize = 0;\n" } else { "" };
        format!("    let mut a: {0} = {a};\n    let mut b: {0} = {b};\n{at}", self.ty)
    }

    /// The words, the ghost and what they need. A `hot` monitor has to leave its second state again.
    pub fn items(&self, hot: bool) -> String {
        let (ty, zero, ghost) = (self.ty, self.number(0), self.literal(self.starts().ghost));
        let [x, y] = self.starts().words.map(|n| self.literal(n));
        let mut out = String::new();
        if self.is_wide() && self.calls {
            writeln!(out, "{}", self.given.item("K", ty, 1u64 << (self.bits - 8))).unwrap();
        }
        if self.array {
            writeln!(out, "shared w: [{ty}; 2] = [{x}; 2];").unwrap();
        } else {
            writeln!(out, "shared x: {ty} = {x};\nshared y: {ty} = {y};").unwrap();
        }
        if self.monitor {
            let (one, two) = (self.number(1), if self.is_bool() { String::new() } else { format!("assert!(n != {}); ", self.number(2)) });
            let hot = if hot { "hot " } else { "" };
            writeln!(out, "#[derive(Clone, Copy)]\nenum Told {{ G {{ n: {ty} }} }}\nmonitor S observes Told {{\n    var g: {ty} = {ghost};").unwrap();
            writeln!(out, "    start state One {{ on Told::G {{ n }} => {{ g = n; if n == {one} {{ goto Two; }} }} }}").unwrap();
            writeln!(out, "    {hot}state Two {{ on Told::G {{ n }} => {{ {two}g = n; if n == {zero} {{ goto One; }} }} }}\n}}").unwrap();
        } else {
            writeln!(out, "aux g: {ty} = {ghost};").unwrap();
        }
        if self.calls {
            writeln!(out, "fn next(v: {ty}) -> {ty} {{ {} }}\nfn same(v: {ty}, n: {ty}) -> bool {{ v == n }}\nfn put(to: &mut {ty}, v: {ty}) {{ *to = v; }}", self.after("v")).unwrap();
            if self.array {
                writeln!(out, "fn keep(at: usize, v: {ty}) {{ store w[at] = v; }}\nfn seen(at: usize) -> {ty} {{ load w[at] }}").unwrap();
            } else {
                for word in ["x", "y"] {
                    writeln!(out, "fn keep_{word}(v: {ty}) {{ store {word} = v; }}\nfn seen_{word}() -> {ty} {{ load {word} }}").unwrap();
                }
            }
        }
        if self.lemma {
            writeln!(out, "lemma settled: {};", self.compare(self.word(0), "==", 1)).unwrap();
        }
        out
    }
}

/// The state of the monitor of [`Look::items`]: whether it is in its second state. `None` where it
/// fails.
#[allow(dead_code)]
pub fn told(second: bool, n: u8) -> Option<bool> {
    match (second, n) {
        (true, 2) => None,
        (true, n) => Some(n != 0),
        (false, n) => Some(n == 1),
    }
}

const WORDS: [&str; 2] = ["x", "y"];
const NAMES: [&str; 2] = ["v", "w"];
const HELPERS: &str = "fn same(w: u8) -> u8 { w }\nfn next(w: u8) -> u8 { w + 1 }\nfn half(w: u8) -> u8 { w / 2 }\nfn low(w: u8) -> u8 { 1 + w % 3 }\nfn drop_low(w: u8) -> u8 { w - w % 2 + 1 }\n";

#[derive(Clone, Debug)]
enum Expr {
    Num(u8),
    Local(usize),
    Bin(char, Box<Expr>, Box<Expr>),
    Call(&'static str, Box<Expr>),
}

#[derive(Clone, Debug)]
enum Source {
    Expr(Expr),
    Load(usize),
    Swap(usize, Expr),
    Fetch(usize, char, u8),
}

type Cond = (usize, &'static str, u8);

/// `slot` tells apart two bindings of one name.
#[derive(Clone, Debug)]
enum Stmt {
    Let(&'static str, usize, Source),
    Assign(&'static str, usize, Source),
    Store(usize, Expr),
    Fetch(usize, char, u8),
    Cas(usize, u8, u8),
    Lock(Vec<Stmt>),
    Block(Vec<Stmt>),
    If(Cond, Vec<Stmt>, Vec<Stmt>),
    Match(usize, u8, Vec<Stmt>, &'static str, usize, Vec<Stmt>),
    For(&'static str, usize, u8, Vec<Stmt>),
    Loop(Vec<Stmt>, Option<Cond>),
}

#[derive(Clone, Debug)]
enum Claim {
    Compare(usize, &'static str, u8),
    Either((usize, &'static str, u8), (usize, &'static str, u8)),
    Both(bool, (usize, &'static str, u8), (usize, &'static str, u8)),
    Words(&'static str),
    View(&'static str, usize, &'static str, u8),
}

#[derive(Clone, Debug)]
pub struct Program {
    init: [u8; 2],
    procs: Vec<(u8, Vec<Stmt>)>,
    /// The name of each slot, and which are bound with `let mut`.
    slots: Vec<&'static str>,
    claim: Claim,
}

struct Maker<'r> {
    rng: &'r mut Rng,
    slots: Vec<&'static str>,
    /// Assigning a plain expression to a local, which only one engine reads.
    assigns: bool,
    /// Few constants and few read-modify-writes: a claim then rests on which
    /// read each stored local came from.
    copies: bool,
}

/// The bindings in scope, innermost last, and whether each may be assigned.
type Scope = Vec<(&'static str, usize, bool)>;

impl Maker<'_> {
    fn slot(&mut self, name: &'static str) -> usize {
        self.slots.push(name);
        self.slots.len() - 1
    }

    fn visible(scope: &Scope) -> Vec<(&'static str, usize, bool)> {
        let mut seen: Scope = Vec::new();
        for bound in scope.iter().rev() {
            if seen.iter().all(|s| s.0 != bound.0) {
                seen.push(*bound);
            }
        }
        seen
    }

    fn expr(&mut self, scope: &Scope, depth: usize) -> Expr {
        let visible = Self::visible(scope);
        if visible.is_empty() || self.rng.chance(if self.copies { 3 } else { 15 }) {
            return Expr::Num(self.rng.pick(&[0, 1, 2, 3, 7, 255]));
        }
        if depth == 0 || self.rng.chance(if self.copies { 60 } else { 35 }) {
            return Expr::Local(visible[self.rng.below(visible.len())].1);
        }
        if self.rng.chance(45) {
            let f = if self.copies && self.rng.chance(70) { "same" } else { self.rng.pick(&["same", "next", "half", "low", "drop_low"]) };
            return Expr::Call(f, Box::new(self.expr(scope, depth - 1)));
        }
        let op = self.rng.pick(&['+', '+', '-', '*', '/', '%']);
        let left = Box::new(self.expr(scope, depth - 1));
        let right = match op {
            '/' | '%' => Expr::Num(self.rng.pick(&[2, 3])),
            _ if self.rng.chance(70) => Expr::Num(self.rng.pick(&[1, 2])),
            _ => self.expr(scope, depth - 1),
        };
        Expr::Bin(op, left, Box::new(right))
    }

    fn source(&mut self, scope: &Scope) -> Source {
        let word = self.rng.below(2);
        match self.rng.below(if self.copies { 7 } else { 10 }) {
            0..=5 => Source::Load(word),
            6 => Source::Swap(word, self.expr(scope, 1)),
            7 => Source::Fetch(word, self.rng.pick(&['+', '-', '&', '|']), self.rng.pick(&[1, 2])),
            _ => Source::Expr(self.expr(scope, 2)),
        }
    }

    fn cond(&mut self, scope: &Scope) -> Option<Cond> {
        let visible = Self::visible(scope);
        (!visible.is_empty()).then(|| {
            let slot = visible[self.rng.below(visible.len())].1;
            (slot, self.rng.pick(&["<", ">", "==", "!="]), self.rng.pick(&[0, 1, 2, 3]))
        })
    }

    fn body(&mut self, scope: &Scope, depth: usize, locked: bool) -> Vec<Stmt> {
        let mut scope = scope.clone();
        (0..1 + self.rng.below(4)).map(|_| self.stmt(&mut scope, depth, locked)).collect()
    }

    fn stmt(&mut self, scope: &mut Scope, depth: usize, locked: bool) -> Stmt {
        let word = self.rng.below(2);
        let kind = self.rng.below(if depth == 0 { 60 } else { 100 });
        match kind {
            0..=17 => {
                let source = self.source(scope);
                let name = self.rng.pick(&NAMES);
                let slot = self.slot(name);
                scope.push((name, slot, true));
                Stmt::Let(name, slot, source)
            }
            18..=27 => {
                let open: Scope = Self::visible(scope).into_iter().filter(|b| b.2).collect();
                if open.is_empty() {
                    return Stmt::Store(word, self.expr(scope, 2));
                }
                let (name, slot, _) = open[self.rng.below(open.len())];
                let source = match self.source(scope) {
                    Source::Expr(_) if !self.assigns => Source::Load(word),
                    source => source,
                };
                Stmt::Assign(name, slot, source)
            }
            28..=49 => Stmt::Store(word, self.expr(scope, 2)),
            50..=59 if self.copies => Stmt::Store(word, self.expr(scope, 1)),
            50..=55 => Stmt::Fetch(word, self.rng.pick(&['+', '-', '&', '|']), self.rng.pick(&[1, 2])),
            56..=59 => Stmt::Cas(word, self.rng.pick(&[0, 1, 2]), self.rng.pick(&[1, 2, 3])),
            60..=75 if !locked => Stmt::Lock(self.body(scope, depth - 1, true)),
            60..=79 => Stmt::Block(self.body(scope, depth - 1, locked)),
            80..=86 => match self.cond(scope) {
                Some(cond) => {
                    let then = self.body(scope, depth - 1, locked);
                    let otherwise = if self.rng.chance(60) { self.body(scope, depth - 1, locked) } else { Vec::new() };
                    Stmt::If(cond, then, otherwise)
                }
                None => Stmt::Store(word, self.expr(scope, 2)),
            },
            87..=90 => {
                let visible = Self::visible(scope);
                if visible.is_empty() {
                    return Stmt::Cas(word, 1, 2);
                }
                let on = visible[self.rng.below(visible.len())].1;
                let first = self.body(scope, depth - 1, locked);
                let name = self.rng.pick(&NAMES);
                let slot = self.slot(name);
                scope.push((name, slot, false));
                let rest = self.body(scope, depth - 1, locked);
                scope.pop();
                Stmt::Match(on, self.rng.pick(&[0, 1, 2]), first, name, slot, rest)
            }
            91..=95 => {
                let name = self.rng.pick(&NAMES);
                let slot = self.slot(name);
                scope.push((name, slot, false));
                let body = self.body(scope, depth - 1, locked);
                scope.pop();
                Stmt::For(name, slot, 2, body)
            }
            _ => {
                let cond = self.cond(scope);
                Stmt::Loop(self.body(scope, depth - 1, locked), cond)
            }
        }
    }
}

/// A flat instruction of one process.
enum Code {
    Set(usize, Source),
    Store(usize, Expr),
    Fetch(usize, char, u8),
    Cas(usize, u8, u8),
    Lock,
    Unlock,
    Jump(usize),
    Unless(Cond, usize),
}

fn compile(stmts: &[Stmt], code: &mut Vec<Code>) {
    let skip = |code: &mut Vec<Code>| {
        code.push(Code::Jump(0));
        code.len() - 1
    };
    for stmt in stmts {
        match stmt {
            Stmt::Let(_, slot, source) | Stmt::Assign(_, slot, source) => code.push(Code::Set(*slot, source.clone())),
            Stmt::Store(word, value) => code.push(Code::Store(*word, value.clone())),
            Stmt::Fetch(word, op, by) => code.push(Code::Fetch(*word, *op, *by)),
            Stmt::Cas(word, old, new) => code.push(Code::Cas(*word, *old, *new)),
            Stmt::Block(body) => compile(body, code),
            Stmt::Lock(body) => {
                code.push(Code::Lock);
                compile(body, code);
                code.push(Code::Unlock);
            }
            Stmt::If(cond, then, otherwise) => {
                let test = skip(code);
                compile(then, code);
                let end = skip(code);
                code[test] = Code::Unless(*cond, code.len());
                compile(otherwise, code);
                code[end] = Code::Jump(code.len());
            }
            Stmt::Match(on, value, first, _, slot, rest) => {
                let test = skip(code);
                compile(first, code);
                let end = skip(code);
                code[test] = Code::Unless((*on, "==", *value), code.len());
                code.push(Code::Set(*slot, Source::Expr(Expr::Local(*on))));
                compile(rest, code);
                code[end] = Code::Jump(code.len());
            }
            Stmt::For(_, slot, end, body) => {
                for n in 0..*end {
                    code.push(Code::Set(*slot, Source::Expr(Expr::Num(n))));
                    compile(body, code);
                }
            }
            Stmt::Loop(body, cond) => {
                let top = code.len();
                compile(body, code);
                match cond {
                    Some((slot, op, n)) => {
                        code.push(Code::Unless((*slot, op, *n), top));
                    }
                    None => code.push(Code::Jump(top)),
                }
            }
        }
    }
}

fn holds(a: u8, op: &str, b: u8) -> bool {
    match op {
        "<" => a < b,
        ">" => a > b,
        "<=" => a <= b,
        ">=" => a >= b,
        "==" => a == b,
        _ => a != b,
    }
}

fn arith(op: char, a: u8, b: u8, wraps: bool) -> Option<u8> {
    let exact = match op {
        '+' => a.checked_add(b),
        '-' => a.checked_sub(b),
        '*' => a.checked_mul(b),
        '/' => return a.checked_div(b),
        '%' => return a.checked_rem(b),
        '&' => return Some(a & b),
        _ => return Some(a | b),
    };
    exact.or_else(|| {
        wraps.then(|| match op {
            '+' => a.wrapping_add(b),
            '-' => a.wrapping_sub(b),
            _ => a.wrapping_mul(b),
        })
    })
}

fn call(name: &str, a: u8, wraps: bool) -> Option<u8> {
    match name {
        "same" => Some(a),
        "next" => arith('+', a, 1, wraps),
        "half" => Some(a / 2),
        "low" => Some(1 + a % 3),
        _ => arith('+', a - a % 2, 1, wraps),
    }
}

fn value(e: &Expr, locals: &[u8], wraps: bool) -> Option<u8> {
    match e {
        Expr::Num(n) => Some(*n),
        Expr::Local(slot) => Some(locals[*slot]),
        Expr::Bin(op, a, b) => arith(*op, value(a, locals, wraps)?, value(b, locals, wraps)?, wraps),
        Expr::Call(f, a) => call(f, value(a, locals, wraps)?, wraps),
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    words: [u8; 2],
    holder: Option<usize>,
    procs: Vec<(usize, Vec<u8>)>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The claim is false in some state.
    Broken,
    /// Every state was visited. `stopped` says that some process overflowed.
    Holds { stopped: bool },
    /// The claim held in every state visited before the limit.
    Unfinished,
}

impl Claim {
    fn random(rng: &mut Rng, init: [u8; 2], copies: bool) -> Self {
        let mut atom = || {
            let word = rng.below(2);
            if copies && rng.chance(60) {
                return (word, rng.pick(&["==", "<=", ">="]), init[word]);
            }
            (word, rng.pick(&["<=", "<=", ">=", "==", "!=", "<"]), rng.pick(&[0, 1, 2, 3, 4, 100]))
        };
        let (a, b) = (atom(), atom());
        match rng.below(10) {
            0..=3 => Claim::Compare(a.0, a.1, a.2),
            4 => Claim::Either(a, (a.0, b.1, b.2)),
            5 => Claim::Both(rng.chance(50), a, (1 - a.0, b.1, b.2)),
            6 | 7 => Claim::Words(rng.pick(&["<=", ">=", "==", "!="])),
            _ => Claim::View(rng.pick(&["half", "low"]), a.0, a.1, a.2),
        }
    }

    fn text(&self) -> String {
        let atom = |(w, op, n): &(usize, &str, u8)| format!("{} {op} {n}", WORDS[*w]);
        match self {
            Claim::Compare(w, op, n) => atom(&(*w, op, *n)),
            Claim::Either(a, b) => format!("{} || {}", atom(a), atom(b)),
            Claim::Both(false, a, b) => format!("{} && {}", atom(a), atom(b)),
            Claim::Both(true, a, b) => format!("!({} && {})", atom(a), atom(b)),
            Claim::Words(op) => format!("x {op} y"),
            Claim::View(f, w, op, n) => format!("{f}({}) {op} {n}", WORDS[*w]),
        }
    }
}

impl Program {
    pub fn random(rng: &mut Rng, assigns: bool) -> Self {
        let init = [rng.pick(&[0, 1, 2]), rng.pick(&[0, 1, 3])];
        let copies = rng.chance(50);
        let mut maker = Maker { rng, slots: Vec::new(), assigns, copies };
        let mut procs = Vec::new();
        for _ in 0..1 + maker.rng.below(2) {
            let depth = 1 + maker.rng.below(2);
            let body = if copies {
                vec![Stmt::Lock(maker.body(&Vec::new(), depth, true))]
            } else {
                maker.body(&Vec::new(), depth, false)
            };
            procs.push((1 + maker.rng.below(2) as u8, body));
        }
        let slots = maker.slots;
        let claim = Claim::random(rng, init, copies);
        Program { init, procs, slots, claim }
    }

    fn claimed(&self, words: [u8; 2]) -> bool {
        let atom = |(w, op, n): (usize, &str, u8)| holds(words[w], op, n);
        match &self.claim {
            Claim::Compare(w, op, n) => atom((*w, op, *n)),
            Claim::Either(a, b) => atom(*a) || atom(*b),
            Claim::Both(negated, a, b) => (atom(*a) && atom(*b)) != *negated,
            Claim::Words(op) => holds(words[0], op, words[1]),
            Claim::View(f, w, op, n) => call(f, words[*w], true).is_some_and(|v| holds(v, op, *n)),
        }
    }

    /// The same program with other claims, each with its text.
    #[allow(dead_code)]
    pub fn claiming(&self, rng: &mut Rng, count: usize) -> Vec<(String, Program)> {
        let one = |_| {
            let claim = Claim::random(rng, self.init, false);
            (claim.text(), Program { claim, ..self.clone() })
        };
        (0..count).map(one).collect()
    }

    /// Whether the claim is true at the start, without which no proof exists.
    pub fn starts_true(&self) -> bool {
        self.claimed(self.init)
    }

    /// Runs every interleaving. An overflow wraps, or ends its process as the
    /// checker's panic does.
    pub fn run(&self, wraps: bool, limit: usize) -> Outcome {
        let codes: Vec<Vec<Code>> = self
            .procs
            .iter()
            .flat_map(|(count, body)| {
                (0..*count).map(|_| {
                    let mut code = Vec::new();
                    compile(body, &mut code);
                    code
                })
            })
            .collect();
        let first = State {
            words: self.init,
            holder: None,
            procs: codes.iter().map(|_| (0, vec![0; self.slots.len()])).collect(),
        };
        let mut seen = HashSet::from([first.clone()]);
        let mut open = vec![first];
        let mut stopped = false;
        while let Some(state) = open.pop() {
            if !self.claimed(state.words) {
                return Outcome::Broken;
            }
            if seen.len() > limit {
                return Outcome::Unfinished;
            }
            for (me, code) in codes.iter().enumerate() {
                let Some(step) = code.get(state.procs[me].0) else { continue };
                let mut next = state.clone();
                let (pc, locals) = &mut next.procs[me];
                *pc += 1;
                let words = &mut next.words;
                let done = match step {
                    Code::Set(slot, source) => match source {
                        Source::Expr(e) => value(e, locals, wraps).map(|v| locals[*slot] = v),
                        Source::Load(word) => {
                            locals[*slot] = words[*word];
                            Some(())
                        }
                        Source::Swap(word, e) => {
                            value(e, locals, wraps).map(|v| locals[*slot] = std::mem::replace(&mut words[*word], v))
                        }
                        Source::Fetch(word, op, by) => arith(*op, words[*word], *by, wraps)
                            .map(|v| locals[*slot] = std::mem::replace(&mut words[*word], v)),
                    },
                    Code::Store(word, e) => value(e, locals, wraps).map(|v| words[*word] = v),
                    Code::Fetch(word, op, by) => arith(*op, words[*word], *by, wraps).map(|v| words[*word] = v),
                    Code::Cas(word, old, new) => {
                        if words[*word] == *old {
                            words[*word] = *new;
                        }
                        Some(())
                    }
                    Code::Lock if next.holder.is_some() => continue,
                    Code::Lock => {
                        next.holder = Some(me);
                        Some(())
                    }
                    Code::Unlock => {
                        next.holder = None;
                        Some(())
                    }
                    Code::Jump(to) => {
                        *pc = *to;
                        Some(())
                    }
                    Code::Unless((slot, op, n), to) => {
                        if !holds(locals[*slot], op, *n) {
                            *pc = *to;
                        }
                        Some(())
                    }
                };
                if done.is_none() {
                    stopped = true;
                } else if seen.insert(next.clone()) {
                    open.push(next);
                }
            }
        }
        Outcome::Holds { stopped }
    }

    fn expr(&self, e: &Expr) -> String {
        match e {
            Expr::Num(n) => n.to_string(),
            Expr::Local(slot) => self.slots[*slot].to_owned(),
            Expr::Bin(op, a, b) => {
                let side = |e: &Expr, right: bool| match e {
                    Expr::Bin(inner, ..) if right || (matches!(op, '*' | '/' | '%') && matches!(inner, '+' | '-')) => {
                        format!("({})", self.expr(e))
                    }
                    _ => self.expr(e),
                };
                format!("{} {op} {}", side(a, false), side(b, true))
            }
            Expr::Call(f, a) => format!("{f}({})", self.expr(a)),
        }
    }

    fn source_text(&self, source: &Source) -> String {
        match source {
            Source::Expr(e) => self.expr(e),
            Source::Load(word) => format!("load {}", WORDS[*word]),
            Source::Swap(word, e) => format!("swap {} = {}", WORDS[*word], self.expr(e)),
            Source::Fetch(word, op, by) => format!("fetch {} {op}= {by}", WORDS[*word]),
        }
    }

    fn stmts(&self, stmts: &[Stmt], pad: usize, out: &mut String) {
        let gap = "    ".repeat(pad);
        let test = |(slot, op, n): &Cond| format!("{} {op} {n}", self.slots[*slot]);
        for stmt in stmts {
            out.push_str(&gap);
            match stmt {
                Stmt::Let(name, _, source) => writeln!(out, "let mut {name}: u8 = {};", self.source_text(source)).unwrap(),
                Stmt::Assign(name, _, source) => writeln!(out, "{name} = {};", self.source_text(source)).unwrap(),
                Stmt::Store(word, e) => writeln!(out, "store {} = {};", WORDS[*word], self.expr(e)).unwrap(),
                Stmt::Fetch(word, op, by) => writeln!(out, "fetch {} {op}= {by};", WORDS[*word]).unwrap(),
                Stmt::Cas(word, old, new) => writeln!(out, "cas {}: {old} => {new};", WORDS[*word]).unwrap(),
                Stmt::Lock(body) => self.nest("lock g = m", body, pad, out),
                Stmt::Block(body) => self.nest("", body, pad, out),
                Stmt::If(cond, then, otherwise) => {
                    self.nest(&format!("if {}", test(cond)), then, pad, out);
                    if !otherwise.is_empty() {
                        out.push_str(&gap);
                        self.nest("else", otherwise, pad, out);
                    }
                }
                Stmt::Match(on, n, first, name, _, rest) => {
                    writeln!(out, "match {} {{", self.slots[*on]).unwrap();
                    self.nest(&format!("{n} =>"), first, pad, out);
                    self.nest(&format!("{name} =>"), rest, pad, out);
                    writeln!(out, "{gap}}}").unwrap();
                }
                Stmt::For(name, _, end, body) => self.nest(&format!("for {name} in 0..{end}u8"), body, pad, out),
                Stmt::Loop(body, cond) => {
                    out.push_str("loop {\n");
                    self.stmts(body, pad + 1, out);
                    if let Some(cond) = cond {
                        writeln!(out, "{gap}    if {} {{ break; }}", test(cond)).unwrap();
                    }
                    writeln!(out, "{gap}}}").unwrap();
                }
            }
        }
    }

    fn nest(&self, head: &str, body: &[Stmt], pad: usize, out: &mut String) {
        writeln!(out, "{head} {{").unwrap();
        self.stmts(body, pad + 1, out);
        writeln!(out, "{}}}", "    ".repeat(pad)).unwrap();
    }

    pub fn source(&self) -> String {
        let mut out = format!(
            "shared m: Mutex<u8> = Mutex::new(0);\nshared x: u8 = {};\nshared y: u8 = {};\n{HELPERS}",
            self.init[0], self.init[1]
        );
        for (n, (count, body)) in self.procs.iter().enumerate() {
            let many = if *count > 1 { format!("[i in 0..{count}]") } else { String::new() };
            writeln!(out, "proc p{n}{many} {{").unwrap();
            self.stmts(body, 1, &mut out);
            out.push_str("}\n");
        }
        writeln!(out, "invariant claim: {};", self.claim.text()).unwrap();
        out
    }
}
