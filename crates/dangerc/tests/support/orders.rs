//! Random programs of plain operations on two words, each with its own exhaustive run. Some use
//! acquire and release alone, or relaxed operations beside them, and their run has every order of
//! writes and every old value that those allow. The others are sequentially consistent. They ask for
//! liveness under each kind of fairness, or refine a `spec`.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write;

use super::programs::Rng;

const WORDS: [&str; 2] = ["x", "y"];
const LOCALS: [&str; 2] = ["a", "b"];
/// How many claims a program picks from.
const CANDIDATES: usize = 24;
/// The same for programs with old values, of which few claims tell.
const WEAK_CANDIDATES: usize = 200;

#[derive(Clone, Copy, Debug)]
enum Name {
    Own(usize),
    Of(usize, usize),
    Word(usize),
    Ghost,
}

#[derive(Clone, Copy, Debug)]
struct Cond(Name, &'static str, u8);

#[derive(Clone, Copy, Debug)]
enum Expr {
    Num(u8),
    Own(usize),
    Next(usize),
    /// What a word or the ghost holds now, which only `aux` code reads.
    Now(Name),
}

#[derive(Clone, Copy, Debug)]
enum Update {
    Swap(Expr),
    Fetch(char, u8),
}

/// How weak the operations of a program are.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Strength {
    SeqCst,
    /// Every read acquires and every write releases.
    Ordered,
    /// Each operation is any of `@relaxed`, `@acquire`, `@release` and `@acqrel` that it can be.
    Relaxed,
}

/// Whether an operation acquires what it reads, and releases what it writes.
#[derive(Clone, Copy, Debug)]
struct Order {
    acquires: bool,
    releases: bool,
}

const BOTH: Order = Order { acquires: true, releases: true };

impl Order {
    fn word(self) -> &'static str {
        match (self.acquires, self.releases) {
            (true, true) => "@acqrel",
            (true, false) => "@acquire",
            (false, true) => "@release",
            (false, false) => "@relaxed",
        }
    }
}

#[derive(Clone, Debug)]
enum Stmt {
    Set(usize, Expr),
    Choose(usize, u8),
    Aux(Expr),
    AuxAssert(Cond),
    Assert(Cond),
    Label,
    Load(usize, usize, Order),
    Until(usize, usize, u8, Order),
    Store(usize, Expr, Order),
    Update(usize, usize, Update, Order),
    /// The last says whether it acquires when it fails.
    Cas(usize, u8, u8, Order, bool),
    If(Cond, Vec<Stmt>, Vec<Stmt>),
    Loop(Vec<Stmt>, Option<Cond>),
}

#[derive(Clone, Copy, Debug)]
enum Code {
    Start,
    Label,
    Load(usize, usize, Order),
    Until(usize, usize, u8, Order),
    Store(usize, Expr, Order),
    Update(usize, usize, Update, Order),
    /// The last says whether it acquires when it fails.
    Cas(usize, u8, u8, Order, bool),
    Set(usize, Expr),
    Choose(usize, u8),
    Aux(Expr),
    AuxAssert(Cond),
    Assert(Cond),
    Unless(Cond, usize),
    Jump(usize),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Fair {
    Weak,
    Strong,
    Not,
}

#[derive(Clone, Copy, Debug)]
enum Atom {
    Is(Cond),
    Done(usize),
}

type Any = Vec<Atom>;

/// `action NAME() when v OP n { v = m; }`, or with a parameter below three in place of `m`.
#[derive(Clone, Copy, Debug)]
struct Action(&'static str, u8, Option<u8>);

#[derive(Clone, Debug)]
enum Claim {
    Always(Any),
    LeadsTo(Any, Any),
    AlwaysEventually(Any),
    Eventually(Any),
    EventuallyAlways(Any),
    Refines(Vec<Action>, Name),
}

#[derive(Clone, Debug)]
pub struct Program {
    procs: Vec<(Vec<Stmt>, Fair)>,
    strength: Strength,
    claim: Claim,
}

/// A write that a word has had: its value, how far each word was seen by whoever acquires it, and
/// whether an update took the write before it, which nothing may then come between.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Written {
    value: u8,
    seen: [usize; 2],
    follows: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct State {
    at: Vec<usize>,
    own: Vec<[u8; 2]>,
    /// The oldest write to each word that each process may still read.
    seen: Vec<[usize; 2]>,
    words: [Vec<Written>; 2],
    ghost: u8,
    /// What `aux` code has seen, where it wrongly passes that on.
    passed_on: Option<[usize; 2]>,
}

/// Every state, and the steps out of it, each with the process that takes it.
struct Graph {
    states: Vec<State>,
    steps: Vec<Vec<(usize, usize)>>,
    panics: bool,
    deadlocks: bool,
}

fn compare(v: u8, op: &str, n: u8) -> bool {
    match op {
        "==" => v == n,
        "!=" => v != n,
        _ => v <= n,
    }
}

impl State {
    fn read(&self, me: usize, name: Name) -> u8 {
        match name {
            Name::Own(k) => self.own[me][k],
            Name::Of(p, k) => self.own[p][k],
            Name::Word(w) => self.words[w].last().unwrap().value,
            Name::Ghost => self.ghost,
        }
    }

    fn holds(&self, me: usize, Cond(name, op, n): Cond) -> bool {
        compare(self.read(me, name), op, n)
    }

    fn value(&self, me: usize, e: Expr) -> u8 {
        match e {
            Expr::Num(n) => n,
            Expr::Own(k) => self.own[me][k],
            Expr::Next(k) => (self.own[me][k] + 1) % 3,
            Expr::Now(name) => self.read(me, name),
        }
    }

    fn acquire(&mut self, me: usize, w: usize, at: usize) {
        let there = self.words[w][at].seen;
        for (mine, theirs) in self.seen[me].iter_mut().zip(there) {
            *mine = theirs.max(*mine);
        }
    }

    /// Puts a write after the one at `at`.
    fn put(&mut self, me: usize, w: usize, at: usize, value: u8, follows: bool, releases: bool) {
        for seen in self.seen.iter_mut().chain(&mut self.passed_on).chain(self.words.iter_mut().flatten().map(|m| &mut m.seen)) {
            seen[w] += usize::from(seen[w] > at);
        }
        self.seen[me][w] = at + 1;
        let mut seen = if releases { self.seen[me] } else { [0; 2] };
        if follows {
            for (one, before) in seen.iter_mut().zip(self.words[w][at].seen) {
                *one = before.max(*one);
            }
        }
        seen[w] = at + 1;
        self.words[w].insert(at + 1, Written { value, seen, follows });
    }

    /// Drops every write that nobody can read or write behind any more.
    fn forget(&mut self, weak: bool) {
        for w in 0..2 {
            let oldest = if weak { self.seen.iter().map(|s| s[w]).min().unwrap() } else { self.words[w].len() - 1 };
            self.words[w].drain(..oldest);
            for seen in self.seen.iter_mut().chain(&mut self.passed_on).chain(self.words.iter_mut().flatten().map(|m| &mut m.seen)) {
                seen[w] = seen[w].saturating_sub(oldest);
            }
            self.words[w][0].follows = false;
        }
    }

    /// Every state right after the one operation at the start of the process's step. Sets `panics` if
    /// it can overflow.
    fn act(&self, me: usize, code: &[Code], weak: bool, panics: &mut bool) -> Vec<State> {
        let Some(first) = code.get(self.at[me]) else { return Vec::new() };
        let mut out = Vec::new();
        let mut next = self.clone();
        next.at[me] += 1;
        let from = |w: usize| if weak { self.seen[me][w]..self.words[w].len() } else { self.words[w].len() - 1..self.words[w].len() };
        let is_free = |w: usize, at: usize| self.words[w].get(at + 1).is_none_or(|m| !m.follows);
        let mut read = |w: usize, k: Option<usize>, order: Order, fits: &dyn Fn(u8) -> bool, update: &mut dyn FnMut(u8) -> Option<u8>| {
            for at in from(w) {
                let value = self.words[w][at].value;
                let written = update(value);
                if !fits(value) || written.is_some() && !is_free(w, at) {
                    continue;
                }
                let mut one = next.clone();
                one.seen[me][w] = one.seen[me][w].max(at);
                if order.acquires {
                    one.acquire(me, w, at);
                }
                if let Some(new) = written {
                    one.put(me, w, at, new, true, order.releases);
                }
                if let Some(k) = k {
                    one.own[me][k] = value;
                }
                out.push(one);
            }
        };
        match *first {
            Code::Load(k, w, order) => read(w, Some(k), order, &|_| true, &mut |_| None),
            Code::Until(k, w, n, order) => {
                read(w, Some(k), order, &|v| v == n, &mut |_| None);
                let last = self.words[w].len() - 1;
                if weak && self.seen[me][w] < last && self.words[w][last].value != n {
                    let mut still = self.clone();
                    still.seen[me][w] = last;
                    if order.acquires {
                        still.acquire(me, w, last);
                    }
                    out.push(still);
                }
            }
            Code::Update(k, w, Update::Swap(e), order) => read(w, Some(k), order, &|_| true, &mut |_| Some(self.value(me, e))),
            Code::Update(k, w, Update::Fetch(op, n), order) => {
                let updated = |v: u8| match op {
                    '&' => Some(v & n),
                    '|' => Some(v | n),
                    '^' => Some(v ^ n),
                    '+' => v.checked_add(n),
                    _ => v.checked_sub(n),
                };
                *panics |= from(w).any(|at| is_free(w, at) && updated(self.words[w][at].value).is_none());
                read(w, Some(k), order, &|v| updated(v).is_some(), &mut |v| updated(v));
            }
            Code::Cas(w, old, new, order, acquires) => {
                read(w, None, order, &|v| v == old, &mut |_| Some(new));
                read(w, None, Order { acquires, releases: false }, &|v| v != old, &mut |_| None);
            }
            Code::Store(w, e, order) => {
                for at in from(w).filter(|at| is_free(w, *at)) {
                    let mut one = next.clone();
                    one.put(me, w, at, self.value(me, e), false, order.releases);
                    out.push(one);
                }
            }
            _ => out.push(next),
        }
        out
    }

    /// Runs up to the next step, once for each value of each choice. Returns whether no assertion failed.
    fn go_on(mut self, me: usize, code: &[Code], ends: &mut Vec<State>) -> bool {
        while let Some(next) = code.get(self.at[me]) {
            self.at[me] += 1;
            if let (Code::Aux(_) | Code::AuxAssert(_), Some(passed)) = (next, &mut self.passed_on) {
                for (mine, theirs) in self.seen[me].iter_mut().zip(passed) {
                    *mine = (*mine).max(*theirs);
                    *theirs = *mine;
                }
            }
            match *next {
                Code::Set(k, e) => self.own[me][k] = self.value(me, e),
                Code::Choose(k, n) => {
                    let one = |value| {
                        let mut one = self.clone();
                        one.own[me][k] = value;
                        one
                    };
                    let mut fine = true;
                    for value in 0..n {
                        fine &= one(value).go_on(me, code, ends);
                    }
                    return fine;
                }
                Code::Aux(e) => self.ghost = self.value(me, e),
                Code::Assert(c) | Code::AuxAssert(c) if !self.holds(me, c) => return false,
                Code::Unless(c, to) if !self.holds(me, c) => self.at[me] = to,
                Code::Jump(to) => self.at[me] = to,
                Code::Assert(_) | Code::AuxAssert(_) | Code::Unless(..) => {}
                _ => {
                    self.at[me] -= 1;
                    break;
                }
            }
        }
        ends.push(self);
        true
    }
}

fn compile(stmts: &[Stmt], code: &mut Vec<Code>) {
    for s in stmts {
        match s {
            Stmt::Set(k, e) => code.push(Code::Set(*k, *e)),
            Stmt::Choose(k, n) => code.push(Code::Choose(*k, *n)),
            Stmt::Aux(e) => code.push(Code::Aux(*e)),
            Stmt::AuxAssert(c) => code.push(Code::AuxAssert(*c)),
            Stmt::Assert(c) => code.push(Code::Assert(*c)),
            Stmt::Label => code.push(Code::Label),
            Stmt::Load(k, w, order) => code.push(Code::Load(*k, *w, *order)),
            Stmt::Until(k, w, n, order) => code.push(Code::Until(*k, *w, *n, *order)),
            Stmt::Store(w, e, order) => code.push(Code::Store(*w, *e, *order)),
            Stmt::Update(k, w, u, order) => code.push(Code::Update(*k, *w, *u, *order)),
            Stmt::Cas(w, old, new, order, acquires) => code.push(Code::Cas(*w, *old, *new, *order, *acquires)),
            Stmt::If(c, then, otherwise) => {
                let test = code.len();
                code.push(Code::Jump(0));
                compile(then, code);
                let end = code.len();
                code.push(Code::Jump(0));
                code[test] = Code::Unless(*c, code.len());
                compile(otherwise, code);
                code[end] = Code::Jump(code.len());
            }
            Stmt::Loop(body, leave) => {
                let start = code.len();
                compile(body, code);
                code.push(leave.map_or(Code::Jump(start), |c| Code::Unless(c, start)));
            }
        }
    }
}

struct Maker<'r> {
    rng: &'r mut Rng,
    strength: Strength,
}

impl Maker<'_> {
    fn number(&mut self) -> u8 {
        self.rng.below(3) as u8
    }

    fn expr(&mut self) -> Expr {
        match self.rng.below(6) {
            0..=3 => Expr::Num(self.number()),
            4 => Expr::Own(self.rng.below(2)),
            _ => Expr::Next(self.rng.below(2)),
        }
    }

    fn cond(&mut self, name: Name) -> Cond {
        Cond(name, self.rng.pick(&["==", "!=", "<=", "=="]), self.number())
    }

    fn now(&mut self) -> Name {
        if self.rng.chance(80) { Name::Word(self.rng.below(2)) } else { Name::Ghost }
    }

    fn own(&mut self) -> Name {
        Name::Own(self.rng.below(2))
    }

    fn order(&mut self, reads: bool, writes: bool) -> Order {
        if self.strength != Strength::Relaxed {
            return BOTH;
        }
        Order { acquires: reads && self.rng.chance(50), releases: writes && self.rng.chance(50) }
    }

    fn operation(&mut self) -> Stmt {
        let (k, w) = (self.rng.below(2), self.rng.below(2));
        match self.rng.below(20) {
            0..=6 => Stmt::Load(k, w, self.order(true, false)),
            7..=13 => Stmt::Store(w, self.expr(), self.order(false, true)),
            14 => Stmt::Until(k, w, self.number(), self.order(true, false)),
            15 | 16 => Stmt::Update(k, w, Update::Fetch(self.rng.pick(&['&', '|', '^', '+', '-']), 1 + self.rng.below(3) as u8), self.order(true, true)),
            17 => Stmt::Update(k, w, Update::Swap(self.expr()), self.order(true, true)),
            _ => Stmt::Cas(w, self.number(), self.number(), self.order(true, true), self.order(true, false).acquires),
        }
    }

    fn body(&mut self, depth: usize, most: usize) -> Vec<Stmt> {
        (0..1 + self.rng.below(most)).map(|_| self.stmt(depth)).collect()
    }

    fn stmt(&mut self, depth: usize) -> Stmt {
        match self.rng.below(100) {
            0..=6 => Stmt::Set(self.rng.below(2), self.expr()),
            7..=10 => Stmt::Choose(self.rng.below(2), 2 + self.rng.below(2) as u8),
            11..=14 => Stmt::Aux(self.expr()),
            15..=17 => Stmt::Aux(Expr::Now(self.now())),
            18 => {
                let now = self.now();
                Stmt::AuxAssert(self.cond(now))
            }
            19..=20 => {
                let own = self.own();
                Stmt::Assert(self.cond(own))
            }
            21..=22 => Stmt::Label,
            23..=32 if depth > 0 => {
                let own = self.own();
                let otherwise = if self.rng.chance(40) { self.body(depth - 1, 2) } else { Vec::new() };
                Stmt::If(self.cond(own), self.body(depth - 1, 2), otherwise)
            }
            33..=46 if self.strength != Strength::SeqCst => Stmt::Aux(Expr::Now(self.now())),
            33..=54 if depth > 1 && self.strength == Strength::SeqCst => {
                let mut body = vec![self.operation()];
                body.extend(self.body(depth - 1, 2));
                let own = self.own();
                Stmt::Loop(body, self.rng.chance(60).then(|| self.cond(own)))
            }
            _ => self.operation(),
        }
    }

    fn any(&mut self, procs: usize, most: usize) -> Any {
        (0..1 + self.rng.below(most))
            .map(|_| match self.rng.below(10) {
                0..=4 => {
                    let of = Name::Of(self.rng.below(procs), self.rng.below(2));
                    Atom::Is(self.cond(of))
                }
                5 | 6 => {
                    let word = Name::Word(self.rng.below(2));
                    Atom::Is(self.cond(word))
                }
                7 | 8 => Atom::Is(self.cond(Name::Ghost)),
                _ => Atom::Done(self.rng.below(procs)),
            })
            .collect()
    }

    fn claim(&mut self, procs: usize) -> Claim {
        if self.strength != Strength::SeqCst {
            return Claim::Always(self.any(procs, 4));
        }
        match self.rng.below(10) {
            0 => Claim::Always(self.any(procs, 3)),
            1..=3 => Claim::LeadsTo(self.any(procs, 1), self.any(procs, 2)),
            4 | 5 => Claim::AlwaysEventually(self.any(procs, 2)),
            6 => Claim::Eventually(self.any(procs, 2)),
            7 => Claim::EventuallyAlways(self.any(procs, 2)),
            _ => {
                let actions = (0..1 + self.rng.below(3)).map(|_| Action(self.rng.pick(&["==", "!=", "<="]), self.number(), self.rng.chance(70).then(|| self.number()))).collect();
                let to = if self.rng.chance(75) { Name::Word(self.rng.below(2)) } else { Name::Ghost };
                Claim::Refines(actions, to)
            }
        }
    }
}

impl Program {
    /// A program of which some claim is not settled by the first state alone, if a run ends within
    /// `most` states. Where it can, it takes a claim that only an old value, or only a process that
    /// need not move, breaks. Of those with old values, it prefers one that holds if `aux` code passes
    /// on what a process has seen.
    #[allow(dead_code)]
    pub fn random(rng: &mut Rng, most: usize) -> Option<(Self, bool)> {
        let strength = if rng.chance(40) { Strength::Ordered } else { Strength::SeqCst };
        Self::of(strength, rng, most)
    }

    pub fn of(strength: Strength, rng: &mut Rng, most: usize) -> Option<(Self, bool)> {
        let weak = strength != Strength::SeqCst;
        let procs = 2 + usize::from(rng.chance(if weak { 35 } else { 20 }));
        let mut maker = Maker { rng, strength };
        let mut program = Program { procs: Vec::new(), strength, claim: Claim::Always(vec![]) };
        for _ in 0..procs {
            let body = maker.body(2, if procs == 3 { 3 } else { 4 });
            let fair = if weak { Fair::Weak } else { maker.rng.pick(&[Fair::Weak, Fair::Weak, Fair::Weak, Fair::Strong, Fair::Not]) };
            program.procs.push((body, fair));
        }
        if strength == Strength::Relaxed && maker.rng.chance(50) {
            program.hand_over(&mut maker);
        } else if weak && maker.rng.chance(60) {
            program.look_back(&mut maker);
        }
        let graph = program.graph(weak, false, most)?;
        if graph.panics || graph.deadlocks {
            program.claim = maker.claim(procs);
            return (!program.is_vacuous(&graph)).then_some((program, true));
        }
        let plain = match strength {
            Strength::SeqCst => None,
            Strength::Relaxed => program.ordered().graph(true, false, most),
            Strength::Ordered => program.graph(false, false, most),
        };
        let passing = if weak { program.graph(true, true, most) } else { None };
        let narrow = maker.rng.chance(60);
        let mut found: [Option<Claim>; 4] = [None, None, None, None];
        for _ in 0..if weak { WEAK_CANDIDATES } else { CANDIDATES } {
            program.claim = maker.claim(procs);
            if program.is_vacuous(&graph) {
                continue;
            }
            let fails = program.fails(&graph, |p| program.procs[p].1);
            let close = match &plain {
                Some(plain) => fails && !program.fails(plain, |_| Fair::Weak),
                None => fails != program.fails(&graph, |_| if fails { Fair::Strong } else { Fair::Not }),
            };
            let by_aux = fails && passing.as_ref().is_some_and(|passing| !program.fails(passing, |_| Fair::Weak));
            found[if by_aux { 0 } else if close { 1 } else { 2 + usize::from(!fails) }].get_or_insert(program.claim.clone());
        }
        let [by_aux, close, broken, held] = found;
        let [first, second] = if strength == Strength::Relaxed { [close, by_aux] } else { [by_aux, close] };
        let order = if narrow { [first, second, broken, held] } else { [held, first, second, broken] };
        program.claim = order.into_iter().flatten().next()?;
        let fails = program.fails(&graph, |p| program.procs[p].1);
        Some((program, fails))
    }

    /// Has one process write a word, and another see that in `aux` code before it loads the word,
    /// which may still give it the old value.
    fn look_back(&mut self, maker: &mut Maker<'_>) {
        let (w, n) = (maker.rng.below(2), 1 + maker.rng.below(2) as u8);
        let writer = maker.rng.below(self.procs.len());
        let reader = (writer + 1 + maker.rng.below(self.procs.len() - 1)) % self.procs.len();
        let mut write = vec![Stmt::Store(w, Expr::Num(n), maker.order(false, true))];
        if maker.rng.chance(70) {
            write.push(Stmt::Aux(if maker.rng.chance(50) { Expr::Num(n) } else { Expr::Now(Name::Word(w)) }));
        }
        let mut read = vec![Stmt::Load(0, 1 - w, maker.order(true, false)), Stmt::Aux(Expr::Now(Name::Word(w)))];
        read.push(if maker.rng.chance(80) { Stmt::Load(1, w, maker.order(true, false)) } else { Stmt::Update(1, w, Update::Swap(Expr::Num(n)), maker.order(true, true)) });
        for (p, part) in [(writer, write), (reader, read)] {
            let body = &mut self.procs[p].0;
            body.truncate(2);
            let at = maker.rng.below(body.len() + 1);
            body.splice(at..at, part);
        }
    }

    /// Has one process write a word and then the other, and a process that saw the second load the
    /// first, sometimes through a third process or an update.
    fn hand_over(&mut self, maker: &mut Maker<'_>) {
        let (w, n) = (maker.rng.below(2), 1 + maker.rng.below(2) as u8);
        let count = self.procs.len();
        let writer = maker.rng.below(count);
        let reader = (writer + 1 + maker.rng.below(count - 1)) % count;
        let mut parts = vec![
            (writer, vec![Stmt::Store(w, Expr::Num(n), maker.order(false, true)), Stmt::Store(1 - w, Expr::Num(1), maker.order(false, true))]),
            (reader, vec![Stmt::Load(0, 1 - w, maker.order(true, false)), Stmt::Load(1, w, maker.order(true, false))]),
        ];
        if count == 3 {
            let update = Stmt::Update(0, 1 - w, Update::Fetch('+', 1), maker.order(true, true));
            let copy = vec![Stmt::Load(0, 1 - w, maker.order(true, false)), Stmt::Store(1 - w, Expr::Num(2), maker.order(false, true))];
            parts.push((3 - writer - reader, if maker.rng.chance(50) { vec![update] } else { copy }));
        }
        for (p, part) in parts {
            let body = &mut self.procs[p].0;
            body.truncate(1);
            let at = if maker.rng.chance(50) { 0 } else { body.len() };
            body.splice(at..at, part);
        }
    }

    /// The same with every read acquiring and every write releasing.
    fn ordered(&self) -> Program {
        fn each(body: &mut [Stmt]) {
            for s in body {
                match s {
                    Stmt::Load(.., order) | Stmt::Until(.., order) | Stmt::Store(.., order) | Stmt::Update(.., order) => *order = BOTH,
                    Stmt::Cas(.., order, acquires) => (*order, *acquires) = (BOTH, true),
                    Stmt::If(_, then, otherwise) => [then, otherwise].into_iter().for_each(|body| each(body)),
                    Stmt::Loop(body, _) => each(body),
                    _ => {}
                }
            }
        }
        let mut same = self.clone();
        same.procs.iter_mut().for_each(|(body, _)| each(body));
        same
    }

    /// What decides the claim.
    pub fn kind(&self) -> &'static str {
        match self.claim {
            _ if self.strength == Strength::Ordered => "acquire and release",
            _ if self.strength == Strength::Relaxed => "relaxed operations",
            Claim::Always(_) => "an invariant",
            Claim::LeadsTo(..) => "leads_to",
            Claim::AlwaysEventually(_) => "always eventually",
            Claim::Eventually(_) => "eventually",
            Claim::EventuallyAlways(_) => "eventually always",
            Claim::Refines(..) => "refines",
        }
    }

    fn graph(&self, weak: bool, passing: bool, most: usize) -> Option<Graph> {
        let codes: Vec<Vec<Code>> = self
            .procs
            .iter()
            .map(|(body, _)| {
                let mut code = vec![Code::Start];
                compile(body, &mut code);
                code
            })
            .collect();
        let count = codes.len();
        let word = || vec![Written { value: 0, seen: [0; 2], follows: false }];
        let first = State { at: vec![0; count], own: vec![[0; 2]; count], seen: vec![[0; 2]; count], words: [word(), word()], ghost: 0, passed_on: passing.then_some([0; 2]) };
        let mut ids = HashMap::from([(first.clone(), 0)]);
        let mut graph = Graph { states: vec![first], steps: vec![Vec::new()], panics: false, deadlocks: false };
        let mut left = VecDeque::from([0]);
        while let Some(id) = left.pop_front() {
            let state = graph.states[id].clone();
            for (me, code) in codes.iter().enumerate() {
                for after in state.act(me, code, weak, &mut graph.panics) {
                    let mut ends = Vec::new();
                    graph.panics |= !after.go_on(me, code, &mut ends);
                    for mut end in ends {
                        end.forget(weak);
                        let to = *ids.entry(end.clone()).or_insert_with(|| {
                            graph.states.push(end);
                            graph.steps.push(Vec::new());
                            left.push_back(graph.states.len() - 1);
                            graph.states.len() - 1
                        });
                        graph.steps[id].push((me, to));
                    }
                }
            }
            graph.deadlocks |= graph.steps[id].is_empty() && !graph.panics && (0..count).any(|me| state.at[me] < codes[me].len());
            if graph.states.len() > most {
                return None;
            }
        }
        Some(graph)
    }

    fn says(&self, state: &State, any: &Any) -> bool {
        any.iter().any(|atom| match atom {
            Atom::Is(c) => state.holds(0, *c),
            Atom::Done(p) => {
                let mut code = vec![Code::Start];
                compile(&self.procs[*p].0, &mut code);
                state.at[*p] == code.len()
            }
        })
    }

    /// Whether the claim says nothing about any run, or is false before the first step.
    fn is_vacuous(&self, graph: &Graph) -> bool {
        match &self.claim {
            Claim::LeadsTo(p, _) => !graph.states.iter().any(|s| self.says(s, p)),
            Claim::Always(p) => !self.says(&graph.states[0], p),
            _ => false,
        }
    }

    /// Whether some run breaks the claim, if each process is as `fair` as that.
    fn fails(&self, graph: &Graph, fair: impl Fn(usize) -> Fair) -> bool {
        let of = |any: &Any| -> Vec<bool> { graph.states.iter().map(|s| self.says(s, any)).collect() };
        let all = vec![true; graph.states.len()];
        match &self.claim {
            Claim::Always(p) => of(p).contains(&false),
            Claim::LeadsTo(p, q) => self.avoids(graph, &of(p), &of(q), &fair),
            Claim::AlwaysEventually(q) => self.avoids(graph, &all, &of(q), &fair),
            Claim::Eventually(q) => {
                let first: Vec<bool> = (0..all.len()).map(|id| id == 0).collect();
                self.avoids(graph, &first, &of(q), &fair)
            }
            Claim::EventuallyAlways(p) => {
                let holds = of(p);
                let lacks = |id: &usize| !holds[*id];
                let stops = |id: &usize| graph.steps[*id].iter().all(|(me, _)| fair(*me) == Fair::Not);
                (0..all.len()).any(|id| lacks(&id) && stops(&id)) || self.lasting(graph, &all, &fair, &|part| part.iter().any(lacks))
            }
            Claim::Refines(actions, to) => {
                let allows = |a: u8, b: u8| a == b || actions.iter().any(|Action(op, n, new)| compare(a, op, *n) && new.map_or(b < 3, |new| new == b));
                (0..all.len()).any(|id| graph.steps[id].iter().any(|(_, end)| !allows(graph.states[id].read(0, *to), graph.states[*end].read(0, *to))))
            }
        }
    }

    /// Whether some fair run gets from a state in `p` on without ever being in `q`.
    fn avoids(&self, graph: &Graph, p: &[bool], q: &[bool], fair: &dyn Fn(usize) -> Fair) -> bool {
        let mut inside = vec![false; q.len()];
        let mut left: Vec<usize> = (0..q.len()).filter(|id| p[*id] && !q[*id]).collect();
        while let Some(id) = left.pop() {
            if !std::mem::replace(&mut inside[id], true) {
                left.extend(graph.steps[id].iter().map(|(_, to)| *to).filter(|to| !q[*to]));
            }
        }
        let stops = |id: usize| graph.steps[id].iter().all(|(me, _)| fair(*me) == Fair::Not);
        (0..q.len()).any(|id| inside[id] && stops(id)) || self.lasting(graph, &inside, fair, &|_| true)
    }

    /// Whether a fair run can go round forever in some connected part of `inside` that `fits`.
    fn lasting(&self, graph: &Graph, inside: &[bool], fair: &dyn Fn(usize) -> Fair, fits: &dyn Fn(&[usize]) -> bool) -> bool {
        let mut left: Vec<Vec<usize>> = vec![(0..inside.len()).filter(|id| inside[*id]).collect()];
        while let Some(among) = left.pop() {
            for part in parts(graph, &among) {
                let here: HashSet<usize> = part.iter().copied().collect();
                let within = |id: &usize| graph.steps[*id].iter().filter(|(_, to)| here.contains(to)).map(|(me, _)| *me).collect::<Vec<_>>();
                let moves: HashSet<usize> = part.iter().flat_map(within).collect();
                if moves.is_empty() || !fits(&part) {
                    continue;
                }
                let enabled = |id: &usize, me: usize| graph.steps[*id].iter().any(|(by, _)| *by == me);
                let idle: Vec<usize> = (0..self.procs.len()).filter(|me| !moves.contains(me)).collect();
                if idle.iter().any(|me| fair(*me) != Fair::Not && part.iter().all(|id| enabled(id, *me))) {
                    continue;
                }
                let barred: Vec<usize> = idle.into_iter().filter(|me| fair(*me) == Fair::Strong && part.iter().any(|id| enabled(id, *me))).collect();
                if barred.is_empty() {
                    return true;
                }
                left.push(part.into_iter().filter(|id| !barred.iter().any(|me| enabled(id, *me))).collect());
            }
        }
        false
    }

    fn stmts(&self, stmts: &[Stmt], pad: usize, out: &mut String) {
        let gap = "    ".repeat(pad);
        let said = |order: &Order, reads: bool, writes: bool| match self.strength {
            Strength::SeqCst => "",
            _ => Order { acquires: order.acquires && reads, releases: order.releases && writes }.word(),
        };
        for s in stmts {
            match s {
                Stmt::Set(k, e) => writeln!(out, "{gap}{} = {};", LOCALS[*k], expr(*e)),
                Stmt::Choose(k, n) => writeln!(out, "{gap}{} = choose(0..{n});", LOCALS[*k]),
                Stmt::Aux(e) => writeln!(out, "{gap}aux {{ g = {}; }}", expr(*e)),
                Stmt::AuxAssert(c) => writeln!(out, "{gap}aux {{ assert!({}); }}", cond(*c)),
                Stmt::Assert(c) => writeln!(out, "{gap}assert!({});", cond(*c)),
                Stmt::Label => writeln!(out, "{gap}label l{};", out.len()),
                Stmt::Load(k, w, o) => writeln!(out, "{gap}{} = load{} {};", LOCALS[*k], said(o, true, false), WORDS[*w]),
                Stmt::Until(k, w, n, o) => writeln!(out, "{gap}{} = load{} {} until |v| v == {n};", LOCALS[*k], said(o, true, false), WORDS[*w]),
                Stmt::Store(w, e, o) => writeln!(out, "{gap}store{} {} = {};", said(o, false, true), WORDS[*w], expr(*e)),
                Stmt::Update(k, w, Update::Swap(e), o) => writeln!(out, "{gap}{} = swap{} {} = {};", LOCALS[*k], said(o, true, true), WORDS[*w], expr(*e)),
                Stmt::Update(k, w, Update::Fetch(op, n), o) => writeln!(out, "{gap}{} = fetch{} {} {op}= {n};", LOCALS[*k], said(o, true, true), WORDS[*w]),
                Stmt::Cas(w, old, new, o, acquires) => {
                    let failure = if self.strength != Strength::Relaxed { "" } else if *acquires { "/acquire" } else { "/relaxed" };
                    writeln!(out, "{gap}cas{}{failure} {}: {old} => {new};", said(o, true, true), WORDS[*w])
                }
                Stmt::If(c, then, otherwise) => {
                    writeln!(out, "{gap}if {} {{", cond(*c)).unwrap();
                    self.stmts(then, pad + 1, out);
                    if !otherwise.is_empty() {
                        writeln!(out, "{gap}}} else {{").unwrap();
                        self.stmts(otherwise, pad + 1, out);
                    }
                    writeln!(out, "{gap}}}")
                }
                Stmt::Loop(body, leave) => {
                    writeln!(out, "{gap}loop {{").unwrap();
                    self.stmts(body, pad + 1, out);
                    if let Some(c) = leave {
                        writeln!(out, "{gap}    if {} {{ break; }}", cond(*c)).unwrap();
                    }
                    writeln!(out, "{gap}}}")
                }
            }
            .unwrap();
        }
    }

    pub fn source(&self) -> String {
        let mut out = String::from("shared x: u8 = 0;\nshared y: u8 = 0;\naux g: u8 = 0;\n");
        for (n, (body, fair)) in self.procs.iter().enumerate() {
            let fair = if *fair == Fair::Not { " unfair" } else { "" };
            writeln!(out, "proc p{n}{fair} {{\n    let mut a: u8 = 0;\n    let mut b: u8 = 0;").unwrap();
            self.stmts(body, 1, &mut out);
            out.push_str("}\n");
        }
        for (n, _) in self.procs.iter().enumerate().filter(|(_, p)| p.1 == Fair::Strong) {
            writeln!(out, "fair strong p{n};").unwrap();
        }
        match &self.claim {
            Claim::Always(p) => writeln!(out, "invariant c: {};", any(p)),
            Claim::LeadsTo(p, q) => writeln!(out, "property c: {} leads_to {};", any(p), any(q)),
            Claim::AlwaysEventually(q) => writeln!(out, "property c: always eventually {};", any(q)),
            Claim::Eventually(q) => writeln!(out, "property c: eventually {};", any(q)),
            Claim::EventuallyAlways(p) => writeln!(out, "property c: eventually always {};", any(p)),
            Claim::Refines(actions, to) => {
                out.push_str("spec S {\n    var v: u8 = 0;\n");
                for (n, Action(op, limit, new)) in actions.iter().enumerate() {
                    let (param, new) = new.map_or(("w in 0..3", "w".to_owned()), |new| ("", new.to_string()));
                    writeln!(out, "    action s{n}({param}) when v {op} {limit} {{ v = {new}; }}").unwrap();
                }
                writeln!(out, "}}\nrefines S {{ v: {} }}", name(*to))
            }
        }
        .unwrap();
        out
    }
}

/// The parts of `among` in which every state reaches every other.
fn parts(graph: &Graph, among: &[usize]) -> Vec<Vec<usize>> {
    let inside: HashSet<usize> = among.iter().copied().collect();
    let mut back: HashMap<usize, Vec<usize>> = HashMap::new();
    let (mut order, mut met) = (Vec::new(), HashSet::new());
    for start in among {
        let mut left = vec![(*start, false)];
        while let Some((id, done)) = left.pop() {
            if done {
                order.push(id);
            } else if met.insert(id) {
                left.push((id, true));
                for (_, to) in graph.steps[id].iter().filter(|(_, to)| inside.contains(to)) {
                    back.entry(*to).or_default().push(id);
                    left.push((*to, false));
                }
            }
        }
    }
    met.clear();
    let mut out = Vec::new();
    for start in order.into_iter().rev() {
        let (mut part, mut left) = (Vec::new(), vec![start]);
        while let Some(id) = left.pop() {
            if met.insert(id) {
                part.push(id);
                left.extend(back.get(&id).into_iter().flatten());
            }
        }
        if !part.is_empty() {
            out.push(part);
        }
    }
    out
}

fn name(of: Name) -> String {
    match of {
        Name::Own(k) => LOCALS[k].to_owned(),
        Name::Of(p, k) => format!("p{p}[0].{}", LOCALS[k]),
        Name::Word(w) => WORDS[w].to_owned(),
        Name::Ghost => "g".to_owned(),
    }
}

fn cond(Cond(of, op, n): Cond) -> String {
    format!("{} {op} {n}", name(of))
}

fn expr(e: Expr) -> String {
    match e {
        Expr::Num(n) => n.to_string(),
        Expr::Own(k) => LOCALS[k].to_owned(),
        Expr::Next(k) => format!("({} + 1) % 3", LOCALS[k]),
        Expr::Now(of) => name(of),
    }
}

fn any(atoms: &Any) -> String {
    let one = |atom: &Atom| match atom {
        Atom::Is(c) => cond(*c),
        Atom::Done(p) => format!("p{p}[0].done()"),
    };
    let all: Vec<String> = atoms.iter().map(one).collect();
    if all.len() == 1 { all[0].clone() } else { format!("({})", all.join(" || ")) }
}
