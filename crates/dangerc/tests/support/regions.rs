//! Random programs whose processes take locks and go on with `aux` code, their own locals,
//! assertions and sends, each with its own exhaustive run. The run has the moment right after every
//! release, whether or not anybody could tell.

use std::collections::{HashSet, VecDeque};
use std::fmt::Write;

use super::programs::{told, Look, Rng, Starts};

const LOCKS: [&str; 2] = ["m", "k"];
/// How many claims a program picks from, and in how many states.
const CANDIDATES: usize = 16;
const CHOSEN_FROM: usize = 20_000;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Name {
    /// The process's own `a` or `b`.
    Own(usize),
    /// The `a` or `b` of a process, which claims read.
    Of(usize, usize),
    Word(usize),
    Ghost,
}

#[derive(Clone, Copy, Debug)]
enum Expr {
    Num(u8),
    Is(Name),
    /// `(own + 1) % 3`: natively it could overflow, as far as its words show.
    Next(usize),
}

#[derive(Clone, Copy, Debug)]
struct Cond(Name, &'static str, u8);

#[derive(Clone, Debug)]
enum Stmt {
    Set(usize, Expr),
    /// The same through a `&mut` to the local.
    Through(usize, Expr),
    /// Both locals in one assignment.
    Both(Expr, Expr),
    /// Takes the first local's value, runs the body and gives that value to the second. With `true`
    /// a `&mut` to the second is held meanwhile.
    Held(usize, Vec<Stmt>, usize, bool),
    /// Any number below the second.
    Choose(usize, u8),
    Aux(Expr),
    AuxAssert(Cond),
    Assert(Cond),
    Store(usize, Expr),
    Load(usize, usize),
    Send,
    /// The lock, the value to wait for, what the region leaves in the lock, and the rest of it.
    Lock(usize, Option<u8>, Option<u8>, Vec<Stmt>),
    If(Cond, Vec<Stmt>, Vec<Stmt>),
    /// Runs once unless a `continue` starts it again.
    Loop(Vec<Stmt>),
    /// Runs the first in a `catch_unwind`, and the second if that panicked.
    Catch(Vec<Stmt>, Vec<Stmt>),
    Panic(Cond),
    Break,
    Continue,
    /// `label here;`, at most once in a process.
    Label,
}

#[derive(Clone, Copy, Debug)]
enum Atom {
    Is(Cond),
    Sent(bool),
    /// Whether the process stands at its label.
    At(usize, bool),
}

#[derive(Clone, Debug)]
enum Code {
    /// The moment before a process has done anything.
    Start,
    /// The moment after a release.
    After,
    /// Where a process stands at its label.
    Here,
    Load(usize, usize),
    Store(usize, Expr),
    Send,
    Receive,
    Lock(usize, Option<u8>),
    Unlock(usize),
    Put(usize, u8),
    Set(usize, Expr),
    Both(Expr, Expr),
    Hold(usize),
    Give(usize),
    Choose(usize, u8),
    Aux(Expr),
    Assert(Cond),
    Unless(Cond, usize),
    Jump(usize),
}

impl Code {
    fn begins(&self) -> bool {
        matches!(self, Code::Start | Code::After | Code::Here | Code::Load(..) | Code::Store(..) | Code::Send | Code::Receive | Code::Lock(..) | Code::Unlock(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct State {
    at: Vec<usize>,
    /// `a`, `b` and what a [`Stmt::Held`] holds.
    own: Vec<[u8; 3]>,
    words: [u8; 2],
    data: [u8; 2],
    held: [bool; 2],
    ghost: u8,
    waiting: u8,
    sent: bool,
    /// Whether the monitor is in its second state, where there is one.
    told: Option<bool>,
    base: u8,
}

/// What some run does.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Seen {
    /// Which claims it breaks.
    pub broken: Vec<bool>,
    pub panic: bool,
    pub deadlock: bool,
}

#[derive(Clone, Debug)]
pub struct Program {
    procs: Vec<Vec<Stmt>>,
    /// What the receiver writes to the ghost and to a word, where there is one.
    receiver: Option<(u8, Option<u8>)>,
    claims: Vec<Vec<Atom>>,
    look: Look,
    unwinds: bool,
}

#[derive(Clone, Copy)]
struct Around {
    depth: usize,
    /// The first lock that this place may take, so that no two processes wait for each other.
    free: usize,
    looped: bool,
    sends: bool,
    /// In a `catch_unwind`, where a failing assertion of `aux` code would be caught and where an
    /// operation other than a `lock` is not allowed.
    caught: bool,
}

struct Maker<'r> {
    rng: &'r mut Rng,
    borrows: bool,
    /// How many numbers there are.
    base: u8,
    unwinds: bool,
}

impl Maker<'_> {
    fn number(&mut self) -> u8 {
        self.rng.below(usize::from(self.base)) as u8
    }

    /// What a claim reads, or `aux` code.
    fn seen(&mut self, claim: bool) -> Name {
        match self.rng.below(6) {
            0 | 1 if !claim => Name::Own(self.rng.below(2)),
            0 | 1 => Name::Of(self.rng.below(2), self.rng.below(2)),
            2 => Name::Word(self.rng.below(2)),
            _ => Name::Ghost,
        }
    }

    fn cond(&mut self, name: Name) -> Cond {
        Cond(name, self.rng.pick(&["==", "!=", "<=", "!="]), self.number())
    }

    fn expr(&mut self) -> Expr {
        match self.rng.below(6) {
            0..=2 => Expr::Num(self.number()),
            3 | 4 => Expr::Is(Name::Own(self.rng.below(2))),
            _ => Expr::Next(self.rng.below(2)),
        }
    }

    /// A choice, held while the process does more than one thing.
    fn held(&mut self, sends: bool) -> [Stmt; 2] {
        let (from, to) = (self.rng.below(2), self.rng.below(2));
        let step = if sends && self.rng.chance(30) { Stmt::Send } else { Stmt::Store(self.rng.below(2), Expr::Num(self.number())) };
        let borrows = from != to && self.rng.chance(40);
        let last = if self.rng.chance(50) { Stmt::Set(from, Expr::Num(self.number())) } else { Stmt::Load(from, self.rng.below(2)) };
        [Stmt::Choose(from, self.base), Stmt::Held(from, vec![last, step], to, borrows)]
    }

    /// One process panics under a lock just after it changed what the other one waits for.
    fn wakes(&mut self, procs: &mut [Vec<Stmt>]) {
        let (lock, n) = (self.rng.below(2), 1 + self.rng.below(usize::from(self.base) - 1) as u8);
        let first = Cond(Name::Own(self.rng.below(2)), "<=", self.base - 1);
        let panics = Stmt::Catch(vec![Stmt::Lock(lock, None, Some(n), vec![Stmt::Panic(first)])], Vec::new());
        procs[0].insert(0, panics);
        let at = self.rng.below(procs[1].len() + 1);
        procs[1].insert(at, Stmt::Lock(lock, Some(n), None, Vec::new()));
    }

    fn body(&mut self, around: Around, most: usize) -> Vec<Stmt> {
        (0..1 + self.rng.below(most)).map(|_| self.stmt(around)).collect()
    }

    fn stmt(&mut self, around: Around) -> Stmt {
        let inner = Around { depth: around.depth.saturating_sub(1), ..around };
        let deep = around.depth > 0;
        if self.unwinds && deep && !around.caught && self.rng.chance(20) {
            let body = self.body(Around { looped: false, caught: true, sends: false, ..inner }, 4);
            return Stmt::Catch(body, if self.rng.chance(70) { self.body(Around { looped: false, ..inner }, 2) } else { Vec::new() });
        }
        if around.caught && self.rng.chance(if around.free > 0 { 40 } else { 20 }) {
            let own = Name::Own(self.rng.below(2));
            return Stmt::Panic(self.cond(own));
        }
        match self.rng.below(100) {
            0..=4 => Stmt::Choose(self.rng.below(2), (2 + self.rng.below(2) as u8).min(self.base)),
            5..=9 => Stmt::Set(self.rng.below(2), self.expr()),
            10..=12 if self.borrows => Stmt::Through(self.rng.below(2), self.expr()),
            13 | 14 if self.borrows => Stmt::Both(self.expr(), self.expr()),
            10..=14 => Stmt::Set(self.rng.below(2), self.expr()),
            15..=32 => Stmt::Aux(if self.rng.chance(20) { Expr::Is(self.seen(false)) } else { self.expr() }),
            33..=37 if !around.caught => {
                let seen = self.seen(false);
                Stmt::AuxAssert(self.cond(seen))
            }
            38..=41 => {
                let own = Name::Own(self.rng.below(2));
                Stmt::Assert(self.cond(own))
            }
            42..=47 if !around.caught => Stmt::Store(self.rng.below(2), self.expr()),
            48..=52 if !around.caught => Stmt::Load(self.rng.below(2), self.rng.below(2)),
            53..=57 if around.sends => Stmt::Send,
            58..=84 if deep && around.free < 2 => {
                let lock = around.free + self.rng.below(2 - around.free);
                let until = self.rng.chance(if self.unwinds { 40 } else { 12 }).then(|| self.number());
                let put = self.rng.chance(40).then(|| self.number());
                let mut body = self.body(Around { free: lock + 1, ..inner }, 3);
                if around.looped && self.rng.chance(45) {
                    let own = Name::Own(self.rng.below(2));
                    let leave = if self.rng.chance(60) { Stmt::Break } else { Stmt::Continue };
                    body.push(Stmt::If(self.cond(own), vec![leave], Vec::new()));
                }
                Stmt::Lock(lock, until, put, body)
            }
            85..=91 if deep => {
                let own = Name::Own(self.rng.below(2));
                let otherwise = if self.rng.chance(50) { self.body(inner, 2) } else { Vec::new() };
                Stmt::If(self.cond(own), self.body(inner, 2), otherwise)
            }
            92..=99 if deep && !around.looped => Stmt::Loop(self.body(Around { looped: true, sends: false, ..inner }, 3)),
            _ => Stmt::Aux(Expr::Num(self.number())),
        }
    }
}

fn locks(body: &[Stmt]) -> bool {
    body.iter().any(|s| match s {
        Stmt::Lock(..) => true,
        Stmt::If(_, then, otherwise) => locks(then) || locks(otherwise),
        Stmt::Loop(inner) | Stmt::Held(_, inner, ..) => locks(inner),
        Stmt::Catch(inner, then) => locks(inner) || locks(then),
        _ => false,
    })
}

/// Puts a label somewhere in the body, or in one inside it.
fn place_label(rng: &mut Rng, body: &mut Vec<Stmt>) -> bool {
    let at = rng.below(body.len() + 1);
    match body.get_mut(at) {
        Some(Stmt::Lock(.., inner) | Stmt::If(_, inner, _) | Stmt::Loop(inner) | Stmt::Catch(inner, _)) if rng.chance(70) => place_label(rng, inner),
        _ => {
            body.insert(at, Stmt::Label);
            true
        }
    }
}

/// The code around a statement: the loops, each with where it starts, the jumps out of it and how
/// many locks were held outside, and the locks held.
#[derive(Default)]
struct Outside {
    loops: Vec<(usize, Vec<usize>, usize)>,
    held: Vec<usize>,
    /// The jumps out of the `catch_unwind` around it, and how many locks were held outside.
    catch: Option<(Vec<usize>, usize)>,
}

fn compile(stmts: &[Stmt], code: &mut Vec<Code>, outside: &mut Outside) {
    for s in stmts {
        match s {
            Stmt::Set(k, e) | Stmt::Through(k, e) => code.push(Code::Set(*k, *e)),
            Stmt::Both(a, b) => code.push(Code::Both(*a, *b)),
            Stmt::Held(from, body, to, _) => {
                code.push(Code::Hold(*from));
                compile(body, code, outside);
                code.push(Code::Give(*to));
            }
            Stmt::Choose(k, n) => code.push(Code::Choose(*k, *n)),
            Stmt::Aux(e) => code.push(Code::Aux(*e)),
            Stmt::Assert(c) if outside.catch.is_some() => {
                let test = code.len();
                code.push(Code::Unless(*c, test + 2));
                code.push(Code::Jump(0));
                raise(code, outside);
                code[test + 1] = Code::Jump(code.len());
            }
            Stmt::Panic(c) => {
                let test = code.len();
                code.push(Code::Unless(*c, 0));
                raise(code, outside);
                code[test] = Code::Unless(*c, code.len());
            }
            Stmt::Catch(body, then) => {
                let before = outside.catch.replace((Vec::new(), outside.held.len()));
                let loops = std::mem::take(&mut outside.loops);
                compile(body, code, outside);
                outside.loops = loops;
                let raised = std::mem::replace(&mut outside.catch, before).unwrap().0;
                let end = code.len();
                code.push(Code::Jump(0));
                for jump in raised {
                    code[jump] = Code::Jump(code.len());
                }
                compile(then, code, outside);
                code[end] = Code::Jump(code.len());
            }
            Stmt::AuxAssert(c) | Stmt::Assert(c) => code.push(Code::Assert(*c)),
            Stmt::Store(w, e) => code.push(Code::Store(*w, *e)),
            Stmt::Load(k, w) => code.push(Code::Load(*k, *w)),
            Stmt::Send => code.push(Code::Send),
            Stmt::Label => code.push(Code::Here),
            Stmt::Lock(lock, until, put, body) => {
                code.push(Code::Lock(*lock, *until));
                code.extend(put.map(|n| Code::Put(*lock, n)));
                outside.held.push(*lock);
                compile(body, code, outside);
                outside.held.pop();
                code.extend([Code::Unlock(*lock), Code::After]);
            }
            Stmt::If(c, then, otherwise) => {
                let test = code.len();
                code.push(Code::Unless(*c, 0));
                compile(then, code, outside);
                let end = code.len();
                code.push(Code::Jump(0));
                code[test] = Code::Unless(*c, code.len());
                compile(otherwise, code, outside);
                code[end] = Code::Jump(code.len());
            }
            Stmt::Loop(body) => {
                outside.loops.push((code.len(), Vec::new(), outside.held.len()));
                compile(body, code, outside);
                for jump in outside.loops.pop().unwrap().1 {
                    code[jump] = Code::Jump(code.len());
                }
            }
            Stmt::Break | Stmt::Continue => {
                let (start, out, held) = outside.loops.last_mut().unwrap();
                for lock in outside.held[*held..].iter().rev() {
                    code.extend([Code::Unlock(*lock), Code::After]);
                }
                if matches!(s, Stmt::Break) {
                    out.push(code.len());
                }
                code.push(Code::Jump(*start));
            }
        }
    }
}

/// Leaves the `catch_unwind` around here, and lets go of the locks taken in it.
fn raise(code: &mut Vec<Code>, outside: &mut Outside) {
    let (out, held) = outside.catch.as_mut().unwrap();
    for lock in outside.held[*held..].iter().rev() {
        code.extend([Code::Unlock(*lock), Code::After]);
    }
    out.push(code.len());
    code.push(Code::Jump(0));
}

impl State {
    fn read(&self, me: usize, name: Name) -> u8 {
        match name {
            Name::Own(k) => self.own[me][k],
            Name::Of(p, k) => self.own[p][k],
            Name::Word(w) => self.words[w],
            Name::Ghost => self.ghost,
        }
    }

    fn value(&self, me: usize, e: Expr) -> u8 {
        match e {
            Expr::Num(n) => n,
            Expr::Is(name) => self.read(me, name),
            Expr::Next(k) => (self.own[me][k] + 1) % self.base,
        }
    }

    fn holds(&self, me: usize, Cond(name, op, n): Cond) -> bool {
        let v = self.read(me, name);
        match op {
            "==" => v == n,
            "!=" => v != n,
            _ => v <= n,
        }
    }
}

impl Program {
    /// A program with one or two claims that start true: where there is one, a claim that only the
    /// moment after some release breaks, and often another that a later state breaks.
    pub fn random(rng: &mut Rng) -> Self {
        Self::of(rng, false, false)
    }

    /// One whose processes also change locals through a `&mut` and two at a time, which no proof
    /// follows.
    #[allow(dead_code)]
    pub fn borrowing(rng: &mut Rng) -> Self {
        Self::of(rng, true, false)
    }

    /// One that also catches panics, which only the MIR explorer runs.
    #[allow(dead_code)]
    pub fn unwinding(rng: &mut Rng) -> Self {
        Self::of(rng, true, true)
    }

    fn of(rng: &mut Rng, borrows: bool, unwinds: bool) -> Self {
        let mut look = if borrows && rng.chance(70) { Look::random(rng) } else { Look::PLAIN };
        look.monitor &= !unwinds;
        let base = usize::from(look.base());
        let receiver = rng.chance(45).then(|| (rng.below(base) as u8, rng.chance(40).then(|| rng.below(base) as u8)));
        let mut maker = Maker { rng, borrows, base: look.base(), unwinds };
        let around = Around { depth: 3, free: 0, looped: false, sends: receiver.is_some(), caught: false };
        let mut procs: Vec<Vec<Stmt>> = (0..2)
            .map(|_| {
                let mut body = maker.body(around, 3);
                if maker.rng.chance(60) {
                    let says = |maker: &mut Maker<'_>| match maker.rng.below(10) {
                        0..=6 => Stmt::Aux(maker.expr()),
                        7 | 8 if maker.borrows => Stmt::Through(maker.rng.below(2), maker.expr()),
                        _ => Stmt::Set(maker.rng.below(2), maker.expr()),
                    };
                    let (inside, behind) = (says(&mut maker), says(&mut maker));
                    let at = maker.rng.below(body.len() + 1);
                    body.splice(at..at, [Stmt::Lock(maker.rng.below(2), None, None, vec![inside]), behind]);
                }
                if borrows && maker.rng.chance(35) {
                    let at = maker.rng.below(body.len() + 1);
                    body.splice(at..at, maker.held(receiver.is_some()));
                }
                body
            })
            .collect();
        if unwinds && maker.rng.chance(40) {
            maker.wakes(&mut procs);
        }
        if unwinds && maker.rng.chance(30) {
            let (p, own) = (maker.rng.below(2), Name::Own(maker.rng.below(2)));
            let last = Stmt::Assert(maker.cond(own));
            procs[p].push(last);
        }
        if look.monitor && maker.rng.chance(70) {
            let (p, step) = (maker.rng.below(2), Stmt::Store(maker.rng.below(2), maker.expr()));
            let at = maker.rng.below(procs[p].len() + 1);
            let last = Stmt::Aux(Expr::Num(maker.number()));
            procs[p].splice(at..at, [Stmt::Aux(Expr::Num(1)), step, last]);
        }
        let waits = receiver.is_some() || procs.iter().any(|body| locks(body));
        let labelled: Vec<usize> = (0..2).filter(|&p| waits && maker.rng.chance(30) && place_label(maker.rng, &mut procs[p])).collect();
        let atom = |maker: &mut Maker<'_>| {
            if !labelled.is_empty() && maker.rng.chance(35) {
                return Atom::At(maker.rng.pick(&labelled), maker.rng.chance(20));
            }
            if receiver.is_some() && maker.rng.chance(25) {
                return Atom::Sent(maker.rng.chance(50));
            }
            let seen = maker.seen(true);
            Atom::Is(maker.cond(seen))
        };
        let claims = (0..CANDIDATES).map(|_| (0..1 + maker.rng.below(3)).map(|_| atom(&mut maker)).collect()).collect();
        let mut program = Program { procs, receiver, claims, look, unwinds };
        let start = program.first();
        let codes = program.codes();
        program.claims.retain(|c| c.iter().any(|a| start.says(&codes, a)));
        if let (Some(all), Some(coarse)) = (program.run(true, CHOSEN_FROM), program.run(false, CHOSEN_FROM)) {
            let last = 1 + 2 * usize::from(rng.chance(50));
            let kinds = all.broken.iter().zip(&coarse.broken).map(|(a, b)| match (a, b) {
                (true, false) => 0,
                (true, _) => last,
                _ => 2,
            });
            let mut order: Vec<(usize, usize)> = kinds.enumerate().map(|(k, kind)| (kind, k)).collect();
            order.sort_unstable();
            let kept: Vec<Vec<Atom>> = order.iter().map(|(_, k)| program.claims[*k].clone()).collect();
            program.claims = kept;
        }
        program.claims.truncate(1 + rng.below(2));
        program
    }

    fn first(&self) -> State {
        let procs = 2 + usize::from(self.receiver.is_some());
        let Starts { words, locked, ghost, .. } = self.look.starts();
        State { at: vec![0; procs], own: vec![[0; 3]; procs], words, data: [locked; 2], held: [false; 2], ghost, waiting: 0, sent: false, told: self.look.monitor.then_some(false), base: self.look.base() }
    }

    fn codes(&self) -> Vec<Vec<Code>> {
        let mut out: Vec<Vec<Code>> = Vec::new();
        let [a, b] = self.look.starts().own;
        for body in &self.procs {
            let mut code = vec![Code::Start, Code::Set(0, Expr::Num(a)), Code::Set(1, Expr::Num(b))];
            compile(body, &mut code, &mut Outside::default());
            out.push(code);
        }
        if let Some((ghost, word)) = self.receiver {
            let mut code = vec![Code::Start, Code::Receive, Code::Aux(Expr::Num(ghost))];
            code.extend(word.map(|n| Code::Store(1, Expr::Num(n))));
            code.push(Code::Jump(1));
            out.push(code);
        }
        out
    }

    /// Runs every interleaving. Without `after`, a release and the code behind it join the step before
    /// them, as nothing may take them to. `None` after `most` states.
    pub fn run(&self, after: bool, most: usize) -> Option<Seen> {
        let codes = self.codes();
        let start = self.first();
        let mut out = Seen { broken: vec![false; self.claims.len()], ..Seen::default() };
        let mut seen = HashSet::from([start.clone()]);
        let mut left = VecDeque::from([start]);
        while let Some(state) = left.pop_front() {
            for (claim, broken) in self.claims.iter().zip(&mut out.broken) {
                *broken |= !claim.iter().any(|a| state.says(&codes, a));
            }
            let mut moved = false;
            for (me, code) in codes.iter().enumerate() {
                let mut next = state.clone();
                if !next.act(me, code) {
                    continue;
                }
                moved = true;
                let mut ends = Vec::new();
                out.panic |= !next.go_on(me, code, after, &mut ends);
                for end in ends {
                    if seen.insert(end.clone()) {
                        left.push_back(end);
                    }
                }
            }
            out.deadlock |= !moved && (0..2).any(|me| state.at[me] < codes[me].len());
            if seen.len() > most {
                return None;
            }
        }
        Some(out)
    }

    fn stmts(&self, stmts: &[Stmt], pad: usize, out: &mut String) {
        let gap = "    ".repeat(pad);
        let look = &self.look;
        let (expr, cond) = (|e: Expr| expr(look, e), |c: Cond| cond(look, c));
        for s in stmts {
            match s {
                Stmt::Set(k, e) => writeln!(out, "{gap}{} = {};", local(*k), expr(*e)).unwrap(),
                Stmt::Through(k, e) => writeln!(out, "{gap}{}", look.through(local(*k), &expr(*e))).unwrap(),
                Stmt::Both(a, b) => writeln!(out, "{gap}(a, b) = ({}, {});", expr(*a), expr(*b)).unwrap(),
                Stmt::Held(from, body, to, borrows) => {
                    writeln!(out, "{gap}{{\n{gap}    let v: {} = {};", look.ty, local(*from)).unwrap();
                    if *borrows {
                        writeln!(out, "{gap}    let r = &mut {};", local(*to)).unwrap();
                    }
                    self.stmts(body, pad + 1, out);
                    writeln!(out, "{gap}    {} = v;\n{gap}}}", if *borrows { "*r" } else { local(*to) }).unwrap();
                }
                Stmt::Choose(k, n) => writeln!(out, "{gap}{}", look.choose(local(*k), *n)).unwrap(),
                Stmt::Aux(e) => writeln!(out, "{gap}aux {{ {} }}", look.tell(&expr(*e))).unwrap(),
                Stmt::AuxAssert(c) => writeln!(out, "{gap}aux {{ assert!({}); }}", cond(*c)).unwrap(),
                Stmt::Assert(c) => writeln!(out, "{gap}assert!({});", cond(*c)).unwrap(),
                Stmt::Store(w, e) => writeln!(out, "{gap}{}", look.store(*w, &expr(*e))).unwrap(),
                Stmt::Load(k, w) => writeln!(out, "{gap}{}", look.load(local(*k), *w)).unwrap(),
                Stmt::Send => writeln!(out, "{gap}send to r: Msg::Go;").unwrap(),
                Stmt::Lock(lock, until, put, body) => {
                    let until = until.map_or(String::new(), |n| format!(" until *v{lock} == {}", look.number(n)));
                    writeln!(out, "{gap}lock v{lock} = {}{until} {{", LOCKS[*lock]).unwrap();
                    if let Some(n) = put {
                        writeln!(out, "{gap}    *v{lock} = {};", look.number(*n)).unwrap();
                    }
                    self.stmts(body, pad + 1, out);
                    writeln!(out, "{gap}}}").unwrap();
                }
                Stmt::If(c, then, otherwise) => {
                    writeln!(out, "{gap}if {} {{", cond(*c)).unwrap();
                    self.stmts(then, pad + 1, out);
                    if !otherwise.is_empty() {
                        writeln!(out, "{gap}}} else {{").unwrap();
                        self.stmts(otherwise, pad + 1, out);
                    }
                    writeln!(out, "{gap}}}").unwrap();
                }
                Stmt::Loop(body) => {
                    writeln!(out, "{gap}loop {{").unwrap();
                    self.stmts(body, pad + 1, out);
                    writeln!(out, "{gap}    break;\n{gap}}}").unwrap();
                }
                Stmt::Catch(body, then) => {
                    writeln!(out, "{gap}{{\n{gap}    let caught = std::panic::catch_unwind(|| {{").unwrap();
                    self.stmts(body, pad + 2, out);
                    writeln!(out, "{gap}    }});\n{gap}    if caught.is_err() {{").unwrap();
                    self.stmts(then, pad + 2, out);
                    writeln!(out, "{gap}    }}\n{gap}}}").unwrap();
                }
                Stmt::Panic(c) => writeln!(out, "{gap}if {} {{ panic!(\"stop\"); }}", cond(*c)).unwrap(),
                Stmt::Break => writeln!(out, "{gap}break;").unwrap(),
                Stmt::Label => writeln!(out, "{gap}label here;").unwrap(),
                Stmt::Continue => writeln!(out, "{gap}continue;").unwrap(),
            }
        }
    }

    /// The same program with its two locks in one array, which each process indexes with a local that
    /// it changes as soon as it has the lock.
    pub fn arrays(&self) -> String {
        let mut out = String::new();
        for line in self.source().lines() {
            let code = line.trim_start();
            let gap = &line[..line.len() - code.len()];
            let lock = LOCKS.iter().enumerate().find_map(|(k, name)| Some((k, code.strip_prefix(&format!("lock v{k} = {name}"))?)));
            if let Some((k, rest)) = lock {
                writeln!(out, "{gap}at = {k};\n{gap}lock v{k} = bank[at]{rest}\n{gap}    at = {};", 1 - k).unwrap();
            } else if code == "shared m: Mutex<u8> = 0;" {
                out.push_str("shared bank: [Mutex<u8>; 2] = [0, 0];\n");
            } else if code != "shared k: Mutex<u8> = 0;" {
                writeln!(out, "{line}").unwrap();
            }
            if code == "let mut b: u8 = 0;" {
                writeln!(out, "{gap}let mut at: usize = 0;").unwrap();
            }
        }
        out
    }

    pub fn source(&self) -> String {
        let look = &self.look;
        let mut out = String::from(if self.unwinds { "#![panic(unwind)]\nuse std::sync::Mutex;\n" } else { "use std::sync::Mutex;\n" });
        for lock in LOCKS {
            writeln!(out, "shared {lock}: Mutex<{}> = {};", look.ty, look.literal(look.starts().locked)).unwrap();
        }
        out.push_str(&look.items(false));
        if let Some((ghost, word)) = self.receiver {
            let store = word.map_or(String::new(), |n| format!(" store {} = {};", look.word(1), look.number(n)));
            let tell = look.tell(&look.number(ghost));
            writeln!(out, "#[derive(Clone, Copy)]\nenum Msg {{ Go }}\nproc r daemon mailbox<Msg> {{ loop {{ receive {{ Msg::Go => {{ aux {{ {tell} }}{store} }} }} }} }}").unwrap();
        }
        for (n, body) in self.procs.iter().enumerate() {
            write!(out, "proc p{n} {{\n{}", look.locals()).unwrap();
            self.stmts(body, 1, &mut out);
            out.push_str("}\n");
        }
        for (n, claim) in self.claims.iter().enumerate() {
            let atoms: Vec<String> = claim.iter().map(|a| match a {
                Atom::Is(c) => cond(look, *c),
                Atom::Sent(said) => format!("{}sent(Msg::Go)", if *said { "" } else { "!" }),
                Atom::At(p, said) => format!("{}p{p}[0].at(here)", if *said { "" } else { "!" }),
            }).collect();
            let by = named(n, self.claims.len(), out.len());
            writeln!(out, "invariant c{n}{by}: {};", atoms.join(" || ")).unwrap();
        }
        out
    }
}

impl State {
    fn says(&self, codes: &[Vec<Code>], atom: &Atom) -> bool {
        match atom {
            Atom::Is(c) => self.holds(0, *c),
            Atom::Sent(said) => self.sent == *said,
            Atom::At(p, said) => self.stands(*p, &codes[*p]) == *said,
        }
    }

    /// Does the one thing at the start of the process's step, if it can.
    fn act(&mut self, me: usize, code: &[Code]) -> bool {
        let Some(first) = code.get(self.at[me]) else { return false };
        match *first {
            Code::Load(k, w) => self.own[me][k] = self.words[w],
            Code::Store(w, e) => self.words[w] = self.value(me, e),
            Code::Send => {
                self.sent = true;
                self.waiting += 1;
            }
            Code::Receive if self.waiting == 0 => return false,
            Code::Receive => self.waiting -= 1,
            Code::Lock(l, until) => {
                if self.held[l] || until.is_some_and(|n| self.data[l] != n) {
                    return false;
                }
                self.held[l] = true;
            }
            Code::Unlock(l) => self.held[l] = false,
            _ => {}
        }
        self.at[me] += 1;
        true
    }

    /// Whether process `p` is at its label. What a region did last belongs to the step of its release, so
    /// from there on the process stands at whatever comes next.
    fn stands(&self, p: usize, code: &[Code]) -> bool {
        let mut at = self.at[p];
        if matches!(code.get(at), Some(Code::Unlock(_) | Code::After)) {
            for _ in code {
                match code.get(at) {
                    Some(Code::Unlock(_) | Code::After) => at += 1,
                    Some(Code::Jump(to)) => at = *to,
                    _ => break,
                }
            }
        }
        matches!(code.get(at), Some(Code::Here))
    }

    /// Runs up to the next step, once for each value of each choice, and adds where that `ends`.
    /// Returns whether no assertion failed.
    fn go_on(mut self, me: usize, code: &[Code], after: bool, ends: &mut Vec<State>) -> bool {
        while let Some(next) = code.get(self.at[me]) {
            if next.begins() && (after || !matches!(next, Code::After | Code::Unlock(_))) {
                break;
            }
            self.at[me] += 1;
            match *next {
                Code::Put(l, n) => self.data[l] = n,
                Code::Unlock(l) => self.held[l] = false,
                Code::Set(k, e) => self.own[me][k] = self.value(me, e),
                Code::Both(a, b) => self.own[me] = [self.value(me, a), self.value(me, b), self.own[me][2]],
                Code::Hold(from) => self.own[me][2] = self.own[me][from],
                Code::Give(to) => self.own[me][to] = std::mem::take(&mut self.own[me][2]),
                Code::Choose(k, n) => {
                    let mut fine = true;
                    for value in 0..n {
                        let mut one = self.clone();
                        one.own[me][k] = value;
                        fine &= one.go_on(me, code, after, ends);
                    }
                    return fine;
                }
                Code::Aux(e) => {
                    self.ghost = self.value(me, e);
                    if let Some(second) = self.told {
                        let Some(now) = told(second, self.ghost) else { return false };
                        self.told = Some(now);
                    }
                }
                Code::Assert(c) if !self.holds(me, c) => return false,
                Code::Unless(c, to) if !self.holds(me, c) => self.at[me] = to,
                Code::Jump(to) => self.at[me] = to,
                _ => {}
            }
        }
        ends.push(self);
        true
    }
}

fn local(k: usize) -> &'static str {
    ["a", "b"][k]
}

fn name(look: &Look, of: Name) -> String {
    match of {
        Name::Own(k) => local(k).to_owned(),
        Name::Of(p, k) => format!("p{p}[0].{}", local(k)),
        Name::Word(w) => look.word(w).to_owned(),
        Name::Ghost => look.ghost().to_owned(),
    }
}

fn expr(look: &Look, e: Expr) -> String {
    match e {
        Expr::Num(n) => look.number(n),
        Expr::Is(of) => name(look, of),
        Expr::Next(k) => look.next(local(k)),
    }
}

fn cond(look: &Look, Cond(of, op, n): Cond) -> String {
    look.compare(&name(look, of), op, n)
}

/// What claim `n` of `count` names after `by`. Half of them name nothing, so that each may use every other.
fn named(n: usize, count: usize, written: usize) -> String {
    match (written + n) % 4 {
        0 if count > 1 => format!(" by c{}", (n + 1) % count),
        1 => " by ()".into(),
        _ => String::new(),
    }
}
