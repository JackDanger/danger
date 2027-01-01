//! Random programs that put quantifiers over ranges, and literals whose type their use decides, in
//! every place an expression may stand: a step, an assertion, a constraint, a claim, and under each
//! operator there. What is true of one place may be false of the next, where the same
//! approximation errs on the other side.

use super::programs::Rng;
use std::collections::{HashSet, VecDeque};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Term {
    X,
    Y,
    /// The local that a step reads into.
    V,
    M,
    N,
    J,
    Number(u64),
    /// The element at `j` of the array of bytes.
    Elem,
    /// That and one more, which may overflow.
    Next,
    /// The byte that process `j` holds, and one more.
    Held,
    HeldNext,
    /// The byte that a step holds and `j`, which may overflow.
    Moved,
    /// How many processes there are.
    Procs,
}

#[derive(Clone, Debug)]
enum Cond {
    Flag,
    Compare(Term, &'static str, Term),
    /// One of two literals, moved left by a number, compared with a term.
    Pick(Box<Cond>, u64, u64, u64, Term),
    /// A literal moved by a term and a number, compared with a term, or with a literal: the `i32` that
    /// Rust gives both then. It may be one of two literals.
    Slide { n: u64, or: Option<(Box<Cond>, u64)>, left: bool, by: Term, more: u64, to: Term },
    Not(Box<Cond>),
    Both(Box<Cond>, Box<Cond>),
    Either(Box<Cond>, Box<Cond>),
    If(Box<Cond>, Box<Cond>, Box<Cond>),
    /// Named before it is used, and then negated.
    Named(Box<Cond>),
    /// Turned into a number and compared with 0.
    Cast(Box<Cond>),
    /// Every, or some, member of `0..end`, written as a quantifier or as a method.
    Each { all: bool, method: bool, end: Term, body: Box<Cond> },
}

#[derive(Clone, Debug)]
enum Step {
    Load(bool),
    Hold,
    Store(bool, u64),
    Pick(Cond, u64, u64),
    When(Cond, u64),
    Unless(Cond, u64),
    Keep(Cond),
    Count(Cond),
    Assert(Cond),
    Write(u64, u64),
}

/// What some run does.
#[derive(Debug, Default)]
pub struct Reached {
    /// Which claims are false, or panic, in some state.
    pub broken: Vec<bool>,
    pub panic: bool,
    pub overflow: bool,
}

impl Reached {
    fn ends(&mut self, why: &Ended) {
        self.panic |= *why == Ended::Panic;
        self.overflow |= *why == Ended::Overflow;
    }
}

pub struct Placed {
    start: [u64; 2],
    byte: u64,
    constraint: Cond,
    steps: Vec<Step>,
    claims: Vec<Cond>,
    /// Whether there are `N` processes, or two.
    many: bool,
    /// Whether the params have limits, and each use of one counts up to it in a loop.
    looped: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Step,
    Claim,
    Constraint,
}

/// Why an evaluation has no value: a run ends there.
#[derive(PartialEq)]
enum Ended {
    Overflow,
    Panic,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    words: [u64; 2],
    flag: bool,
    bytes: Vec<u64>,
    /// Where each process is, from 0 before it starts, and its word and byte.
    procs: Vec<(usize, u64, u64)>,
    /// Whether a process has panicked, and whether one has overflowed. The others go on.
    ended: [bool; 2],
}

struct Env<'s> {
    state: &'s State,
    v: u64,
    h: u64,
    m: u64,
    j: u64,
}

impl Term {
    fn text(self) -> String {
        match self {
            Term::X => "x".into(),
            Term::Y => "y".into(),
            Term::V => "v".into(),
            Term::M => "MM".into(),
            Term::N => "NN".into(),
            Term::J => "j".into(),
            Term::Number(n) => n.to_string(),
            Term::Elem => "a[j]".into(),
            Term::Next => "a[j] + 1".into(),
            Term::Held => "p[j].h".into(),
            Term::HeldNext => "p[j].h + 1".into(),
            Term::Moved => "h + j".into(),
            Term::Procs => "PROCS".into(),
        }
    }

    fn value(self, env: &Env<'_>) -> Result<u64, Ended> {
        Ok(match self {
            Term::X => env.state.words[0],
            Term::Y => env.state.words[1],
            Term::V => env.v,
            Term::M => env.m,
            Term::N => env.state.bytes.len() as u64,
            Term::J => env.j,
            Term::Number(n) => n,
            Term::Elem => env.byte()?,
            Term::Next => byte(env.byte()? + 1)?,
            Term::Held => env.held()?,
            Term::HeldNext => byte(env.held()? + 1)?,
            Term::Moved => byte(env.h + env.j)?,
            Term::Procs => env.state.procs.len() as u64,
        })
    }
}

fn byte(n: u64) -> Result<u64, Ended> {
    if n < 256 { Ok(n) } else { Err(Ended::Overflow) }
}

impl Env<'_> {
    fn byte(&self) -> Result<u64, Ended> {
        self.state.bytes.get(self.j as usize).copied().ok_or(Ended::Panic)
    }

    fn held(&self) -> Result<u64, Ended> {
        self.state.procs.get(self.j as usize).map(|p| p.2).ok_or(Ended::Panic)
    }
}

fn compare(op: &str, a: u64, b: u64) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        _ => a > b,
    }
}

impl Cond {
    fn quantifies(&self) -> bool {
        let text = self.text();
        ["forall", "exists", ".all(", ".any("].iter().any(|q| text.contains(q))
    }

    fn random(rng: &mut Rng, place: Place, deep: usize) -> Cond {
        let word = |rng: &mut Rng| match place {
            Place::Step => rng.pick(&[Term::V, Term::V, Term::M, Term::N]),
            Place::Claim => rng.pick(&[Term::X, Term::Y, Term::X, Term::Y, Term::M]),
            Place::Constraint => rng.pick(&[Term::M, Term::N]),
        };
        let small = |rng: &mut Rng| Term::Number(rng.pick(&[0, 1, 1, 2, 3]));
        let inner = |rng: &mut Rng| Box::new(Cond::random(rng, place, deep - 1));
        match if deep == 0 { 0 } else { rng.below(20) } {
            0..=2 if place == Place::Claim && rng.chance(20) => Cond::Flag,
            0..=2 => Cond::Compare(word(rng), rng.pick(&["==", "!=", "<", "<=", ">"]), small(rng)),
            3 => Cond::Pick(inner(rng), rng.pick(&[0, 1, 2]), rng.pick(&[1, 3, 100]), rng.pick(&[0, 0, 1]), word(rng)),
            18 | 19 => {
                let (more, to) = if rng.chance(40) { (rng.pick(&[0, 0, 29, 30]), small(rng)) } else { (rng.pick(&[0, 0, 61, 62]), word(rng)) };
                let or = rng.chance(40).then(|| (inner(rng), rng.pick(&[0, 1, 3])));
                Cond::Slide { n: rng.pick(&[0, 1, 1, 2, 5]), or, left: rng.chance(70), by: word(rng), more, to }
            }
            4 | 5 => Cond::Not(inner(rng)),
            6 => Cond::Both(inner(rng), inner(rng)),
            7 | 8 => Cond::Either(inner(rng), inner(rng)),
            9 => Cond::If(inner(rng), inner(rng), inner(rng)),
            10 if place == Place::Claim => Cond::Named(inner(rng)),
            11 => Cond::Cast(inner(rng)),
            _ => {
                let (on, end) = match rng.below(if place == Place::Claim { 10 } else { 5 }) {
                    0 if place == Place::Step => (Term::Moved, Term::Number(rng.pick(&[1, 2, 3]))),
                    0 => (Term::J, Term::Number(3)),
                    1..=4 => (Term::J, word(rng)),
                    5 | 6 => (rng.pick(&[Term::Elem, Term::Elem, Term::Next]), Term::N),
                    7 => (rng.pick(&[Term::Elem, Term::Next]), Term::Number(2)),
                    _ => (rng.pick(&[Term::Held, Term::Held, Term::HeldNext]), Term::Procs),
                };
                let to = match on {
                    Term::J if rng.chance(40) => word(rng),
                    Term::J => small(rng),
                    _ => Term::Number(rng.pick(&[0, 1, 2, 254, 255])),
                };
                let mut body = Cond::Compare(on, rng.pick(&["==", "==", "!=", "<", "<="]), to);
                if rng.chance(25) {
                    let other = if on == Term::Moved { Cond::Compare(Term::J, "==", Term::Number(rng.pick(&[0, 1]))) } else if rng.chance(30) { *inner(rng) } else { Cond::Compare(word(rng), "==", small(rng)) };
                    body = if rng.chance(50) { Cond::Either(Box::new(other), Box::new(body)) } else { Cond::Either(Box::new(body), Box::new(other)) };
                }
                Cond::Each { all: rng.chance(50), method: place == Place::Step || rng.chance(50), end, body: Box::new(body) }
            }
        }
    }

    fn text(&self) -> String {
        match self {
            Cond::Flag => "b".into(),
            Cond::Compare(a, op, b) => format!("({}) {op} ({})", a.text(), b.text()),
            Cond::Pick(c, a, b, by, t) => {
                let picked = format!("(if {} {{ {a} }} else {{ {b} }})", c.text());
                let moved = if *by == 0 { picked } else { format!("({picked} << {by})") };
                format!("({moved} == ({}))", t.text())
            }
            Cond::Slide { n, or, left, by, more, to } => {
                let n = or.as_ref().map_or(n.to_string(), |(c, m)| format!("(if {} {{ {n} }} else {{ {m} }})", c.text()));
                format!("(({n} {} (({}) + {more})) == ({}))", if *left { "<<" } else { ">>" }, by.text(), to.text())
            }
            Cond::Not(c) => format!("!({})", c.text()),
            Cond::Both(a, b) => format!("(({}) && ({}))", a.text(), b.text()),
            Cond::Either(a, b) => format!("(({}) || ({}))", a.text(), b.text()),
            Cond::If(c, a, b) => format!("(if {} {{ {} }} else {{ {} }})", c.text(), a.text(), b.text()),
            Cond::Named(c) => format!("{{ let ok: bool = {}; !ok }}", c.text()),
            Cond::Cast(c) => format!("((({}) as u8) == 0)", c.text()),
            Cond::Each { all, method, end, body } => {
                let end = match end {
                    Term::N if body.reads() => "N".to_owned(),
                    Term::Number(n) if body.moves() => format!("{n}u8"),
                    end => end.text(),
                };
                match (all, method) {
                    (true, true) => format!("(0..({end})).all(|j| {})", body.text()),
                    (false, true) => format!("(0..({end})).any(|j| {})", body.text()),
                    (true, false) => format!("(forall j in 0..({end}) {{ {} }})", body.text()),
                    (false, false) => format!("(exists j in 0..({end}) {{ {} }})", body.text()),
                }
            }
        }
    }

    /// Whether it reads the array, whose indexes have a type of their own.
    fn reads(&self) -> bool {
        match self {
            Cond::Compare(a, _, _) => matches!(a, Term::Elem | Term::Next),
            Cond::Either(a, b) => a.reads() || b.reads(),
            _ => false,
        }
    }

    fn moves(&self) -> bool {
        match self {
            Cond::Compare(a, _, _) => *a == Term::Moved,
            Cond::Either(a, b) => a.moves() || b.moves(),
            _ => false,
        }
    }

    fn holds(&self, env: &Env<'_>) -> Result<bool, Ended> {
        Ok(match self {
            Cond::Flag => env.state.flag,
            Cond::Compare(a, op, b) => compare(op, a.value(env)?, b.value(env)?),
            Cond::Pick(c, a, b, by, t) => (if c.holds(env)? { *a } else { *b }) << by == t.value(env)?,
            Cond::Slide { n, or, left, by, more, to } => {
                let n = match or {
                    Some((c, m)) if !c.holds(env)? => m,
                    _ => n,
                };
                let narrow = matches!(to, Term::Number(_));
                let (by, to) = (by.value(env)? + more, to.value(env)?);
                if by >= if narrow { 32 } else { 64 } {
                    return Err(Ended::Overflow);
                }
                let moved = if *left { n << by } else { n >> by };
                if narrow { moved as i32 == to as i32 } else { moved == to }
            }
            Cond::Not(c) | Cond::Named(c) | Cond::Cast(c) => !c.holds(env)?,
            Cond::Both(a, b) => a.holds(env)? && b.holds(env)?,
            Cond::Either(a, b) => a.holds(env)? || b.holds(env)?,
            Cond::If(c, a, b) => if c.holds(env)? { a.holds(env)? } else { b.holds(env)? },
            Cond::Each { all, end, body, .. } => {
                for j in 0..end.value(env)? {
                    if body.holds(&Env { j, ..*env })? != *all {
                        return Ok(!all);
                    }
                }
                *all
            }
        })
    }
}

impl Step {
    fn random(rng: &mut Rng) -> Step {
        let small = |rng: &mut Rng| rng.pick(&[0, 1, 2, 3]);
        let cond = |rng: &mut Rng| {
            let deep = 1 + rng.below(2);
            Cond::random(rng, Place::Step, deep)
        };
        match rng.below(14) {
            12 | 13 => Step::Hold,
            0 | 1 => Step::Load(rng.chance(70)),
            2 => Step::Store(rng.chance(50), small(rng)),
            3 => Step::Pick(cond(rng), small(rng), small(rng)),
            4 | 5 => Step::When(cond(rng), small(rng)),
            6 => Step::Unless(cond(rng), small(rng)),
            7 => Step::Keep(cond(rng)),
            8 => Step::Count(cond(rng)),
            9 => Step::Assert(cond(rng)),
            _ => Step::Write(rng.below(2) as u64, rng.pick(&[0, 1, 254, 255])),
        }
    }

    fn text(&self) -> String {
        match self {
            Step::Hold => "h = load a[0];".into(),
            Step::Load(first) => format!("v = load {};", if *first { "x" } else { "y" }),
            Step::Store(first, n) => format!("store {} = {n};", if *first { "x" } else { "y" }),
            Step::Pick(c, a, b) => format!("store y = if {} {{ {a} }} else {{ {b} }};", c.text()),
            Step::When(c, n) => format!("if {} {{ store y = {n}; }}", c.text()),
            Step::Unless(c, n) => format!("k = {}; if !k {{ store y = {n}; }}", c.text()),
            Step::Keep(c) => format!("store b = {};", c.text()),
            Step::Count(c) => format!("store y = ({}) as u64;", c.text()),
            Step::Assert(c) => format!("assert!({});", c.text()),
            Step::Write(at, n) => format!("if {at} < N {{ store a[{at}] = {n}; }}"),
        }
    }

    fn run(&self, state: &mut State, at: usize, m: u64) -> Result<(), Ended> {
        let before = state.clone();
        let env = Env { state: &before, v: before.procs[at].1, h: before.procs[at].2, m, j: 0 };
        match self {
            Step::Hold => state.procs[at].2 = state.bytes[0],
            Step::Load(first) => state.procs[at].1 = state.words[usize::from(!first)],
            Step::Store(first, n) => state.words[usize::from(!first)] = *n,
            Step::Pick(c, a, b) => state.words[1] = if c.holds(&env)? { *a } else { *b },
            Step::When(c, n) if c.holds(&env)? => state.words[1] = *n,
            Step::Unless(c, n) if !c.holds(&env)? => state.words[1] = *n,
            Step::When(..) | Step::Unless(..) => {}
            Step::Keep(c) => state.flag = c.holds(&env)?,
            Step::Count(c) => state.words[1] = u64::from(c.holds(&env)?),
            Step::Assert(c) => return if c.holds(&env)? { Ok(()) } else { Err(Ended::Panic) },
            Step::Write(k, n) => if let Some(byte) = state.bytes.get_mut(*k as usize) { *byte = *n },
        }
        Ok(())
    }
}

impl Placed {
    /// Where process `at` stops next if it goes on from step `k`: before a step that does something
    /// to shared state, or past the last. What it computes on the way belongs to the step before, so
    /// if that ends the run, no one sees what the step before did.
    fn next(&self, state: &State, at: usize, m: u64, mut k: usize) -> Result<usize, Ended> {
        let env = Env { state, v: state.procs[at].1, h: state.procs[at].2, m, j: 0 };
        while let Some(step) = self.steps.get(k) {
            let stops = match step {
                Step::When(c, _) => c.holds(&env)?,
                Step::Unless(c, _) => !c.holds(&env)?,
                Step::Write(n, _) => (*n as usize) < state.bytes.len(),
                Step::Assert(c) if c.holds(&env)? => false,
                Step::Assert(_) => return Err(Ended::Panic),
                _ => true,
            };
            if stops {
                break;
            }
            k += 1;
        }
        Ok(k + 1)
    }

    pub fn random(rng: &mut Rng) -> Placed {
        let constraint = if rng.chance(40) { Cond::random(rng, Place::Constraint, 2) } else { Cond::Compare(Term::N, "<", Term::Number(9)) };
        let steps = (0..1 + rng.below(4)).map(|_| Step::random(rng)).collect();
        let claims = (0..1 + rng.below(3))
            .map(|_| {
                let deep = rng.below(4);
                Cond::random(rng, Place::Claim, deep)
            })
            .collect();
        Placed { start: [rng.pick(&[0, 1, 2, 3]), rng.pick(&[0, 1])], byte: rng.pick(&[0, 1, 254]), constraint, steps, claims, many: rng.chance(50), looped: rng.chance(35) }
    }

    pub fn source(&self) -> String {
        let mut out = format!(
            "param N: usize = 2;\nparam M: u64 = 1;\nmodel {{ constraint N > 0; constraint {};LIMITS }}\nshared x: u64 = {};\nshared y: u64 = {};\nshared b: bool = false;\nshared a: [u8; N] = [{}; N];\n\
             proc p[w in 0..PROCS] {{\n    let mut v: u64 = 0;\n    let mut h: u8 = 0;\n    let mut k: bool = false;\n",
            self.constraint.text(),
            self.start[0],
            self.start[1],
            self.byte
        );
        for step in &self.steps {
            writeln!(out, "    {}", step.text()).unwrap();
        }
        out.push_str("}\n");
        for (k, text) in self.claims.iter().map(Cond::text).enumerate() {
            writeln!(out, "invariant c{k}: {text};").unwrap();
        }
        let (limits, m, n) = if self.looped { (" constraint N < 9; constraint M <= 5;", "reach(M)", "turns(N as u64)") } else { ("", "M", "N as u64") };
        if self.looped {
            out.push_str("fn turns(n: u64) -> u64 { let mut c: u64 = 0; for i in 0..n { if i == 40 { break; } c += 1; } c }\n");
            out.push_str("fn reach(n: u64) -> u64 { let mut i: u64 = 0; loop { if i >= n { return i; } i += 1; } }\n");
        }
        out.replace("PROCS", if self.many { "N" } else { "2" }).replace("LIMITS", limits).replace("MM", m).replace("NN", n)
    }

    /// Whether the params may have these values.
    fn allows(&self, n: usize, m: u64) -> bool {
        let state = State { words: [0, 0], flag: false, bytes: vec![0; n], procs: Vec::new(), ended: [false; 2] };
        (!self.looped || n < 9 && m <= 5) && self.constraint.holds(&Env { state: &state, v: 0, h: 0, m, j: 0 }).unwrap_or(false)
    }

    pub fn starts(&self) -> bool {
        self.allows(2, 1)
    }

    /// How some run contradicts each claim, with the params at the model's values or at any small
    /// ones. A process may panic or overflow between a write and its next stop. What it wrote stands
    /// all the same, and the others go on. A claim that panics is broken.
    pub fn broken(&self, pinned: bool) -> Vec<Broken> {
        let mut broken = vec![Broken::default(); self.claims.len()];
        for (n, m) in (1..=3).flat_map(|n| (0..=4).map(move |m| (n, m))) {
            if !self.allows(n, m) || pinned && (n, m) != (2, 1) {
                continue;
            }
            let start = State { words: self.start, flag: false, bytes: vec![self.byte; n], procs: vec![(0, 0, 0); if self.many { n } else { 2 }], ended: [false; 2] };
            let mut seen = HashSet::from([start.clone()]);
            let mut left = VecDeque::from([start]);
            while let Some(state) = left.pop_front() {
                let mut state = state;
                // Only a proof up to the first overflow looks at this.
                state.ended[1] |= self.spills(&state, m, true);
                let state = state;
                for (claim, broken) in self.claims.iter().zip(&mut broken) {
                    match claim.holds(&Env { state: &state, v: 0, h: 0, m, j: 0 }) {
                        Ok(true) => {}
                        Ok(false) | Err(Ended::Panic) => broken.after(state.ended),
                        Err(Ended::Overflow) => broken.after([state.ended[0], true]),
                    }
                }
                for at in 0..state.procs.len() {
                    let mut next = state.clone();
                    let place = state.procs[at].0;
                    let ran = match place.checked_sub(1).map(|k| self.steps.get(k)) {
                        None => Ok(()),
                        Some(Some(step)) => step.run(&mut next, at, m),
                        Some(None) => continue,
                    };
                    next.procs[at].0 = match ran.and_then(|()| self.next(&next, at, m, place)) {
                        Ok(place) => place,
                        Err(why) => {
                            next.ended[usize::from(why == Ended::Overflow)] = true;
                            self.steps.len() + 1
                        }
                    };
                    if seen.insert(next.clone()) {
                        left.push_back(next);
                    }
                }
            }
        }
        broken
    }

    /// Whether evaluating a claim overflows, which ends what "up to the first overflow" covers. A claim
    /// with a quantifier counts only for a proof that is `given` the absence of overflows.
    fn spills(&self, state: &State, m: u64, given: bool) -> bool {
        let mut counted = self.claims.iter().filter(|c| given || !c.quantifies());
        counted.any(|c| c.holds(&Env { state, v: 0, h: 0, m, j: 0 }) == Err(Ended::Overflow))
    }

    /// What some run does, with the params at the model's values or at any small ones. A run ends
    /// where a step overflows or panics, and unless it `goes_on`, where a claim does. A claim that
    /// panics is broken. `given` says whether the proof holds only up to the first overflow.
    pub fn reached(&self, pinned: bool, goes_on: bool, given: bool) -> Reached {
        let mut reached = Reached { broken: vec![false; self.claims.len()], ..Reached::default() };
        for (n, m) in (1..=3).flat_map(|n| (0..=4).map(move |m| (n, m))) {
            if !self.allows(n, m) || pinned && (n, m) != (2, 1) {
                continue;
            }
            let start = State { words: self.start, flag: false, bytes: vec![self.byte; n], procs: vec![(0, 0, 0); if self.many { n } else { 2 }], ended: [false; 2] };
            let mut seen = HashSet::from([start.clone()]);
            let mut left = VecDeque::from([start]);
            while let Some(state) = left.pop_front() {
                let mut ends = false;
                let spilled = !goes_on && self.spills(&state, m, given);
                for (k, claim) in self.claims.iter().enumerate() {
                    match claim.holds(&Env { state: &state, v: 0, h: 0, m, j: 0 }) {
                        Ok(holds) => reached.broken[k] |= !holds && !spilled,
                        Err(why) => {
                            reached.broken[k] |= why == Ended::Panic && !spilled;
                            if why == Ended::Overflow || !spilled {
                                reached.ends(&why);
                            }
                            ends = !goes_on;
                        }
                    }
                }
                for at in (0..state.procs.len()).filter(|_| !ends) {
                    let mut next = state.clone();
                    let place = state.procs[at].0;
                    let ran = match place.checked_sub(1).map(|k| self.steps.get(k)) {
                        None => Ok(()),
                        Some(Some(step)) => step.run(&mut next, at, m),
                        Some(None) => continue,
                    };
                    next.procs[at].0 = match ran.and_then(|()| self.next(&next, at, m, place)) {
                        Ok(place) => place,
                        Err(why) => {
                            reached.ends(&why);
                            continue;
                        }
                    };
                    if seen.insert(next.clone()) {
                        left.push_back(next);
                    }
                }
            }
        }
        reached
    }
}

/// The ways in which runs contradict a claim: for each, whether a process had panicked by then, and
/// whether one, or the claim, had overflowed.
#[derive(Clone, Debug, Default)]
pub struct Broken(Vec<[bool; 2]>);

impl Broken {
    fn after(&mut self, ended: [bool; 2]) {
        if !self.0.contains(&ended) {
            self.0.push(ended);
        }
    }

    pub fn somehow(&self) -> bool {
        !self.0.is_empty()
    }

    /// Whether a run contradicts the claim that a proof does not except. `given` says whether the
    /// proof holds only up to the first panic, and only up to the first overflow.
    pub fn despite(&self, given: [bool; 2]) -> bool {
        self.0.iter().any(|ended| !(ended[0] && given[0] || ended[1] && given[1]))
    }
}
