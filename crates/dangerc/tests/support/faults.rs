//! Random variations on small protocols that wait, lock, index, divide and assert, each with its
//! own exhaustive run, so a test can hold every built-in claim that `--prove` settles against
//! what the program does with several numbers of processes.

use super::programs::Rng;
use std::collections::HashSet;
use std::fmt::Write;

const WORDS: [&str; 3] = ["x", "y", "z"];
const LOCALS: [&str; 2] = ["t", "u"];
/// The names of the claims.
pub const CLAIMS: [&str; 2] = ["claim", "other"];
const LOCKS: [&str; 2] = ["m", "k"];
const TABLE: [u8; 3] = [0, 2, 1];
/// The value of `N` in the model.
pub const MODEL: u8 = 2;

#[derive(Clone, Copy, Debug)]
enum Val {
    Num(u8),
    Local(usize),
    Next(usize),
    Count,
}

type Test = (&'static str, Val);

#[derive(Clone, Debug)]
enum Stmt {
    Set(usize, Val),
    Load(usize, usize),
    Fetch(Option<usize>, usize, char, u8),
    Store(usize, Val),
    Cas(usize, u8, u8),
    Until(usize, Test),
    Lock(usize, Vec<Stmt>),
    Assert(usize, Test),
    /// An assertion whose message takes one from the other local.
    Explain(usize, Test),
    /// Prints a local less one, which only a build does.
    Log(usize),
    Index(usize, usize),
    Divide(usize, usize),
    Choose(usize, u8),
    If(usize, Test, Vec<Stmt>),
    Break(usize, Test),
    Loop(Vec<Stmt>),
    Here,
    /// Whether a search finds something, by the sum of the other local and a number.
    Find(usize, Search),
}

/// `any` or `all` over 0, 1 and 2, which stops at one of them and adds at those before it.
#[derive(Clone, Copy, Debug)]
struct Search {
    all: bool,
    stop: u8,
    by: u8,
}

impl Search {
    fn random(rng: &mut Rng) -> Self {
        Self {
            all: rng.chance(50),
            stop: rng.below(4) as u8,
            by: rng.pick(&[1, 253, 254, 255]),
        }
    }

    fn text(self, word: &str, range: &str) -> String {
        let Search { all, stop, by } = self;
        if all {
            format!("{range}.all(|j| j != {stop} && {word} + {by} > {word})")
        } else {
            format!("{range}.any(|j| j == {stop} || {word} + {by} < {word})")
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Claim {
    /// A sum that is larger unless it wraps.
    Rise(usize, u8),
    /// A search that may stop before it adds.
    Find(usize, Search),
    /// The same through a process of the first set, if any number of them may run.
    Among(usize, Search),
    /// A function that panics above the number.
    Check(usize, u8),
    Word(usize, &'static str, u8),
    /// A sum that may overflow while the claim is evaluated.
    Next(usize, u8),
    /// At most one process of the first set is at the label.
    Apart,
    /// How many processes of the first set are at the label, against a number.
    Few(&'static str, u8),
    /// How many are not, against a word.
    Rest(&'static str, usize),
}

/// Arithmetic outside the steps, which can overflow before the first one.
#[derive(Clone, Copy, Debug)]
enum Opening {
    /// An array of this length whose last word is the largest: `(k / (len / 5)) + by`.
    Array(u16, u8),
    /// Processes numbered up to `N` less this.
    Range(u8),
    /// A limit on `N` that adds this to it.
    Constraint(u8),
}

impl Opening {
    fn overflows(self, count: u8) -> bool {
        match self {
            Opening::Array(len, by) => ((len - 1) / (len / 5)) as u8 > 255 - by,
            Opening::Range(less) => count < less,
            Opening::Constraint(more) => count > 255 - more,
        }
    }
}

#[derive(Clone, Debug)]
struct Set {
    symbolic: bool,
    daemon: bool,
    body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub struct Program {
    init: [u8; 3],
    sets: Vec<Set>,
    claims: [Claim; 2],
    opening: Option<Opening>,
    /// Any number of processes raise a word of 64 bits that nothing else reads.
    wide: bool,
}

/// What some run does.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Seen {
    pub panic: bool,
    pub overflow: bool,
    /// An overflow that only a build reaches, in code that the checker skips.
    pub unseen: bool,
    pub deadlock: bool,
    /// Which claims are false in some state.
    pub broken: [bool; 2],
    /// The limit ended the search.
    pub cut: bool,
}

fn protocol(rng: &mut Rng) -> Vec<Vec<Stmt>> {
    use Stmt::*;
    let is = |v| ("==", v);
    match rng.below(11) {
        0 => vec![vec![Loop(vec![
            Fetch(Some(0), 0, '+', 1),
            Until(1, is(Val::Local(0))),
            Here,
            Fetch(None, 1, '+', 1),
        ])]],
        1 => vec![vec![
            Fetch(Some(0), 0, '+', 1),
            Until(1, is(Val::Local(0))),
            Here,
            Fetch(None, 1, '+', 1),
        ]],
        2 => vec![vec![Loop(vec![
            Until(0, is(Val::Num(0))),
            Fetch(Some(0), 0, '|', 1),
            If(0, is(Val::Num(0)), vec![Here, Store(0, Val::Num(0))]),
        ])]],
        3 => vec![vec![
            Fetch(None, 0, '+', 1),
            Until(0, is(Val::Count)),
            Here,
            Load(0, 0),
        ]],
        4 => vec![
            vec![
                Until(0, is(Val::Num(1))),
                Load(0, 1),
                Assert(0, is(Val::Num(1))),
                Index(1, 0),
            ],
            vec![Store(1, Val::Num(1)), Store(0, Val::Num(1))],
        ],
        5 => {
            let first = rng.below(2);
            vec![
                vec![Lock(
                    0,
                    vec![Lock(1, vec![Load(0, 0), Store(0, Val::Next(0))])],
                )],
                vec![Lock(first, vec![Lock(1 - first, vec![Load(0, 0)])])],
            ]
        }
        6 => vec![vec![Loop(vec![Lock(
            0,
            vec![
                Load(0, 0),
                If(
                    0,
                    ("<", Val::Num(2)),
                    vec![Set(1, Val::Next(0)), Store(0, Val::Local(1)), Index(1, 1)],
                ),
            ],
        )])]],
        7 => vec![
            vec![Loop(vec![Until(0, is(Val::Num(0))), Store(0, Val::Num(1))])],
            vec![Loop(vec![
                Until(0, is(Val::Num(1))),
                Here,
                Store(0, Val::Num(0)),
            ])],
        ],
        8 | 9 => {
            let turn = vec![
                Fetch(Some(0), 0, '+', 1),
                Until(1, is(Val::Local(0))),
                Fetch(None, 2, '+', 1),
                Here,
                Fetch(None, 2, '-', 1),
                Store(1, Val::Next(0)),
            ];
            vec![if rng.chance(50) {
                vec![Loop(turn)]
            } else {
                turn
            }]
        }
        _ => vec![vec![
            Loop(vec![
                Load(0, 0),
                Break(0, (">", Val::Num(1))),
                Lock(0, vec![Fetch(Some(1), 0, '+', 1)]),
            ]),
            Load(1, 0),
            Divide(0, 1),
            Assert(0, ("<", Val::Num(4))),
        ]],
    }
}

fn number(rng: &mut Rng) -> u8 {
    rng.pick(&[0, 1, 1, 2, 3])
}

fn val(rng: &mut Rng) -> Val {
    match rng.below(8) {
        0..=2 => Val::Num(number(rng)),
        3..=5 => Val::Local(rng.below(2)),
        6 => Val::Next(rng.below(2)),
        _ => Val::Count,
    }
}

fn test(rng: &mut Rng) -> Test {
    (
        rng.pick(&["==", "==", "!=", "<", ">"]),
        if rng.chance(70) {
            Val::Num(number(rng))
        } else {
            val(rng)
        },
    )
}

/// `held` are the locks around the statement.
fn random(rng: &mut Rng, depth: usize, held: &[usize]) -> Stmt {
    let (word, local) = (rng.below(3), rng.below(2));
    match rng.below(if depth == 0 { 14 } else { 17 }) {
        0 => Stmt::Load(local, word),
        1 | 2 => Stmt::Fetch(
            rng.chance(50).then_some(local),
            word,
            rng.pick(&['+', '+', '-', '|']),
            1,
        ),
        3 => Stmt::Store(word, val(rng)),
        4 => Stmt::Cas(word, number(rng), number(rng)),
        5 => Stmt::Until(word, test(rng)),
        6 => Stmt::Assert(local, test(rng)),
        7 => Stmt::Index(local, rng.below(2)),
        8 => Stmt::Divide(local, rng.below(2)),
        9 => Stmt::Choose(local, 1 + rng.below(3) as u8),
        10 => Stmt::Set(local, val(rng)),
        11 => Stmt::Explain(local, test(rng)),
        12 => Stmt::Log(local),
        13 => Stmt::Find(local, Search::random(rng)),
        14 => Stmt::If(local, test(rng), vec![random(rng, depth - 1, held)]),
        _ => {
            let free: Vec<usize> = (0..2).filter(|l| !held.contains(l)).collect();
            match free.as_slice() {
                [] => Stmt::Load(local, word),
                free => {
                    let lock = rng.pick(free);
                    let held: Vec<usize> = held.iter().copied().chain([lock]).collect();
                    Stmt::Lock(
                        lock,
                        (0..1 + rng.below(2))
                            .map(|_| random(rng, depth - 1, &held))
                            .collect(),
                    )
                }
            }
        }
    }
}

fn mutate(rng: &mut Rng, body: &mut Vec<Stmt>, held: &[usize]) {
    let nested = body
        .iter()
        .any(|s| matches!(s, Stmt::Lock(..) | Stmt::If(..) | Stmt::Loop(_)));
    if nested && rng.chance(65) {
        let inner: Vec<usize> = (0..body.len())
            .filter(|k| matches!(body[*k], Stmt::Lock(..) | Stmt::If(..) | Stmt::Loop(_)))
            .collect();
        match &mut body[rng.pick(&inner)] {
            Stmt::Lock(lock, body) => {
                let held: Vec<usize> = held.iter().copied().chain([*lock]).collect();
                return mutate(rng, body, &held);
            }
            Stmt::If(_, _, body) | Stmt::Loop(body) => return mutate(rng, body, held),
            _ => {}
        }
    }
    let at = rng.below(body.len().max(1));
    match rng.below(6) {
        0 if body.len() > 1 => drop(body.remove(at)),
        1 if body.len() > 1 => {
            let next = (at + 1) % body.len();
            body.swap(at, next);
        }
        2 if !body.is_empty() => match &mut body[at] {
            Stmt::Until(_, on)
            | Stmt::Assert(_, on)
            | Stmt::Explain(_, on)
            | Stmt::If(_, on, _)
            | Stmt::Break(_, on) => *on = test(rng),
            Stmt::Store(_, to) | Stmt::Set(_, to) => *to = val(rng),
            Stmt::Cas(_, old, new) => (*old, *new) = (number(rng), number(rng)),
            Stmt::Fetch(_, _, op, by) => {
                (*op, *by) = (rng.pick(&['+', '-', '|']), rng.pick(&[1, 2]))
            }
            _ => body.insert(at, random(rng, 1, held)),
        },
        _ => body.insert(at, random(rng, 1, held)),
    }
}

/// Keeps one label, right before an access, so that `at` means the same in every engine.
fn settle_label(body: &mut Vec<Stmt>, seen: &mut bool) {
    let mut k = 0;
    while k < body.len() {
        let access = matches!(
            body.get(k + 1),
            Some(Stmt::Load(..) | Stmt::Fetch(..) | Stmt::Store(..) | Stmt::Cas(..))
        );
        match &mut body[k] {
            Stmt::Here if *seen || !access => {
                body.remove(k);
                continue;
            }
            Stmt::Here => *seen = true,
            Stmt::Lock(_, inner) | Stmt::If(_, _, inner) | Stmt::Loop(inner) => {
                settle_label(inner, seen)
            }
            _ => {}
        }
        k += 1;
    }
}

/// A flat instruction of one process.
#[derive(Debug)]
enum Code {
    Do(Stmt),
    Lock(usize),
    Unlock(usize),
    Jump(usize),
    Unless(usize, Test, usize),
}

impl Code {
    /// Whether it touches nothing shared, so that it runs in one step with the access before it.
    fn local(&self) -> bool {
        match self {
            Code::Do(stmt) => matches!(
                stmt,
                Stmt::Set(..)
                    | Stmt::Assert(..)
                    | Stmt::Explain(..)
                    | Stmt::Log(_)
                    | Stmt::Divide(..)
                    | Stmt::Choose(..)
                    | Stmt::Find(..)
            ),
            Code::Jump(_) | Code::Unless(..) => true,
            Code::Lock(_) | Code::Unlock(_) => false,
        }
    }
}

fn compile(
    stmts: &[Stmt],
    code: &mut Vec<Code>,
    breaks: &mut Vec<usize>,
    here: &mut Option<usize>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Here => *here = Some(code.len()),
            Stmt::Lock(lock, body) => {
                code.push(Code::Lock(*lock));
                compile(body, code, breaks, here);
                code.push(Code::Unlock(*lock));
            }
            Stmt::If(local, on, body) => {
                let at = code.len();
                code.push(Code::Jump(0));
                compile(body, code, breaks, here);
                code[at] = Code::Unless(*local, *on, code.len());
            }
            Stmt::Break(local, on) => {
                let next = code.len() + 2;
                code.push(Code::Unless(*local, *on, next));
                breaks.push(code.len());
                code.push(Code::Jump(0));
            }
            Stmt::Loop(body) => {
                let (top, mut out) = (code.len(), Vec::new());
                compile(body, code, &mut out, here);
                code.push(Code::Jump(top));
                for at in out {
                    code[at] = Code::Jump(code.len());
                }
            }
            _ => code.push(Code::Do(stmt.clone())),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    words: [u8; 3],
    holders: [Option<usize>; 2],
    procs: Vec<(usize, [u8; 2])>,
}

enum Fault {
    Panic,
    Overflow,
}

struct Machine {
    wraps: bool,
    count: u8,
    overflowed: bool,
    unseen: bool,
}

impl Machine {
    fn sum(&mut self, a: u8, op: char, b: u8) -> Result<u8, Fault> {
        let (value, over) = match op {
            '+' => a.overflowing_add(b),
            '-' => a.overflowing_sub(b),
            _ => (a | b, false),
        };
        self.overflowed |= over;
        if over && !self.wraps {
            Err(Fault::Overflow)
        } else {
            Ok(value)
        }
    }

    fn val(&mut self, v: Val, locals: &[u8; 2]) -> Result<u8, Fault> {
        match v {
            Val::Num(n) => Ok(n),
            Val::Local(l) => Ok(locals[l]),
            Val::Next(l) => self.sum(locals[l], '+', 1),
            Val::Count => Ok(self.count),
        }
    }

    fn find(&mut self, on: Search, a: u8, below: u8) -> Result<bool, Fault> {
        for j in 0..below {
            if j == on.stop {
                return Ok(!on.all);
            }
            let sum = self.sum(a, '+', on.by)?;
            if if on.all { sum <= a } else { sum < a } {
                return Ok(!on.all);
            }
        }
        Ok(on.all)
    }

    fn test(&mut self, a: u8, on: Test, locals: &[u8; 2]) -> Result<bool, Fault> {
        let b = self.val(on.1, locals)?;
        Ok(match on.0 {
            "<" => a < b,
            ">" => a > b,
            "==" => a == b,
            _ => a != b,
        })
    }

    /// The states after one step of a process, or nothing if it cannot take one, with whether
    /// some choice in it ends in a panic. A step ends before the next access.
    fn step(&mut self, code: &[Code], state: &State, me: usize) -> (Vec<State>, bool) {
        let (mut out, mut panics) = (Vec::new(), false);
        let mut open = vec![(state.clone(), 0)];
        while let Some((now, taken)) = open.pop() {
            match code
                .get(now.procs[me].0)
                .filter(|next| taken == 0 || (taken < 64 && next.local()))
            {
                None => out.push(now),
                Some(next) => match self.run(next, &now, me) {
                    Ok(all) => open.extend(all.into_iter().map(|s| (s, taken + 1))),
                    Err(fault) => panics |= matches!(fault, Fault::Panic),
                },
            }
        }
        (out, panics)
    }

    fn run(&mut self, code: &Code, state: &State, me: usize) -> Result<Vec<State>, Fault> {
        let mut next = state.clone();
        let (pc, locals) = &mut next.procs[me];
        *pc += 1;
        let words = &mut next.words;
        match code {
            Code::Lock(l) => {
                if next.holders[*l].is_some() {
                    return Ok(Vec::new());
                }
                next.holders[*l] = Some(me);
            }
            Code::Unlock(l) => next.holders[*l] = None,
            Code::Jump(to) => *pc = *to,
            Code::Unless(local, on, to) => {
                if !self.test(locals[*local], *on, locals)? {
                    *pc = *to;
                }
            }
            Code::Do(stmt) => match stmt {
                Stmt::Set(local, v) => locals[*local] = self.val(*v, locals)?,
                Stmt::Load(local, word) => locals[*local] = words[*word],
                Stmt::Fetch(local, word, op, by) => {
                    let old = words[*word];
                    words[*word] = self.sum(old, *op, *by)?;
                    if let Some(local) = local {
                        locals[*local] = old;
                    }
                }
                Stmt::Store(word, v) => words[*word] = self.val(*v, locals)?,
                Stmt::Cas(word, old, new) => {
                    if words[*word] == *old {
                        words[*word] = *new;
                    }
                }
                Stmt::Until(word, on) => {
                    if !self.test(words[*word], *on, locals)? {
                        return Ok(Vec::new());
                    }
                }
                Stmt::Assert(local, on) => {
                    if !self.test(locals[*local], *on, locals)? {
                        return Err(Fault::Panic);
                    }
                }
                Stmt::Explain(local, on) => {
                    if !self.test(locals[*local], *on, locals)? {
                        self.sum(locals[1 - *local], '-', 1)?;
                        return Err(Fault::Panic);
                    }
                }
                Stmt::Find(local, on) => {
                    locals[*local] = u8::from(self.find(*on, locals[1 - *local], 3)?)
                }
                Stmt::Log(local) => self.unseen |= locals[*local] == 0,
                Stmt::Index(local, at) => {
                    locals[*local] = *TABLE.get(usize::from(locals[*at])).ok_or(Fault::Panic)?
                }
                Stmt::Divide(local, by) => {
                    locals[*local] = 6u8.checked_div(locals[*by]).ok_or(Fault::Panic)?
                }
                Stmt::Choose(local, end) => {
                    let to = |v| {
                        let mut one = next.clone();
                        one.procs[me].1[*local] = v;
                        one
                    };
                    return Ok((0..*end).map(to).collect());
                }
                _ => unreachable!("compiled away"),
            },
        }
        Ok(vec![next])
    }
}

impl Program {
    pub fn random(rng: &mut Rng) -> Self {
        let mut bodies = protocol(rng);
        for _ in 0..rng.below(4) {
            let at = rng.below(bodies.len());
            mutate(rng, &mut bodies[at], &[]);
        }
        let mut label = false;
        settle_label(&mut bodies[0], &mut label);
        for body in &mut bodies[1..] {
            settle_label(body, &mut true);
        }
        let mut sets: Vec<Set> = Vec::new();
        for (n, mut body) in bodies.into_iter().enumerate() {
            if body.is_empty() {
                body.push(Stmt::Load(0, 0));
            }
            sets.push(Set {
                symbolic: if n == 0 {
                    rng.chance(75)
                } else {
                    rng.chance(25)
                },
                daemon: rng.chance(15),
                body,
            });
        }
        let claims = [0, 1].map(|_| match rng.below(15) {
            0 | 1 => Claim::Next(rng.below(3), 9),
            2 => Claim::Rise(rng.below(3), rng.pick(&[1, 253, 254, 255])),
            3 => Claim::Find(rng.below(3), Search::random(rng)),
            4 if sets[0].symbolic => Claim::Among(rng.below(3), Search::random(rng)),
            5 => Claim::Check(rng.below(3), rng.pick(&[1, 2, 100])),
            6..=8 if label => Claim::Apart,
            9 | 10 if label && sets[0].symbolic => {
                Claim::Few(rng.pick(&["<=", "<", "!="]), rng.pick(&[1, 2, 3]))
            }
            11 | 12 if label && sets[0].symbolic => {
                Claim::Rest(rng.pick(&["==", "<=", ">="]), rng.below(3))
            }
            _ => Claim::Word(
                rng.below(3),
                rng.pick(&["<=", "!="]),
                rng.pick(&[2, 3, 100]),
            ),
        });
        let init = if rng.chance(80) {
            [0; 3]
        } else {
            [number(rng), number(rng), number(rng)]
        };
        let opening = rng.chance(30).then(|| match rng.below(4) {
            0 | 1 => Opening::Array(rng.pick(&[10, 40, 300]), rng.pick(&[0, 250, 251, 254])),
            2 => Opening::Range(rng.pick(&[0, 1, 2])),
            _ => Opening::Constraint(rng.pick(&[1, 253])),
        });
        Program {
            init,
            sets,
            claims,
            opening,
            wide: rng.chance(20),
        }
    }

    /// Runs every interleaving with `count` as `N`. A process starts before its first label. An
    /// overflow wraps, or ends the run as a panic does.
    /// With `past_claims`, a run goes on when only a claim overflows in it, as the checker does.
    pub fn run(&self, count: u8, wraps: bool, past_claims: bool, limit: usize) -> Seen {
        if self.opening.is_some_and(|o| o.overflows(count)) {
            return Seen {
                overflow: true,
                ..Seen::default()
            };
        }
        let mut codes = Vec::new();
        for (n, set) in self.sets.iter().enumerate() {
            for _ in 0..if set.symbolic { count } else { 1 } {
                let (mut code, mut here) = (vec![Code::Jump(1)], None);
                compile(&set.body, &mut code, &mut Vec::new(), &mut here);
                codes.push((code, here.filter(|_| n == 0), set.daemon));
            }
        }
        if let Some(Opening::Range(less)) = self.opening {
            codes.extend((less..count).map(|_| (vec![Code::Do(Stmt::Load(0, 0))], None, false)));
        }
        if self.wide {
            codes.extend((0..count).map(|_| (vec![Code::Do(Stmt::Load(0, 0))], None, false)));
        }
        let first = State {
            words: self.init,
            holders: [None; 2],
            procs: vec![(0, [0; 2]); codes.len()],
        };
        let mut machine = Machine {
            wraps,
            count,
            overflowed: false,
            unseen: false,
        };
        let mut out = Seen::default();
        let mut seen = HashSet::from([first.clone()]);
        let mut open = vec![first];
        while let Some(state) = open.pop() {
            let [one, other] = self
                .claims
                .map(|c| self.claimed(c, &mut machine, &state, &codes));
            let over = |holds: &Result<bool, Fault>| matches!(holds, Err(Fault::Overflow));
            if !past_claims && (over(&one) || over(&other)) {
                continue;
            }
            for (k, holds) in [one, other]
                .into_iter()
                .enumerate()
                .filter(|(_, holds)| !over(holds))
            {
                out.panic |= holds.is_err();
                out.broken[k] |= !holds.unwrap_or(false);
            }
            if seen.len() > limit {
                out.cut = true;
                break;
            }
            let (mut moved, mut waits) = (false, false);
            for (me, (code, _, daemon)) in codes.iter().enumerate() {
                let Some(step) = code.get(state.procs[me].0) else {
                    continue;
                };
                let over = std::mem::replace(&mut machine.overflowed, false);
                let (next, panics) = machine.step(code, &state, me);
                let stuck = next.is_empty() && !panics && !machine.overflowed;
                machine.overflowed |= over;
                waits |= stuck && (!daemon || matches!(step, Code::Lock(_)));
                moved |= !stuck;
                out.panic |= panics;
                for next in next {
                    if seen.insert(next.clone()) {
                        open.push(next);
                    }
                }
            }
            out.deadlock |= waits && !moved;
        }
        (out.overflow, out.unseen) = (machine.overflowed, machine.unseen);
        out
    }

    fn claimed(
        &self,
        claim: Claim,
        machine: &mut Machine,
        state: &State,
        codes: &[(Vec<Code>, Option<usize>, bool)],
    ) -> Result<bool, Fault> {
        let here = || {
            state
                .procs
                .iter()
                .zip(codes)
                .filter(|((pc, _), (_, here, _))| *here == Some(*pc))
                .count() as u8
        };
        Ok(match claim {
            Claim::Rise(w, by) => machine.sum(state.words[w], '+', by)? > state.words[w],
            Claim::Find(w, on) => machine.find(on, state.words[w], 3)?,
            Claim::Among(w, on) => machine.find(on, state.words[w], machine.count)?,
            Claim::Check(w, most) => state.words[w] <= most || return Err(Fault::Panic),
            Claim::Word(w, "<=", n) => state.words[w] <= n,
            Claim::Word(w, _, n) => state.words[w] != n,
            Claim::Next(w, n) => machine.sum(state.words[w], '+', 1)? != n,
            Claim::Apart => here() <= 1,
            Claim::Few("<=", n) => here() <= n,
            Claim::Few("<", n) => here() < n,
            Claim::Few(_, n) => here() != n,
            Claim::Rest("==", w) => machine.count - here() == state.words[w],
            Claim::Rest("<=", w) => machine.count - here() <= state.words[w],
            Claim::Rest(_, w) => machine.count - here() >= state.words[w],
        })
    }

    pub fn source(&self) -> String {
        let limit = match self.opening {
            Some(Opening::Constraint(more)) => format!(" constraint N as u8 + {more} > 0;"),
            _ => String::new(),
        };
        let mut out = format!("param N: usize = 9;\nmodel {{ N = {MODEL};{limit} }}\nshared m: Mutex<u8> = Mutex::new(0);\nshared k: Mutex<u8> = Mutex::new(0);\n");
        for (name, value) in WORDS.iter().zip(self.init) {
            writeln!(out, "shared {name}: u8 = {value};").unwrap();
        }
        writeln!(out, "shared table: [u8; 3] = {TABLE:?};").unwrap();
        match self.opening {
            Some(Opening::Array(len, by)) => writeln!(
                out,
                "shared long: [u8; {len}] = |k| (k / {}) as u8 + {by};",
                len / 5
            )
            .unwrap(),
            Some(Opening::Range(less)) => {
                writeln!(out, "proc some[i in 0..N - {less}] {{ let _w = load x; }}").unwrap()
            }
            _ => {}
        }
        if self.wide {
            writeln!(
                out,
                "shared far: u64 = 0;\nproc more[i in 0..N] {{ fetch far += 1; }}"
            )
            .unwrap();
        }
        for (n, set) in self.sets.iter().enumerate() {
            let many = if set.symbolic { "[i in 0..N]" } else { "" };
            let daemon = if set.daemon { " daemon" } else { "" };
            writeln!(
                out,
                "proc p{n}{many}{daemon} {{\n    let mut t: u8 = 0;\n    let mut u: u8 = 0;"
            )
            .unwrap();
            stmts(&set.body, 1, &mut out);
            out.push_str("}\n");
        }
        writeln!(
            out,
            "fn fine(v: u8, most: u8) -> bool {{ assert!(v <= most); true }}"
        )
        .unwrap();
        for (name, claim) in CLAIMS.iter().zip(self.claims) {
            let text = match claim {
                Claim::Word(w, op, n) => format!("{} {op} {n}", WORDS[w]),
                Claim::Next(w, n) => format!("{} + 1 != {n}", WORDS[w]),
                Claim::Rise(w, by) => format!("{0} + {by} > {0}", WORDS[w]),
                Claim::Find(w, on) => on.text(WORDS[w], "(0..3)"),
                Claim::Among(w, on) => on.text(WORDS[w], "(0..N)"),
                Claim::Check(w, most) => format!("fine({}, {most})", WORDS[w]),
                Claim::Apart if self.sets[0].symbolic => {
                    "forall a in 0..N { forall b in 0..N { a == b || !(p0[a].at(here) && p0[b].at(here)) } }".into()
                }
                Claim::Apart => "x <= 255".into(),
                Claim::Few(op, n) => format!("(0..N).filter(|i| p0[*i].at(here)).count() {op} {n}"),
                Claim::Rest(op, w) => format!("(0..N).filter(|i| !p0[*i].at(here)).count() as u8 {op} {}", WORDS[w]),
            };
            writeln!(out, "invariant {name}: {text};").unwrap();
        }
        out
    }
}

fn shown(v: Val) -> String {
    match v {
        Val::Num(n) => n.to_string(),
        Val::Local(l) => LOCALS[l].into(),
        Val::Next(l) => format!("{} + 1", LOCALS[l]),
        Val::Count => "N as u8".into(),
    }
}

fn stmts(all: &[Stmt], pad: usize, out: &mut String) {
    let gap = "    ".repeat(pad);
    for stmt in all {
        out.push_str(&gap);
        let nest = |head: String, body: &[Stmt], out: &mut String| {
            writeln!(out, "{head} {{").unwrap();
            stmts(body, pad + 1, out);
            writeln!(out, "{gap}}}").unwrap();
        };
        match stmt {
            Stmt::Set(l, v) => writeln!(out, "{} = {};", LOCALS[*l], shown(*v)).unwrap(),
            Stmt::Load(l, w) => writeln!(out, "{} = load {};", LOCALS[*l], WORDS[*w]).unwrap(),
            Stmt::Fetch(None, w, op, by) => {
                writeln!(out, "fetch {} {op}= {by};", WORDS[*w]).unwrap()
            }
            Stmt::Fetch(Some(l), w, op, by) => {
                writeln!(out, "{} = fetch {} {op}= {by};", LOCALS[*l], WORDS[*w]).unwrap()
            }
            Stmt::Store(w, v) => writeln!(out, "store {} = {};", WORDS[*w], shown(*v)).unwrap(),
            Stmt::Cas(w, old, new) => writeln!(out, "cas {}: {old} => {new};", WORDS[*w]).unwrap(),
            Stmt::Until(w, (op, v)) => {
                writeln!(out, "load {} until |v| v {op} {};", WORDS[*w], shown(*v)).unwrap()
            }
            Stmt::Assert(l, (op, v)) => {
                writeln!(out, "assert!({} {op} {});", LOCALS[*l], shown(*v)).unwrap()
            }
            Stmt::Explain(l, (op, v)) => writeln!(
                out,
                "assert!({} {op} {}, \"{{}}\", {} - 1);",
                LOCALS[*l],
                shown(*v),
                LOCALS[1 - *l]
            )
            .unwrap(),
            Stmt::Log(l) => writeln!(out, "log!(\"{{}}\", {} - 1);", LOCALS[*l]).unwrap(),
            Stmt::Index(l, at) => writeln!(
                out,
                "{} = load table[{} as usize];",
                LOCALS[*l], LOCALS[*at]
            )
            .unwrap(),
            Stmt::Divide(l, by) => writeln!(out, "{} = 6 / {};", LOCALS[*l], LOCALS[*by]).unwrap(),
            Stmt::Choose(l, end) => writeln!(out, "{} = choose(0..{end}u8);", LOCALS[*l]).unwrap(),
            Stmt::Break(l, (op, v)) => {
                writeln!(out, "if {} {op} {} {{ break; }}", LOCALS[*l], shown(*v)).unwrap()
            }
            Stmt::If(l, (op, v), body) => {
                nest(format!("if {} {op} {}", LOCALS[*l], shown(*v)), body, out)
            }
            Stmt::Lock(l, body) => nest(format!("lock g{l} = {}", LOCKS[*l]), body, out),
            Stmt::Loop(body) => nest("loop".into(), body, out),
            Stmt::Find(l, on) => writeln!(
                out,
                "{} = {} as u8;",
                LOCALS[*l],
                on.text(LOCALS[1 - *l], "(0..3)")
            )
            .unwrap(),
            Stmt::Here => writeln!(out, "label here;").unwrap(),
        }
    }
}
