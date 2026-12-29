//! Random small programs whose processes send each other messages over networks that keep order or
//! do not, lose messages and duplicate them, each with its own exhaustive run.

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::fmt::Write;

use super::programs::{Given, Rng};

const VARIANTS: [&str; 3] = ["A", "B", "C"];
/// Runs in which a mailbox holds more messages than this are cut short.
const WAITING: usize = 3;
/// The locals `a` and `b`, then the names that receive arms bind.
const LOCALS: usize = 6;
/// The process that the arm being entered took its message from, plus one, until the arm replies.
const SENDER: usize = LOCALS;
/// The claims considered for each program, and the states that choose among them.
const CLAIMS: usize = 24;
const CHOSEN_FROM: usize = 2000;

/// A message: its variant, the number that `A` and `B` carry, and the flag that `B` carries.
type Message = (usize, u8, bool);

#[derive(Clone, Debug)]
enum Expr {
    Num(u8),
    Local(usize),
    Next(usize),
}

type Cond = (usize, &'static str, u8);

#[derive(Clone, Debug)]
enum Number {
    Any,
    Is(u8),
    Bind(usize),
}

#[derive(Clone, Debug)]
struct Pattern {
    variant: Option<usize>,
    number: Number,
    flag: Option<bool>,
}

#[derive(Clone, Debug)]
struct Arm {
    pattern: Pattern,
    guard: Option<Cond>,
    body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
enum Index {
    Const(usize),
    Own,
}

#[derive(Clone, Debug)]
enum Stmt {
    Set(usize, Expr),
    /// The same through a `&mut` to the local.
    Through(usize, Expr),
    Ghost(Expr),
    Send(usize, Index, usize, Expr, bool),
    /// Answers the sender of the message that the arm took, as the first thing the arm does.
    Reply(usize, Expr, bool),
    Receive(Vec<Arm>, Option<usize>, Option<Vec<Stmt>>),
    Point(usize),
    If(Cond, Vec<Stmt>, Vec<Stmt>),
    Loop(Vec<Stmt>),
    Break,
}

#[derive(Clone, Debug)]
struct Proc {
    count: usize,
    unordered: bool,
    lossy: bool,
    duplicating: bool,
    body: Vec<Stmt>,
}

/// A message with some fields left out, to and from some process sets.
#[derive(Clone, Debug)]
struct Shape {
    variant: usize,
    number: Option<u8>,
    flag: Option<bool>,
    from: Option<(usize, Option<usize>)>,
    to: Option<(usize, Option<usize>)>,
}

#[derive(Clone, Debug)]
enum Claim {
    Ghost(&'static str, u8),
    Done(usize, usize, &'static str, u8),
    Pair(usize, u8, usize, u8),
    Never(&'static str, Shape),
    Waiting(Shape, u8),
    Follows(Shape, Shape),
    /// None of the first kind waits behind one of the second, between the ends of the first.
    Behind(Shape, usize),
    /// None of the first is received before one of the second.
    Before(Shape, Shape),
    Told(usize, u8, Shape),
    Each(&'static str, Shape, &'static str, u8),
    Own(Shape, u8),
}

#[derive(Clone, Debug)]
pub struct Program {
    procs: Vec<Proc>,
    claim: Claim,
    /// How the number of members of a process set has a name, if it has one.
    given: Option<Given>,
}

struct Maker<'r> {
    rng: &'r mut Rng,
    borrows: bool,
    counts: Vec<usize>,
    points: usize,
}

impl Maker<'_> {
    fn local(&mut self, bound: usize) -> usize {
        self.rng.below(2 + bound)
    }

    fn expr(&mut self, bound: usize) -> Expr {
        match self.rng.below(10) {
            0..=3 => Expr::Num(self.rng.below(3) as u8),
            4..=8 => Expr::Local(self.local(bound)),
            _ => Expr::Next(self.local(bound)),
        }
    }

    fn cond(&mut self, bound: usize) -> Cond {
        (self.local(bound), self.rng.pick(&["==", "!=", "<", ">="]), self.rng.below(3) as u8)
    }

    fn body(&mut self, me: usize, bound: usize, depth: usize, looped: bool, most: usize) -> Vec<Stmt> {
        let n = 1 + self.rng.below(most);
        (0..n).map(|_| self.stmt(me, bound, depth, looped)).collect()
    }

    fn receive(&mut self, me: usize, bound: usize, depth: usize, looped: bool) -> Stmt {
        let mut arms = Vec::new();
        for variant in 0..VARIANTS.len() {
            if self.rng.chance(35) {
                continue;
            }
            let number = match self.rng.below(4) {
                0 => Number::Any,
                1 => Number::Is(self.rng.below(3) as u8),
                _ if bound + 2 < LOCALS => Number::Bind(bound + 2),
                _ => Number::Any,
            };
            let number = if variant == 2 { Number::Any } else { number };
            let inner = bound + usize::from(matches!(number, Number::Bind(_)));
            let flag = (variant == 1 && self.rng.chance(40)).then(|| self.rng.chance(50));
            let guard = self.rng.chance(25).then(|| self.cond(inner));
            let body = self.body(me, inner, depth.saturating_sub(1), looped, 2);
            arms.push(Arm { pattern: Pattern { variant: Some(variant), number, flag }, guard, body });
        }
        if self.rng.chance(90) {
            let body = if self.rng.chance(60) { Vec::new() } else { self.body(me, bound, 0, looped, 1) };
            arms.push(Arm { pattern: Pattern { variant: None, number: Number::Any, flag: None }, guard: None, body });
        }
        let defer = self.rng.chance(20).then(|| self.rng.below(3));
        let timeout = self.rng.chance(20).then(|| self.body(me, bound, 0, looped, 1));
        Stmt::Receive(arms, defer, timeout)
    }

    fn stmt(&mut self, me: usize, bound: usize, depth: usize, looped: bool) -> Stmt {
        match self.rng.below(if depth == 0 { 11 } else { 17 }) {
            0..=2 => {
                let to = self.rng.below(self.counts.len());
                let index = if self.counts[to] == self.counts[me] && self.rng.chance(40) { Index::Own } else { Index::Const(self.rng.below(self.counts[to])) };
                Stmt::Send(to, index, self.rng.below(3), self.expr(bound), self.rng.chance(50))
            }
            3 | 4 => {
                let to = self.rng.below(2);
                let set = if self.borrows && self.rng.chance(30) { Stmt::Through } else { Stmt::Set };
                set(to, self.expr(bound))
            }
            5 | 6 => Stmt::Ghost(self.expr(bound)),
            7 if looped => Stmt::Break,
            7 | 8 => {
                self.points += 1;
                Stmt::Point(self.points)
            }
            9 | 10 => {
                let cond = self.cond(bound);
                Stmt::If(cond, self.body(me, bound, 0, looped, 2), if self.rng.chance(40) { self.body(me, bound, 0, looped, 1) } else { Vec::new() })
            }
            11..=15 => self.receive(me, bound, depth, looped),
            _ => {
                let mut body = vec![self.receive(me, bound, depth - 1, true)];
                body.extend(self.body(me, bound, 0, true, 1));
                Stmt::Loop(body)
            }
        }
    }

    /// Makes some arms answer the sender, which only an ordered mailbox knows.
    fn answer(&mut self, stmts: &mut [Stmt]) {
        for s in stmts {
            match s {
                Stmt::Receive(arms, _, timeout) => {
                    for arm in arms {
                        self.answer(&mut arm.body);
                        if self.rng.chance(50) {
                            let e = if let Number::Bind(k) = arm.pattern.number { Expr::Local(k) } else { self.expr(0) };
                            arm.body.insert(0, Stmt::Reply(self.rng.below(3), e, self.rng.chance(50)));
                        }
                    }
                    timeout.iter_mut().for_each(|body| self.answer(body));
                }
                Stmt::If(_, then, otherwise) => {
                    self.answer(then);
                    self.answer(otherwise);
                }
                Stmt::Loop(body) => self.answer(body),
                _ => {}
            }
        }
    }

    fn claim(&mut self, ordered: bool) -> Claim {
        let maker = self;
        let n = maker.rng.below(3) as u8;
        let set = maker.rng.below(maker.counts.len());
        let mut claim = match maker.rng.below(if ordered { 15 } else { 12 }) {
            0 => Claim::Ghost(maker.rng.pick(&["<=", "!=", "=="]), n),
            1 | 2 => Claim::Done(set, maker.rng.below(2), maker.rng.pick(&["==", "!=", "<="]), n),
            3 => Claim::Pair(set, n, maker.rng.below(maker.counts.len()), maker.rng.below(3) as u8),
            4 => {
                let seen = maker.rng.pick(&["sent", "received"]);
                Claim::Never(seen, maker.shape(seen, ordered))
            }
            5 | 6 => Claim::Waiting(maker.shape("waiting", ordered), maker.rng.below(2) as u8),
            7 => Claim::Follows(maker.shape("received", ordered), maker.shape("sent", ordered)),
            8 => Claim::Told(set, n, maker.shape("sent", ordered)),
            9 | 10 => {
                let seen = maker.rng.pick(&["sent", "received", "waiting"]);
                Claim::Each(seen, Shape { number: None, variant: maker.rng.below(2), ..maker.shape(seen, ordered) }, maker.rng.pick(&["==", "!=", "<="]), n)
            }
            12 | 13 => {
                let later = maker.shape("waiting", ordered);
                let earlier = (later.variant + 1 + maker.rng.below(2)) % VARIANTS.len();
                Claim::Behind(Shape { number: None, flag: None, ..later }, earlier)
            }
            14 => Claim::Before(maker.shape("received", ordered), maker.shape("received", ordered)),
            _ => Claim::Own(Shape { number: None, variant: maker.rng.below(2), from: Some((set, None)), ..maker.shape("sent", ordered) }, n),
        };
        if let Claim::Each(_, shape, ..) | Claim::Own(shape, _) = &mut claim {
            *shape = Program::wide(shape);
            if shape.variant != 1 {
                shape.flag = None;
            }
        }
        claim
    }

    fn end(&mut self) -> (usize, Option<usize>) {
        let set = self.rng.below(self.counts.len());
        (set, (self.counts[set] > 1 && self.rng.chance(50)).then(|| self.rng.below(self.counts[set])))
    }

    fn shape(&mut self, seen: &str, ordered: bool) -> Shape {
        let variant = self.rng.below(3);
        Shape {
            variant,
            number: (variant < 2 && self.rng.chance(50)).then(|| self.rng.below(3) as u8),
            flag: (variant == 1 && self.rng.chance(40)).then(|| self.rng.chance(50)),
            from: ((seen == "sent" || ordered) && self.rng.chance(40)).then(|| self.end()),
            to: self.rng.chance(60).then(|| self.end()),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Code<'p> {
    Do(&'p Stmt),
    Receive(&'p [Arm], Option<usize>, bool, usize),
    Point,
    Unless(Cond, usize),
    Jump(usize),
}

/// The code of each arm, then of the timeout, starts where the jumps after its `Receive` go.
fn compile<'p>(stmts: &'p [Stmt], code: &mut Vec<Code<'p>>, breaks: &mut Vec<Vec<usize>>) {
    for s in stmts {
        match s {
            Stmt::Set(..) | Stmt::Through(..) | Stmt::Ghost(_) | Stmt::Send(..) | Stmt::Reply(..) => code.push(Code::Do(s)),
            Stmt::Point(_) => code.push(Code::Point),
            Stmt::Receive(arms, defer, timeout) => {
                let at = code.len();
                let ways = arms.len() + usize::from(timeout.is_some());
                code.push(Code::Receive(arms, *defer, timeout.is_some(), at + 1));
                code.extend((0..ways).map(|_| Code::Jump(0)));
                let mut ends = Vec::new();
                for (k, body) in arms.iter().map(|a| &a.body).chain(timeout).enumerate() {
                    code[at + 1 + k] = Code::Jump(code.len());
                    compile(body, code, breaks);
                    ends.push(code.len());
                    code.push(Code::Jump(0));
                }
                let join = code.len();
                ends.into_iter().for_each(|e| code[e] = Code::Jump(join));
            }
            Stmt::If(cond, then, otherwise) => {
                let test = code.len();
                code.push(Code::Jump(0));
                compile(then, code, breaks);
                let end = code.len();
                code.push(Code::Jump(0));
                code[test] = Code::Unless(*cond, code.len());
                compile(otherwise, code, breaks);
                code[end] = Code::Jump(code.len());
            }
            Stmt::Loop(body) => {
                let head = code.len();
                breaks.push(Vec::new());
                compile(body, code, breaks);
                code.push(Code::Jump(head));
                let end = code.len();
                breaks.pop().unwrap().into_iter().for_each(|b| code[b] = Code::Jump(end));
            }
            Stmt::Break => {
                breaks.last_mut().unwrap().push(code.len());
                code.push(Code::Jump(0));
            }
        }
    }
}

fn holds(a: u8, op: &str, b: u8) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        _ => a >= b,
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    ghost: u8,
    /// Where each process is, and its locals.
    procs: Vec<(usize, [u8; LOCALS + 1])>,
    boxes: Vec<Vec<(usize, Message)>>,
    sent: BTreeSet<(usize, usize, Message)>,
    received: BTreeSet<(usize, usize, Message)>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The claim is false in some state.
    Broken,
    /// Every state was visited. `stopped` says that some process panicked.
    Holds { stopped: bool },
    /// The claim held in every state visited before a limit.
    Unfinished,
}

fn eval(e: &Expr, locals: &[u8; LOCALS + 1]) -> u8 {
    match e {
        Expr::Num(n) => *n,
        Expr::Local(k) => locals[*k],
        Expr::Next(k) => (locals[*k] + 1) % 3,
    }
}

impl Pattern {
    fn takes(&self, m: &Message, locals: &mut [u8; LOCALS + 1]) -> bool {
        if self.variant.is_some_and(|v| v != m.0) || self.flag.is_some_and(|f| f != m.2) {
            return false;
        }
        match self.number {
            Number::Any => true,
            Number::Is(n) => n == m.1,
            Number::Bind(k) => {
                locals[k] = m.1;
                true
            }
        }
    }

    fn source(&self) -> String {
        let Some(variant) = self.variant else { return "_".into() };
        let number = match self.number {
            Number::Any => "n: _".into(),
            Number::Is(n) => format!("n: {n}"),
            Number::Bind(k) => format!("n: {}", name(k)),
        };
        match variant {
            0 => format!("Msg::A {{ {number} }}"),
            1 => format!("Msg::B {{ {number}, ok: {} }}", self.flag.map_or("_".into(), |f| f.to_string())),
            _ => "Msg::C".into(),
        }
    }
}

fn name(local: usize) -> String {
    ["a", "b"].get(local).map_or_else(|| format!("k{local}"), |n| (*n).to_owned())
}

fn message(variant: usize, e: &Expr, flag: bool) -> String {
    match variant {
        0 => format!("Msg::A {{ n: {} }}", expression(e)),
        1 => format!("Msg::B {{ n: {}, ok: {flag} }}", expression(e)),
        _ => "Msg::C".into(),
    }
}

fn condition(c: &Cond) -> String {
    format!("{} {} {}", name(c.0), c.1, c.2)
}

fn expression(e: &Expr) -> String {
    match e {
        Expr::Num(n) => n.to_string(),
        Expr::Local(k) => name(*k),
        Expr::Next(k) => format!("({} + 1) % 3", name(*k)),
    }
}

impl Program {
    /// A program with one of several claims: where there is one, a claim that some run breaks if
    /// `breaks` is set, as late as can be, and otherwise one that a search does not break.
    pub fn random(rng: &mut Rng, breaks: bool) -> Self {
        Self::of(rng, breaks, false)
    }

    /// One whose processes also change locals through a `&mut`, which no proof follows.
    #[allow(dead_code)]
    pub fn borrowing(rng: &mut Rng, breaks: bool) -> Self {
        Self::of(rng, breaks, true)
    }

    fn of(rng: &mut Rng, breaks: bool, borrows: bool) -> Self {
        let sets = 2 + rng.below(2);
        let counts: Vec<usize> = (0..sets).map(|_| if rng.chance(25) { 2 } else { 1 }).collect();
        let tame = rng.chance(30);
        let mut maker = Maker { rng, borrows, counts, points: 0 };
        let mut procs = Vec::new();
        for me in 0..sets {
            let mut body = maker.body(me, 0, 2, false, 3);
            maker.points += 1;
            body.push(Stmt::Point(maker.points));
            body.extend([Stmt::Ghost(Expr::Local(0)), Stmt::Ghost(Expr::Local(1))].into_iter().take(maker.rng.below(3)));
            let unordered = maker.rng.chance(60);
            if !unordered {
                maker.answer(&mut body);
            }
            procs.push(Proc {
                count: maker.counts[me],
                unordered,
                lossy: !tame && maker.rng.chance(35),
                duplicating: !tame && maker.rng.chance(35),
                body,
            });
        }
        let given = maker.rng.chance(60).then(|| Given::random(maker.rng));
        let mut program = Program { procs, claim: Claim::Ghost("==", 0), given };
        let claims: Vec<Claim> = program.claiming(rng, CLAIMS).into_iter().map(|(_, other)| other.claim).collect();
        let wanted = rng.below(CLAIMS);
        program.claim = claims[wanted].clone();
        let first = program.first();
        let codes = program.codes();
        let mut broken: Vec<Option<usize>> = vec![None; CLAIMS];
        let starts: Vec<bool> = claims.iter().map(|c| program.claimed(c, &first, &codes)).collect();
        program.explore(CHOSEN_FROM, &mut |s, depth| {
            for (c, at) in claims.iter().zip(&mut broken).filter(|(_, at)| at.is_none()) {
                if !program.claimed(c, s, &codes) {
                    *at = Some(depth);
                }
            }
            true
        });
        let choice = (0..CLAIMS).filter(|k| starts[*k] && broken[*k].is_some() == breaks).max_by_key(|k| broken[*k]);
        program.claim = claims[choice.unwrap_or(wanted)].clone();
        program
    }

    /// One or two processes that send a few messages to one that keeps their order, with every claim about
    /// the order of two kinds.
    #[allow(dead_code)]
    pub fn lining_up(rng: &mut Rng) -> Vec<Program> {
        let counts = vec![1 + rng.below(2), 1];
        let mut maker = Maker { rng, borrows: false, counts: counts.clone(), points: 0 };
        let send = |maker: &mut Maker<'_>| Stmt::Send(1, Index::Const(0), maker.rng.below(3), Expr::Num(0), true);
        let mut sends: Vec<Stmt> = (0..4 - counts[0]).map(|_| send(&mut maker)).collect();
        if maker.rng.chance(30) {
            let last = sends.pop().unwrap();
            sends.push(Stmt::If((0, "==", maker.rng.below(2) as u8), vec![last], vec![send(&mut maker)]));
        }
        let any = |variant| Arm { pattern: Pattern { variant, number: Number::Any, flag: None }, guard: None, body: Vec::new() };
        let mut takes = Vec::new();
        for _ in 0..1 + maker.rng.below(2) {
            let arms = if maker.rng.chance(50) { vec![any(Some(maker.rng.below(3))), any(None)] } else { vec![any(None)] };
            takes.push(Stmt::Receive(arms, maker.rng.chance(40).then(|| maker.rng.below(3)), maker.rng.chance(20).then(Vec::new)));
        }
        if maker.rng.chance(60) {
            takes = vec![Stmt::Loop(takes)];
        }
        let (lossy, duplicating) = (maker.rng.chance(25), maker.rng.chance(25));
        let quiet = Proc { count: counts[0], unordered: false, lossy: false, duplicating: false, body: sends };
        let procs = vec![quiet, Proc { count: 1, unordered: false, lossy, duplicating, body: takes }];
        let from = maker.rng.chance(50).then_some((0, None));
        let shape = |variant| Shape { variant, number: None, flag: None, from, to: Some((1, None)) };
        let pairs = (0..9).map(|k| (k / 3, k % 3)).filter(|(a, b)| a != b);
        let claims = pairs.flat_map(|(a, b)| [Claim::Behind(shape(a), b), Claim::Before(shape(a), shape(b))]);
        claims.map(|claim| Program { procs: procs.clone(), claim, given: None }).collect()
    }

    /// The same program with other claims, each beside its text.
    pub fn claiming(&self, rng: &mut Rng, count: usize) -> Vec<(String, Program)> {
        let ordered = self.procs.iter().all(|p| !p.unordered);
        let mut maker = Maker { rng, borrows: false, counts: self.procs.iter().map(|p| p.count).collect(), points: 0 };
        let one = |_| {
            let program = Program { claim: maker.claim(ordered), ..self.clone() };
            (program.said(), program)
        };
        (0..count).map(one).collect()
    }

    fn members(&self) -> Vec<(usize, usize)> {
        self.procs.iter().enumerate().flat_map(|(set, p)| (0..p.count).map(move |k| (set, k))).collect()
    }

    fn base(&self, set: usize) -> usize {
        self.procs[..set].iter().map(|p| p.count).sum()
    }

    fn fits(&self, shape: &Shape, to: usize, from: usize, m: &Message) -> bool {
        let who = self.members();
        let end = |end: &Option<(usize, Option<usize>)>, pid: usize| {
            end.is_none_or(|(set, k)| who.get(pid).is_some_and(|w| w.0 == set && k.is_none_or(|k| k == w.1)))
        };
        shape.variant == m.0
            && shape.number.is_none_or(|n| n == m.1)
            && shape.flag.is_none_or(|f| f == m.2)
            && end(&shape.to, to)
            && end(&shape.from, from)
    }

    fn claimed(&self, claim: &Claim, s: &State, codes: &[Vec<Code<'_>>]) -> bool {
        let who = self.members();
        let past = |of: &BTreeSet<(usize, usize, Message)>, shape: &Shape| of.iter().any(|(to, from, m)| self.fits(shape, *to, *from, m));
        let waiting = |shape: &Shape| s.boxes.iter().enumerate().flat_map(|(to, b)| b.iter().map(move |(from, m)| (to, from, m))).filter(|(to, from, m)| self.fits(shape, *to, **from, m)).count();
        let of = |set: usize| (0..who.len()).filter(move |p| self.members()[*p].0 == set);
        match claim {
            Claim::Ghost(op, n) => holds(s.ghost, op, *n),
            Claim::Done(set, local, op, n) => of(*set).all(|p| s.procs[p].0 != codes[p].len() || holds(s.procs[p].1[*local], op, *n)),
            Claim::Pair(x, n, y, m) => of(*x).all(|p| of(*y).all(|q| !(s.procs[p].1[0] == *n && s.procs[q].1[1] == *m))),
            Claim::Never(seen, shape) => !past(if *seen == "sent" { &s.sent } else { &s.received }, shape),
            Claim::Waiting(shape, n) => waiting(shape) <= usize::from(*n),
            Claim::Follows(a, b) => !past(&s.received, a) || past(&s.sent, b),
            Claim::Before(a, b) => !past(&s.received, a) || past(&s.received, b),
            Claim::Behind(shape, earlier) => s.boxes.iter().enumerate().all(|(to, all)| {
                let first = |from: usize, k: usize| all[..k].iter().any(|(other, m)| *other == from && m.0 == *earlier);
                all.iter().enumerate().all(|(k, (from, m))| !(self.fits(shape, to, *from, m) && first(*from, k)))
            }),
            Claim::Told(set, n, shape) => of(*set).all(|p| s.procs[p].1[0] != *n || past(&s.sent, shape)),
            Claim::Each(seen, shape, op, n) => {
                let bad = |m: &Message| !holds(m.1, op, *n);
                match *seen {
                    "waiting" => s.boxes.iter().enumerate().all(|(to, b)| b.iter().all(|(from, m)| !(self.fits(shape, to, *from, m) && bad(m)))),
                    seen => {
                        let of = if seen == "sent" { &s.sent } else { &s.received };
                        of.iter().all(|(to, from, m)| !(self.fits(shape, *to, *from, m) && bad(m)))
                    }
                }
            }
            Claim::Own(shape, n) => s.sent.iter().all(|(to, from, m)| !self.fits(shape, *to, *from, m) || s.procs[*from].1[0] == m.1 || m.1 != *n),
        }
    }

    fn first(&self) -> State {
        let count = self.members().len();
        State { ghost: 0, procs: vec![(0, [0; LOCALS + 1]); count], boxes: vec![Vec::new(); count], sent: BTreeSet::new(), received: BTreeSet::new() }
    }

    fn codes(&self) -> Vec<Vec<Code<'_>>> {
        let code = |set: usize| {
            let mut code = vec![Code::Point];
            compile(&self.procs[set].body, &mut code, &mut Vec::new());
            code
        };
        self.members().iter().map(|(set, _)| code(*set)).collect()
    }

    /// Whether the claim is true at the start, without which no proof exists.
    pub fn starts_true(&self) -> bool {
        self.claimed(&self.claim, &self.first(), &self.codes())
    }

    /// The messages that `me` may take: from each sender the first that is not deferred, or any
    /// distinct one where the mailbox keeps no order.
    fn eligible(&self, s: &State, me: usize, defer: Option<usize>) -> Vec<usize> {
        let unordered = self.procs[self.members()[me].0].unordered;
        let mut out: Vec<usize> = Vec::new();
        for (k, (from, m)) in s.boxes[me].iter().enumerate() {
            let taken = out.iter().any(|o| {
                let (other, n) = &s.boxes[me][*o];
                if unordered { n == m } else { other == from }
            });
            if defer != Some(m.0) && !taken {
                out.push(k);
            }
        }
        out
    }

    /// Runs `me` until its next interleaving point, once for each fate of the messages it sends.
    /// A run also stops before each message it sends. The checker joins the two where it finds that
    /// nobody can tell, so its verdicts test that reasoning.
    fn finish(&self, me: usize, code: &[Code<'_>], from: State, resumes: bool, out: &mut Vec<State>, cut: &mut bool) {
        let (_, own) = self.members()[me];
        let sending = |s: &State| matches!(code.get(s.procs[me].0), Some(Code::Do(Stmt::Send(..) | Stmt::Reply(..))));
        let resumes = resumes && sending(&from);
        let mut open = vec![(from, resumes)];
        while let Some((mut s, resumed)) = open.pop() {
            if !resumed && sending(&s) {
                out.push(s);
                continue;
            }
            let (pc, locals) = s.procs[me];
            match code.get(pc) {
                None | Some(Code::Point | Code::Receive(..)) => {
                    out.push(s);
                    continue;
                }
                Some(Code::Jump(to)) => s.procs[me].0 = *to,
                Some(Code::Unless((local, op, n), to)) => s.procs[me].0 = if holds(locals[*local], op, *n) { pc + 1 } else { *to },
                Some(Code::Do(stmt)) => {
                    s.procs[me].0 += 1;
                    match stmt {
                        Stmt::Set(k, e) | Stmt::Through(k, e) => s.procs[me].1[*k] = eval(e, &locals),
                        Stmt::Ghost(e) => s.ghost = eval(e, &locals),
                        Stmt::Send(_, _, variant, e, flag) | Stmt::Reply(variant, e, flag) => {
                            let to = match stmt {
                                Stmt::Send(set, Index::Const(k), ..) => self.base(*set) + k,
                                Stmt::Send(set, Index::Own, ..) => self.base(*set) + own,
                                _ => usize::from(std::mem::take(&mut s.procs[me].1[SENDER])) - 1,
                            };
                            let m = (*variant, if *variant < 2 { eval(e, &locals) } else { 0 }, *variant == 1 && *flag);
                            s.sent.insert((to, me, m));
                            let p = &self.procs[self.members()[to].0];
                            for copies in usize::from(!p.lossy)..=1 + usize::from(p.duplicating) {
                                let mut s = s.clone();
                                s.boxes[to].extend((0..copies).map(|_| (me, m)));
                                if p.unordered {
                                    s.boxes[to].sort_unstable();
                                }
                                if s.boxes[to].len() > WAITING {
                                    *cut = true;
                                } else {
                                    open.push((s, false));
                                }
                            }
                            continue;
                        }
                        _ => unreachable!("a statement with its own code"),
                    }
                }
            }
            open.push((s, false));
        }
    }

    /// The same program with mailboxes that lose and repeat nothing.
    #[allow(dead_code)]
    pub fn delivered(&self) -> Program {
        let mut program = self.clone();
        for p in &mut program.procs {
            (p.lossy, p.duplicating) = (false, false);
        }
        program
    }

    /// What the network must do in every run that breaks the claim: with this taken away, none does.
    #[allow(dead_code)]
    pub fn needs(&self) -> String {
        type Keep = fn(&mut Proc);
        let kinds: [(&str, Keep); 3] = [("loss", |p| p.lossy = false), ("a repeat", |p| p.duplicating = false), ("another order", |p| p.unordered = false)];
        let holds = |kept: &[Keep]| {
            let mut program = self.clone();
            program.procs.iter_mut().for_each(|p| kept.iter().for_each(|keep| keep(p)));
            matches!(program.run(1_000), Outcome::Holds { stopped: false })
        };
        let needed: Vec<&str> = kinds.iter().filter(|(_, keep)| holds(&[*keep])).map(|(name, _)| *name).collect();
        match needed.is_empty() {
            false => needed.join(" and "),
            true if holds(&[kinds[0].1, kinds[1].1]) => "loss or a repeat".to_owned(),
            true => "nothing of the network's kind".to_owned(),
        }
    }

    /// Runs every interleaving and says what became of the claim.
    pub fn run(&self, limit: usize) -> Outcome {
        let codes = self.codes();
        let mut holds = true;
        let done = self.explore(limit, &mut |s, _| {
            holds = self.claimed(&self.claim, s, &codes);
            holds
        });
        match done {
            _ if !holds => Outcome::Broken,
            None => Outcome::Unfinished,
            Some(stopped) => Outcome::Holds { stopped },
        }
    }

    /// Whether some run panics, and whether one ends with a process that waits, if none is a daemon. Runs
    /// that a limit cuts short show neither.
    #[allow(dead_code)]
    pub fn faults(&self, limit: usize) -> (bool, bool) {
        let codes = self.codes();
        let (mut panics, mut stuck) = (false, false);
        self.steps(limit, &mut |_, _| true, &mut |s, moves| {
            stuck |= !moves && s.procs.iter().zip(&codes).any(|(p, code)| p.0 < code.len());
        }, &mut panics);
        (panics, stuck)
    }

    /// The program where a process that waits forever is an error.
    #[allow(dead_code)]
    pub fn patient(&self) -> String {
        self.source().replace(" daemon mailbox", " mailbox")
    }

    /// Visits every state, with its distance from the first, until `visit` says to stop. Returns whether some process panicked, or nothing if a
    /// limit left states out.
    fn explore(&self, limit: usize, visit: &mut dyn FnMut(&State, usize) -> bool) -> Option<bool> {
        let mut stopped = false;
        let whole = self.steps(limit, visit, &mut |_, _| {}, &mut stopped);
        whole.then_some(stopped)
    }

    /// The same, where `after` hears whether a state has a step, and `stopped` says whether one panics as
    /// soon as it is known. Returns whether no state was left out.
    fn steps(&self, limit: usize, visit: &mut dyn FnMut(&State, usize) -> bool, after: &mut dyn FnMut(&State, bool), stopped: &mut bool) -> bool {
        let codes = self.codes();
        let mut seen = HashSet::from([self.first()]);
        let mut open = VecDeque::from([(self.first(), 0)]);
        let mut cut = false;
        while let Some((state, depth)) = open.pop_front() {
            if !visit(&state, depth) || seen.len() > limit {
                return false;
            }
            let mut next = Vec::new();
            let mut ends = false;
            let before = std::mem::take(&mut cut);
            for (me, code) in codes.iter().enumerate() {
                match code.get(state.procs[me].0) {
                    Some(Code::Do(_)) => self.finish(me, code, state.clone(), true, &mut next, &mut cut),
                    Some(Code::Point) => {
                        let mut s = state.clone();
                        s.procs[me].0 += 1;
                        self.finish(me, code, s, false, &mut next, &mut cut);
                    }
                    Some(Code::Receive(arms, defer, timeout, first)) => {
                        for k in self.eligible(&state, me, *defer) {
                            let mut s = state.clone();
                            let (from, m) = s.boxes[me].remove(k);
                            s.received.insert((me, from, m));
                            let arm = arms.iter().position(|a| {
                                let mut locals = state.procs[me].1;
                                let fits = a.pattern.takes(&m, &mut locals) && a.guard.is_none_or(|(l, op, n)| holds(locals[l], op, n));
                                if fits {
                                    s.procs[me].1 = locals;
                                }
                                fits
                            });
                            let Some(arm) = arm else {
                                (*stopped, ends) = (true, true);
                                continue;
                            };
                            if let Some(Stmt::Reply(..)) = arms[arm].body.first() {
                                s.procs[me].1[SENDER] = from as u8 + 1;
                            }
                            s.procs[me].0 = first + arm;
                            self.finish(me, code, s, false, &mut next, &mut cut);
                        }
                        if *timeout {
                            let mut s = state.clone();
                            s.procs[me].0 = first + arms.len();
                            self.finish(me, code, s, false, &mut next, &mut cut);
                        }
                    }
                    _ => {}
                }
            }
            after(&state, ends || cut || !next.is_empty());
            cut |= before;
            open.extend(next.into_iter().filter(|s| seen.insert(s.clone())).map(|s| (s, depth + 1)));
        }
        !cut
    }

    fn stmts(&self, stmts: &[Stmt], pad: usize, out: &mut String) {
        for s in stmts {
            out.push_str(&"    ".repeat(pad));
            match s {
                Stmt::Set(k, e) => writeln!(out, "{} = {};", name(*k), expression(e)).unwrap(),
                Stmt::Through(k, e) => writeln!(out, "{{ let v: u8 = {}; let r = &mut {}; *r = v; }}", expression(e), name(*k)).unwrap(),
                Stmt::Ghost(e) => writeln!(out, "aux {{ g = {}; }}", expression(e)).unwrap(),
                Stmt::Send(set, index, variant, e, flag) => {
                    let to = self.end(*set, &match index {
                        Index::Const(k) => k.to_string(),
                        Index::Own => if self.procs[*set].count > 1 { "i".into() } else { "0".into() },
                    });
                    writeln!(out, "send to {to}: {};", message(*variant, e, *flag)).unwrap();
                }
                Stmt::Reply(variant, e, flag) => writeln!(out, "send to {}: {};", self.sender(), message(*variant, e, *flag)).unwrap(),
                Stmt::Point(k) => writeln!(out, "label l{k};").unwrap(),
                Stmt::Break => writeln!(out, "break;").unwrap(),
                Stmt::If(cond, then, otherwise) => {
                    writeln!(out, "if {} {{", condition(cond)).unwrap();
                    self.stmts(then, pad + 1, out);
                    writeln!(out, "{}}} else {{", "    ".repeat(pad)).unwrap();
                    self.stmts(otherwise, pad + 1, out);
                    writeln!(out, "{}}}", "    ".repeat(pad)).unwrap();
                }
                Stmt::Loop(body) => {
                    out.push_str("loop {\n");
                    self.stmts(body, pad + 1, out);
                    writeln!(out, "{}}}", "    ".repeat(pad)).unwrap();
                }
                Stmt::Receive(arms, defer, timeout) => {
                    let inner = "    ".repeat(pad + 1);
                    out.push_str("receive {\n");
                    for arm in arms {
                        let guard = arm.guard.as_ref().map_or_else(String::new, |g| format!(" if {}", condition(g)));
                        let from = if let Some(Stmt::Reply(..)) = arm.body.first() { format!(" from {}", self.sender()) } else { String::new() };
                        writeln!(out, "{inner}{}{from}{guard} => {{", arm.pattern.source()).unwrap();
                        self.stmts(&arm.body, pad + 2, out);
                        writeln!(out, "{inner}}}").unwrap();
                    }
                    if let Some(v) = defer {
                        writeln!(out, "{inner}defer Msg::{} {{ .. }};", VARIANTS[*v]).unwrap();
                    }
                    if let Some(body) = timeout {
                        writeln!(out, "{inner}else => {{").unwrap();
                        self.stmts(body, pad + 2, out);
                        writeln!(out, "{inner}}}").unwrap();
                    }
                    writeln!(out, "{}}}", "    ".repeat(pad)).unwrap();
                }
            }
        }
    }

    /// What an arm calls the sender: the name of a process set, if one has several members.
    fn sender(&self) -> String {
        self.procs.iter().position(|p| p.count > 1).map_or_else(|| "who".into(), |k| format!("p{k}"))
    }

    fn end(&self, set: usize, index: &str) -> String {
        if self.procs[set].count > 1 { format!("p{set}[{index}]") } else { format!("p{set}") }
    }

    fn shape(&self, shape: &Shape, number: Option<&str>, from: Option<&str>) -> String {
        let number = number.map(str::to_owned).or(shape.number.map(|n| n.to_string()));
        let mut fields: Vec<String> = number.into_iter().map(|n| format!("n: {n}")).collect();
        fields.extend(shape.flag.map(|f| format!("ok: {f}")));
        fields.push("..".into());
        let mut out = format!("Msg::{} {{ {} }}", VARIANTS[shape.variant], fields.join(", "));
        for (word, end) in [("from", &shape.from), ("to", &shape.to)] {
            if let Some((set, k)) = end {
                let index = if word == "from" { from.map(str::to_owned) } else { None }.or(k.map(|k| k.to_string()));
                match index {
                    Some(k) => write!(out, " {word} {}", self.end(*set, &k)).unwrap(),
                    None => write!(out, " {word} p{set}").unwrap(),
                }
            }
        }
        out
    }

    /// A shape whose ends name no single process, for a quantifier to bind.
    fn wide(shape: &Shape) -> Shape {
        let all = |end: &Option<(usize, Option<usize>)>| end.map(|(set, _)| (set, None));
        Shape { from: all(&shape.from), to: all(&shape.to), ..shape.clone() }
    }

    /// The claim as the program states it.
    fn said(&self) -> String {
        match &self.claim {
            Claim::Ghost(op, n) => format!("g {op} {n}"),
            Claim::Done(set, local, op, n) => format!("forall p in p{set} {{ !p.done() || p.{} {op} {n} }}", name(*local)),
            Claim::Pair(x, n, y, m) => format!("forall p in p{x} {{ forall q in p{y} {{ !(p.a == {n} && q.b == {m}) }} }}"),
            Claim::Never(seen, shape) => format!("!{seen}({})", self.shape(shape, None, None)),
            Claim::Waiting(shape, n) => format!("waiting({}) <= {n}", self.shape(shape, None, None)),
            Claim::Follows(a, b) => format!("!received({}) || sent({})", self.shape(a, None, None), self.shape(b, None, None)),
            Claim::Before(a, b) => format!("!received({}) || received({})", self.shape(a, None, None), self.shape(b, None, None)),
            Claim::Behind(shape, earlier) => {
                let text = self.shape(shape, None, None);
                let (kind, ends) = (format!("Msg::{}", VARIANTS[shape.variant]), &text[text.find(" }").unwrap() + 2..]);
                format!("!behind({kind}, Msg::{}{ends})", VARIANTS[*earlier])
            }
            Claim::Told(set, n, shape) => format!("forall p in p{set} {{ p.a != {n} || sent({}) }}", self.shape(shape, None, None)),
            Claim::Each(seen, shape, op, n) => format!("forall {} in {seen} {{ n {op} {n} }}", self.shape(shape, Some("n"), None)),
            Claim::Own(shape, n) => {
                let set = shape.from.unwrap().0;
                let k = if self.procs[set].count > 1 { "k" } else { "0" };
                format!("forall {} in sent {{ p{set}[{k}].a == n || n != {n} }}", self.shape(shape, Some("n"), (k == "k").then_some("k")))
            }
        }
    }

    pub fn source(&self) -> String {
        let mut out = String::from("#[derive(Clone, Copy)]\nenum Msg { A { n: u8 }, B { n: u8, ok: bool }, C }\naux g: u8 = 0;\n");
        let many = self.procs.iter().map(|p| p.count).max().unwrap_or(1);
        let given = self.given.filter(|_| many > 1);
        if let Some(given) = given {
            writeln!(out, "{}", given.item("N", "usize", many as u64)).unwrap();
        }
        for (k, p) in self.procs.iter().enumerate() {
            let end = if given.is_some() { "N".to_owned() } else { p.count.to_string() };
            let many = if p.count > 1 { format!("[i in 0..{end}]") } else { String::new() };
            let words = [(p.unordered, "unordered"), (p.lossy, "lossy"), (p.duplicating, "duplicating")];
            let words: Vec<&str> = words.iter().filter(|(on, _)| *on).map(|(_, w)| *w).collect();
            let kind = if words.is_empty() { String::new() } else { format!("({})", words.join(", ")) };
            let reply = if p.unordered { "" } else { ", reply Msg" };
            writeln!(out, "proc p{k}{many} daemon mailbox<Msg{reply}>{kind} {{\n    let mut a: u8 = 0;\n    let mut b: u8 = 0;").unwrap();
            self.stmts(&p.body, 1, &mut out);
            out.push_str("}\n");
        }
        writeln!(out, "invariant claim: {};", self.said()).unwrap();
        out
    }
}
