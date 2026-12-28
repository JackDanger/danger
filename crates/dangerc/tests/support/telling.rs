//! Random programs that put quantifiers over sets and over messages, sizes of sets, and predicates
//! about messages in every place an expression may stand, each with its own exhaustive run.
//!
//! A proof knows a set or a network only at the members it names, so each of these is an
//! approximation, and one that is safe in one place is wrong in another.

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::fmt::Write;

use super::programs::Rng;

/// Runs in which the mailbox holds more messages than this are cut short.
const WAITING: usize = 4;
/// The claims considered for each program.
const CANDIDATES: usize = 16;

/// A message: its variant, and the number that `A` carries.
type Message = (usize, u64);

#[derive(Clone, Copy, Debug, PartialEq)]
enum Term {
    X,
    Most,
    /// The local of the process that moves.
    V,
    /// What the innermost quantifier, or the one around it, binds.
    Bound(usize),
    /// That less a number, which may overflow.
    Less(usize, u64),
    /// A number divided by it, which may panic.
    Over(usize, u64),
    Number(u64),
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Seen {
    Sent,
    Received,
    Waiting,
}

#[derive(Clone, Debug)]
struct Which {
    variant: usize,
    number: Option<Term>,
    from: Option<u64>,
}

#[derive(Clone, Debug)]
enum Cond {
    Flag,
    Compare(Term, &'static str, Term),
    Not(Box<Cond>),
    Both(Box<Cond>, Box<Cond>),
    Either(Box<Cond>, Box<Cond>),
    Same(Box<Cond>, Box<Cond>),
    If(Box<Cond>, Box<Cond>, Box<Cond>),
    /// Named before it is used, and then negated.
    Named(Box<Cond>),
    /// Written over a name that held something else, and then negated.
    Written(Box<Cond>),
    /// Turned into a number and compared with 0.
    Cast(Box<Cond>),
    /// The first of an array.
    Listed(Box<Cond>),
    /// Every, or some, member of the set that `keep` keeps, less `by`.
    Each {
        all: bool,
        keep: Option<Box<Cond>>,
        by: u64,
        body: Box<Cond>,
    },
    /// How many members of the set `keep` keeps.
    Count(Option<Box<Cond>>, &'static str, u64),
    Empty,
    Contains(Term),
    /// Every, or some, message `A`, with its number and perhaps its sender bound.
    Told {
        all: bool,
        seen: Seen,
        from: bool,
        body: Box<Cond>,
    },
    Was(Seen, Which),
    Waits(Which, &'static str, u64),
}

#[derive(Clone, Debug)]
enum Ghost {
    Insert(Term),
    Keep(Cond),
    Pick(Cond, u64, u64),
    When(Cond, u64),
    Unless(Cond, u64),
}

#[derive(Clone, Debug)]
enum Step {
    Load,
    Add,
    Send(usize, Option<u64>),
}

#[derive(Clone, Debug)]
struct Arm {
    /// The variant, and a condition on what it carries.
    takes: Option<(usize, Option<Cond>)>,
    ghost: Vec<Ghost>,
}

pub struct Telling {
    ordered: bool,
    lossy: bool,
    duplicating: bool,
    steps: Vec<(Step, Vec<Ghost>)>,
    rounds: Vec<Vec<Arm>>,
    claims: Vec<Cond>,
    /// Whether there are `N` senders, or two.
    many: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    /// The state of proofs, that code may write and no other code read.
    Ghost,
    Guard,
    Claim,
}

/// Why an evaluation has no value: a run ends there.
#[derive(Debug, PartialEq)]
enum Ended {
    Overflow,
    Panic,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    x: u64,
    set: BTreeSet<u64>,
    flag: bool,
    most: u64,
    /// Where each sender is, and its local.
    senders: Vec<(usize, u64)>,
    round: usize,
    sent: BTreeSet<(usize, Message)>,
    received: BTreeSet<(usize, Message)>,
    /// With an unordered network the sender is not kept.
    waiting: Vec<(usize, Message)>,
    /// Whether a claim has overflowed on the way here.
    over: bool,
}

/// Whether some run contradicts a claim before any claim overflows, and after.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Broken {
    early: bool,
    late: bool,
}

impl Broken {
    /// Whether a run contradicts a proof, which may hold only up to the first overflow.
    pub fn despite(self, given: bool) -> bool {
        self.early || self.late && !given
    }
}

struct Env<'s> {
    state: &'s State,
    v: u64,
    bound: Vec<u64>,
}

fn compare(op: &str, a: u64, b: u64) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        _ => a >= b,
    }
}

impl Term {
    /// `deep` is how many names the quantifiers around it bind.
    fn text(self, deep: usize) -> String {
        let name = |out: usize| format!("j{}", deep - 1 - out);
        match self {
            Term::X => "x".into(),
            Term::Most => "most".into(),
            Term::V => "v".into(),
            Term::Bound(k) => name(k),
            Term::Less(k, n) => format!("{} - {n}", name(k)),
            Term::Over(k, n) => format!("{n} / {}", name(k)),
            Term::Number(n) => n.to_string(),
        }
    }

    fn value(self, env: &Env<'_>) -> Result<u64, Ended> {
        let bound = |k: usize| env.bound[env.bound.len() - 1 - k];
        Ok(match self {
            Term::X => env.state.x,
            Term::Most => env.state.most,
            Term::V => env.v,
            Term::Bound(k) => bound(k),
            Term::Less(k, n) => bound(k).checked_sub(n).ok_or(Ended::Overflow)?,
            Term::Over(k, n) => n.checked_div(bound(k)).ok_or(Ended::Panic)?,
            Term::Number(n) => n,
        })
    }
}

impl Seen {
    fn word(self) -> &'static str {
        match self {
            Seen::Sent => "sent",
            Seen::Received => "received",
            Seen::Waiting => "waiting",
        }
    }
}

impl Which {
    fn text(&self, deep: usize) -> String {
        let mut out = match (self.variant, self.number) {
            (0, Some(n)) => format!("M::A {{ v: {} }}", n.text(deep)),
            (0, None) => "M::A { .. }".into(),
            _ => "M::B".into(),
        };
        if let Some(from) = self.from {
            write!(out, " from w[{from}]").unwrap();
        }
        out + " to s"
    }

    fn is(&self, from: usize, message: Message, env: &Env<'_>) -> Result<bool, Ended> {
        Ok(self.from.is_none_or(|f| f as usize == from)
            && self.variant == message.0
            && match self.number {
                Some(n) if self.variant == 0 => n.value(env)? == message.1,
                _ => true,
            })
    }
}

impl State {
    fn seen(&self, seen: Seen) -> Vec<(usize, Message)> {
        match seen {
            Seen::Sent => self.sent.iter().copied().collect(),
            Seen::Received => self.received.iter().copied().collect(),
            Seen::Waiting => self.waiting.clone(),
        }
    }
}

/// Where a condition stands: its place, whether receivers know who sent a message, and how many
/// names are bound.
#[derive(Clone, Copy)]
struct Around {
    place: Place,
    ordered: bool,
    deep: usize,
}

impl Cond {
    fn body(rng: &mut Rng, around: Around, left: usize) -> Cond {
        let around = Around {
            deep: around.deep + 1,
            ..around
        };
        let on = match rng.below(9) {
            0 => Term::Less(0, rng.pick(&[1, 2])),
            1 => Term::Over(0, rng.pick(&[1, 3])),
            2 if around.deep > 1 => Term::Bound(1),
            _ => Term::Bound(0),
        };
        let to = match rng.below(6) {
            0 if around.deep > 1 => Term::Bound(1),
            1 if around.place == Place::Claim => rng.pick(&[Term::X, Term::Most]),
            _ => Term::Number(rng.pick(&[0, 1, 2, 3])),
        };
        let body = Cond::Compare(on, rng.pick(&["==", "==", "!=", "<", "<="]), to);
        if rng.chance(70) {
            return body;
        }
        let other = if left > 0 && rng.chance(50) {
            Cond::random(rng, around, left - 1)
        } else {
            Cond::Compare(Term::Bound(0), "==", Term::Number(rng.pick(&[0, 1])))
        };
        match rng.below(3) {
            0 => Cond::Both(Box::new(other), Box::new(body)),
            1 => Cond::Either(Box::new(other), Box::new(body)),
            _ => Cond::Either(Box::new(body), Box::new(other)),
        }
    }

    fn random(rng: &mut Rng, around: Around, left: usize) -> Cond {
        let word = |rng: &mut Rng| match around.place {
            Place::Claim if around.deep > 0 && rng.chance(40) => Term::Bound(0),
            Place::Claim => rng.pick(&[Term::X, Term::Most, Term::Most]),
            _ => Term::V,
        };
        let small = |rng: &mut Rng| rng.pick(&[0, 1, 1, 2, 3]);
        let inner = |rng: &mut Rng| Box::new(Cond::random(rng, around, left - 1));
        let which = |rng: &mut Rng| Which {
            variant: usize::from(rng.chance(25)),
            number: rng.chance(75).then(|| {
                if around.deep > 0 && rng.chance(50) {
                    Term::Bound(0)
                } else {
                    Term::Number(rng.pick(&[0, 1, 2, 3]))
                }
            }),
            from: None,
        };
        let sender = |rng: &mut Rng, seen: Seen, which: Which| {
            let from = ((around.ordered || seen == Seen::Sent) && rng.chance(30))
                .then(|| rng.below(2) as u64);
            Which { from, ..which }
        };
        let base = match around.place {
            Place::Guard => 3,
            Place::Ghost => 14,
            Place::Claim => 20,
        };
        let pick = rng.below(base + if left == 0 { 0 } else { 11 });
        match if pick >= base {
            100 + pick - base
        } else {
            pick
        } {
            0 | 1 if around.place == Place::Claim => Cond::Flag,
            0..=2 => Cond::Compare(
                word(rng),
                rng.pick(&["==", "!=", "<", "<=", ">"]),
                Term::Number(small(rng)),
            ),
            3..=8 => {
                let keep = rng.chance(35).then(|| Box::new(Cond::body(rng, around, 0)));
                let by = if rng.chance(20) { rng.pick(&[1, 2]) } else { 0 };
                Cond::Each {
                    all: rng.chance(50),
                    keep,
                    by,
                    body: Box::new(Cond::body(rng, around, left)),
                }
            }
            9..=11 => {
                let keep = rng.chance(60).then(|| Box::new(Cond::body(rng, around, 0)));
                Cond::Count(
                    keep,
                    rng.pick(&["==", "!=", "<=", ">"]),
                    rng.pick(&[0, 0, 1]),
                )
            }
            12 => Cond::Empty,
            13 => Cond::Contains(if around.place == Place::Ghost && rng.chance(50) {
                Term::V
            } else {
                Term::Number(small(rng))
            }),
            14..=16 => {
                let seen = rng.pick(&[Seen::Sent, Seen::Sent, Seen::Received, Seen::Waiting]);
                let from = (around.ordered || seen == Seen::Sent) && rng.chance(35);
                Cond::Told {
                    all: rng.chance(50),
                    seen,
                    from,
                    body: Box::new(Cond::body(rng, around, left)),
                }
            }
            17 | 18 => {
                let seen = rng.pick(&[Seen::Sent, Seen::Received]);
                let which = which(rng);
                Cond::Was(seen, sender(rng, seen, which))
            }
            19 => {
                let which = which(rng);
                Cond::Waits(
                    sender(rng, Seen::Waiting, which),
                    rng.pick(&["==", "<=", ">"]),
                    rng.pick(&[0, 1, 2]),
                )
            }
            100 | 101 => Cond::Not(inner(rng)),
            102 => Cond::Both(inner(rng), inner(rng)),
            103 | 104 => Cond::Either(inner(rng), inner(rng)),
            105 => Cond::Same(inner(rng), inner(rng)),
            106 => Cond::If(inner(rng), inner(rng), inner(rng)),
            107 => Cond::Named(inner(rng)),
            108 => Cond::Written(inner(rng)),
            109 => Cond::Cast(inner(rng)),
            _ => Cond::Listed(inner(rng)),
        }
    }

    fn text(&self, deep: usize) -> String {
        let chain = |keep: &Option<Box<Cond>>| match keep {
            Some(keep) => format!(
                "seen.iter().copied().filter(|j{deep}| {{ let j{deep} = *j{deep}; {} }})",
                keep.text(deep + 1)
            ),
            None => "seen.iter().copied()".into(),
        };
        match self {
            Cond::Flag => "flag".into(),
            Cond::Compare(a, op, b) => format!("({}) {op} ({})", a.text(deep), b.text(deep)),
            Cond::Not(c) => format!("!({})", c.text(deep)),
            Cond::Both(a, b) => format!("(({}) && ({}))", a.text(deep), b.text(deep)),
            Cond::Either(a, b) => format!("(({}) || ({}))", a.text(deep), b.text(deep)),
            Cond::Same(a, b) => format!("(({}) == ({}))", a.text(deep), b.text(deep)),
            Cond::If(c, a, b) => format!(
                "(if {} {{ {} }} else {{ {} }})",
                c.text(deep),
                a.text(deep),
                b.text(deep)
            ),
            Cond::Named(c) => format!("{{ let ok: bool = {}; !ok }}", c.text(deep)),
            Cond::Written(c) => {
                format!("{{ let mut ok: bool = true; ok = {}; !ok }}", c.text(deep))
            }
            Cond::Cast(c) => format!("((({}) as u8) == 0)", c.text(deep)),
            Cond::Listed(c) => format!("[{}, true][0]", c.text(deep)),
            Cond::Each {
                all,
                keep,
                by,
                body,
            } => {
                let minus = if *by == 0 {
                    String::new()
                } else {
                    format!(".map(|j{deep}| j{deep} - {by})")
                };
                format!(
                    "{}{minus}.{}(|j{deep}| {})",
                    chain(keep),
                    if *all { "all" } else { "any" },
                    body.text(deep + 1)
                )
            }
            Cond::Count(None, op, n) => format!("(seen.len() {op} {n})"),
            Cond::Count(keep, op, n) => format!("({}.count() {op} {n})", chain(keep)),
            Cond::Empty => "seen.is_empty()".into(),
            Cond::Contains(t) => format!("seen.contains(&({}))", t.text(deep)),
            Cond::Told {
                all,
                seen,
                from,
                body,
            } => format!(
                "({} M::A {{ v: j{deep} }}{} to s in {} {{ {} }})",
                if *all { "forall" } else { "exists" },
                if *from {
                    format!(" from w[k{deep}]")
                } else {
                    String::new()
                },
                seen.word(),
                if *from {
                    format!("k{deep} == 0 || ({})", body.text(deep + 1))
                } else {
                    body.text(deep + 1)
                },
            ),
            Cond::Was(seen, which) => format!("{}({})", seen.word(), which.text(deep)),
            Cond::Waits(which, op, n) => format!("(waiting({}) {op} {n})", which.text(deep)),
        }
    }

    fn holds(&self, env: &mut Env<'_>) -> Result<bool, Ended> {
        Ok(match self {
            Cond::Flag => env.state.flag,
            Cond::Compare(a, op, b) => compare(op, a.value(env)?, b.value(env)?),
            Cond::Not(c) | Cond::Named(c) | Cond::Written(c) | Cond::Cast(c) => !c.holds(env)?,
            Cond::Listed(c) => c.holds(env)?,
            Cond::Both(a, b) => a.holds(env)? && b.holds(env)?,
            Cond::Either(a, b) => a.holds(env)? || b.holds(env)?,
            Cond::Same(a, b) => a.holds(env)? == b.holds(env)?,
            Cond::If(c, a, b) => {
                if c.holds(env)? {
                    a.holds(env)?
                } else {
                    b.holds(env)?
                }
            }
            Cond::Each {
                all,
                keep,
                by,
                body,
            } => {
                for j in env.state.set.clone() {
                    if !keep.as_ref().map_or(Ok(true), |k| k.at(j, env))? {
                        continue;
                    }
                    if body.at(j.checked_sub(*by).ok_or(Ended::Overflow)?, env)? != *all {
                        return Ok(!all);
                    }
                }
                *all
            }
            Cond::Count(keep, op, n) => {
                let mut count = 0;
                for j in env.state.set.clone() {
                    count += u64::from(keep.as_ref().map_or(Ok(true), |k| k.at(j, env))?);
                }
                compare(op, count, *n)
            }
            Cond::Empty => env.state.set.is_empty(),
            Cond::Contains(t) => env.state.set.contains(&t.value(env)?),
            Cond::Told {
                all,
                seen,
                from,
                body,
            } => {
                for (sender, (_, v)) in env.state.seen(*seen).into_iter().filter(|(_, m)| m.0 == 0)
                {
                    if (*from && sender == 0 || body.at(v, env)?) != *all {
                        return Ok(!all);
                    }
                }
                *all
            }
            Cond::Was(seen, which) => {
                for (from, message) in env.state.seen(*seen) {
                    if which.is(from, message, env)? {
                        return Ok(true);
                    }
                }
                false
            }
            Cond::Waits(which, op, n) => {
                let mut count = 0;
                for (from, message) in &env.state.waiting {
                    count += u64::from(which.is(*from, *message, env)?);
                }
                compare(op, count, *n)
            }
        })
    }

    fn at(&self, j: u64, env: &mut Env<'_>) -> Result<bool, Ended> {
        env.bound.push(j);
        let holds = self.holds(env);
        env.bound.pop();
        holds
    }
}

impl Ghost {
    fn random(rng: &mut Rng, around: Around) -> Ghost {
        let cond = |rng: &mut Rng| {
            let left = if rng.chance(70) { 0 } else { 1 + rng.below(2) };
            Cond::random(rng, around, left)
        };
        let small = |rng: &mut Rng| rng.pick(&[0, 1, 2, 3]);
        match rng.below(10) {
            0..=3 => Ghost::Insert(if rng.chance(50) {
                Term::V
            } else {
                Term::Number(small(rng))
            }),
            4 | 5 => Ghost::Keep(cond(rng)),
            6 => Ghost::Pick(cond(rng), small(rng), small(rng)),
            7 | 8 => Ghost::When(cond(rng), small(rng)),
            _ => Ghost::Unless(cond(rng), small(rng)),
        }
    }

    fn text(&self) -> String {
        match self {
            Ghost::Insert(t) => format!("seen.insert({});", t.text(0)),
            Ghost::Keep(c) => format!("flag = {};", c.text(0)),
            Ghost::Pick(c, a, b) => format!("most = if {} {{ {a} }} else {{ {b} }};", c.text(0)),
            Ghost::When(c, n) => format!("if {} {{ most = {n}; }}", c.text(0)),
            Ghost::Unless(c, n) => {
                format!("let ok: bool = {}; if !ok {{ most = {n}; }}", c.text(0))
            }
        }
    }

    fn run(&self, state: &mut State, v: u64) -> Result<(), Ended> {
        let before = state.clone();
        let mut env = Env {
            state: &before,
            v,
            bound: Vec::new(),
        };
        match self {
            Ghost::Insert(t) => drop(state.set.insert(t.value(&env)?)),
            Ghost::Keep(c) => state.flag = c.holds(&mut env)?,
            Ghost::Pick(c, a, b) => state.most = if c.holds(&mut env)? { *a } else { *b },
            Ghost::When(c, n) => {
                if c.holds(&mut env)? {
                    state.most = *n
                }
            }
            Ghost::Unless(c, n) => {
                if !c.holds(&mut env)? {
                    state.most = *n
                }
            }
        }
        Ok(())
    }
}

fn ghosts(all: &[Ghost]) -> String {
    if all.is_empty() {
        return String::new();
    }
    format!(
        " aux {{ {} }}",
        all.iter().map(Ghost::text).collect::<Vec<_>>().join(" ")
    )
}

impl Telling {
    pub fn random(rng: &mut Rng) -> Telling {
        let ordered = rng.chance(60);
        let around = |place| Around {
            place,
            ordered,
            deep: 0,
        };
        let some = |rng: &mut Rng| {
            (0..rng.below(3))
                .map(|_| Ghost::random(rng, around(Place::Ghost)))
                .collect::<Vec<_>>()
        };
        let steps = (0..1 + rng.below(2))
            .map(|_| {
                let step = match rng.below(6) {
                    0 => Step::Load,
                    1 => Step::Add,
                    _ => Step::Send(
                        usize::from(rng.chance(25)),
                        rng.chance(60).then(|| rng.pick(&[0, 1, 2])),
                    ),
                };
                (step, some(rng))
            })
            .collect();
        let rounds = (0..rng.below(3))
            .map(|_| {
                let mut arms = Vec::new();
                for variant in 0..2 {
                    if rng.chance(60) {
                        let left = rng.below(2);
                        let guard = (variant == 0 && rng.chance(30))
                            .then(|| Cond::random(rng, around(Place::Guard), left));
                        arms.push(Arm {
                            takes: Some((variant, guard)),
                            ghost: some(rng),
                        });
                    }
                }
                arms.push(Arm {
                    takes: None,
                    ghost: Vec::new(),
                });
                arms
            })
            .collect();
        let told = [
            Cond::Not(Box::new(Cond::Flag)),
            Cond::Compare(Term::Most, "==", Term::Number(0)),
            Cond::Compare(Term::Most, "<=", Term::Number(1)),
        ];
        let mut claims: Vec<Cond> = if rng.chance(50) {
            told.into()
        } else {
            Vec::new()
        };
        claims.extend((0..CANDIDATES).map(|_| {
            let left = rng.pick(&[0, 1, 1, 2, 3]);
            Cond::random(rng, around(Place::Claim), left)
        }));
        let mut out = Telling {
            ordered,
            lossy: rng.chance(30),
            duplicating: rng.chance(30),
            steps,
            rounds,
            claims,
            many: rng.chance(50),
        };
        out.choose(rng);
        out
    }

    /// Keeps a claim or two that start true. Most are ones that a later state breaks, since only
    /// those can show a proof to be wrong.
    fn choose(&mut self, rng: &mut Rng) {
        let start = self.start(2);
        let begins: Vec<bool> = self
            .claims
            .iter()
            .map(|c| {
                c.holds(&mut Env {
                    state: &start,
                    v: 0,
                    bound: Vec::new(),
                }) == Ok(true)
            })
            .collect();
        let (wanted, most) = (rng.chance(75), 1 + usize::from(rng.chance(30)));
        let broken = self.broken(true, 2_000).unwrap_or_else(|| {
            vec![
                Broken {
                    early: wanted,
                    late: false
                };
                self.claims.len()
            ]
        });
        let mut at = 0..;
        self.claims.retain(|_| {
            at.next()
                .is_some_and(|k| begins[k] && broken[k].early == wanted)
        });
        self.claims.truncate(most);
        if self.claims.is_empty() {
            self.claims.push(Cond::Flag);
        }
    }

    fn start(&self, senders: usize) -> State {
        State {
            x: 0,
            set: BTreeSet::new(),
            flag: false,
            most: 0,
            senders: (0..senders).map(|i| (0, i as u64)).collect(),
            round: 0,
            sent: BTreeSet::new(),
            received: BTreeSet::new(),
            waiting: Vec::new(),
            over: false,
        }
    }

    pub fn source(&self) -> String {
        let kinds: Vec<&str> = [
            (!self.ordered, "unordered"),
            (self.lossy, "lossy"),
            (self.duplicating, "duplicating"),
        ]
        .iter()
        .filter(|(is, _)| *is)
        .map(|(_, w)| *w)
        .collect();
        let kinds = if kinds.is_empty() {
            String::new()
        } else {
            format!("({})", kinds.join(", "))
        };
        let size = if self.many { "N" } else { "2" };
        let mut out = format!(
            "use std::collections::BTreeSet;\nparam N: usize = 2;\n\
             #[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]\nenum M {{ A {{ v: u64 }}, B }}\n\
             shared x: u64 = 0;\naux seen: BTreeSet<u64> = BTreeSet::new();\naux flag: bool = false;\naux most: u64 = 0;\n\
             proc w[i in 0..{size}] {{\n    let mut v: u64 = i as u64;\n"
        );
        for (step, ghost) in &self.steps {
            let step = match step {
                Step::Load => "v = load x;".into(),
                Step::Add => "fetch x += 1;".into(),
                Step::Send(0, n) => format!(
                    "send to s: M::A {{ v: {} }};",
                    n.map_or("v".into(), |n| n.to_string())
                ),
                Step::Send(..) => "send to s: M::B;".into(),
            };
            writeln!(out, "    {step}{}", ghosts(ghost)).unwrap();
        }
        writeln!(out, "}}\nproc s daemon mailbox<M>{kinds} {{").unwrap();
        for arms in &self.rounds {
            out.push_str("    receive {\n");
            for arm in arms {
                let pattern = match &arm.takes {
                    Some((0, None)) => "M::A { v }".into(),
                    Some((0, Some(guard))) => format!("M::A {{ v }} if {}", guard.text(0)),
                    Some(_) => "M::B".into(),
                    None => "_".to_owned(),
                };
                let number = if pattern == "M::B" && !arm.ghost.is_empty() {
                    " let v: u64 = 0;"
                } else {
                    ""
                };
                writeln!(
                    out,
                    "        {pattern} => {{{number}{} }},",
                    ghosts(&arm.ghost)
                )
                .unwrap();
            }
            out.push_str("    }\n");
        }
        out.push_str("}\n");
        for (k, claim) in self.claims.iter().enumerate() {
            writeln!(out, "invariant c{k}: {};", claim.text(0)).unwrap();
        }
        out
    }

    /// Which claims some run contradicts, with the model's number of senders or with any small one,
    /// or nothing if there are too many runs. A run ends where its code overflows or panics, and a
    /// claim that panics is broken.
    pub fn broken(&self, pinned: bool, most: usize) -> Option<Vec<Broken>> {
        let mut broken = vec![Broken::default(); self.claims.len()];
        let sizes = if pinned || !self.many { 2..=2 } else { 1..=3 };
        for n in sizes {
            let start = self.start(n);
            let mut seen = HashSet::from([start.clone()]);
            let mut left = VecDeque::from([start]);
            while let Some(mut state) = left.pop_front() {
                let said: Vec<Result<bool, Ended>> = self
                    .claims
                    .iter()
                    .map(|c| {
                        c.holds(&mut Env {
                            state: &state,
                            v: 0,
                            bound: Vec::new(),
                        })
                    })
                    .collect();
                state.over |= said.contains(&Err(Ended::Overflow));
                for (said, broken) in said.iter().zip(&mut broken) {
                    if *said != Ok(true) {
                        broken.early |= !state.over;
                        broken.late |= state.over;
                    }
                }
                for next in self.next(&state) {
                    if seen.insert(next.clone()) {
                        left.push_back(next);
                    }
                }
                if seen.len() > most {
                    return None;
                }
            }
        }
        Some(broken)
    }

    fn next(&self, state: &State) -> Vec<State> {
        let mut out = Vec::new();
        for (at, (pc, v)) in state.senders.iter().enumerate() {
            let Some((step, ghost)) = self.steps.get(*pc) else {
                continue;
            };
            let mut next = state.clone();
            next.senders[at].0 += 1;
            let mut every = Vec::new();
            match step {
                Step::Load => {
                    next.senders[at].1 = state.x;
                    every.push(next);
                }
                Step::Add => {
                    next.x += 1;
                    every.push(next);
                }
                Step::Send(variant, n) => {
                    let message = (*variant, if *variant == 0 { n.unwrap_or(*v) } else { 0 });
                    next.sent.insert((at, message));
                    for copies in usize::from(!self.lossy)..=1 + usize::from(self.duplicating) {
                        let mut next = next.clone();
                        for _ in 0..copies {
                            let entry = (if self.ordered { at } else { usize::MAX }, message);
                            let place = if self.ordered {
                                next.waiting.partition_point(|(s, _)| *s <= at)
                            } else {
                                next.waiting.partition_point(|m| *m <= entry)
                            };
                            next.waiting.insert(place, entry);
                        }
                        if next.waiting.len() <= WAITING * state.senders.len() {
                            every.push(next);
                        }
                    }
                }
            }
            for mut next in every {
                let v = next.senders[at].1;
                if ghost.iter().all(|g| g.run(&mut next, v).is_ok()) {
                    out.push(next);
                }
            }
        }
        let Some(arms) = self.rounds.get(state.round) else {
            return out;
        };
        for (k, (from, message)) in state.waiting.iter().enumerate() {
            if self.ordered && state.waiting[..k].iter().any(|(other, _)| other == from) {
                continue;
            }
            let mut next = state.clone();
            next.waiting.remove(k);
            next.received.insert((*from, *message));
            next.round += 1;
            for arm in arms {
                let takes = match &arm.takes {
                    None => Ok(true),
                    Some((variant, _)) if *variant != message.0 => Ok(false),
                    Some((_, None)) => Ok(true),
                    Some((_, Some(guard))) => guard.holds(&mut Env {
                        state,
                        v: message.1,
                        bound: Vec::new(),
                    }),
                };
                match takes {
                    Ok(false) => continue,
                    Ok(true)
                        if arm
                            .ghost
                            .iter()
                            .all(|g| g.run(&mut next, message.1).is_ok()) =>
                    {
                        out.push(next.clone())
                    }
                    _ => {}
                }
                break;
            }
        }
        out
    }
}
