//! Random protocols that hand out numbers to any number of processes, for the facts that count.

use super::programs::Rng;
use std::collections::HashSet;
use std::fmt::Write;

/// One atomic step on the shared `x` and `y` and the process's own `t`.
#[derive(Clone, Copy, Debug)]
enum Step {
    Take(usize, u64),
    Read(usize),
    /// Reads the word until the comparison with `t` plus the number holds.
    Wait(usize, &'static str, u64),
    Give(usize, u64),
    Add(usize, u64),
    /// Ends the process if `t` is at least this.
    Stop(u64),
    /// Adds to the word if it is still `t`, and otherwise reads it again.
    Swap(usize, u64),
}

/// The words the protocol counts in.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Words {
    /// This many bits from 0, which no run here fills.
    Long(u32),
    /// 8 bits from shortly below their end, where `fetch` stops at an overflow.
    Byte,
    /// Sums that wrap, from shortly below the end of this many bits.
    Wrapping(u32),
}

impl Words {
    fn bits(self) -> u32 {
        match self {
            Words::Byte => 8,
            Words::Long(bits) | Words::Wrapping(bits) => bits,
        }
    }

    /// The sum, if a run gets past it.
    fn plus(self, a: u64, b: u64) -> Option<u64> {
        let (sum, over) = a.overflowing_add(b);
        let top = u64::MAX >> (64 - self.bits());
        if matches!(self, Words::Wrapping(_)) { Some(sum & top) } else { (!over && sum <= top).then_some(sum) }
    }

    fn sum(self, a: &str, b: u64) -> String {
        if matches!(self, Words::Wrapping(_)) { format!("{a}.wrapping_add({b})") } else { format!("{a} + {b}") }
    }
}

#[derive(Clone, Copy, Debug)]
enum Claim {
    /// `x <= y + N + a`, or `x < y + N` for nothing.
    Few(Option<u64>),
    /// Every number from `y + a` to `x` is what a process gets when it adds the second number to its
    /// `t`, and the process passes the test.
    Held(u64, u64, Test),
    /// How many processes pass the test, compared with this.
    Many(Pass, &'static str, Side),
    /// `x - y`, brought back into the word, is at most `N + a`.
    Apart(u64),
}

/// What a count asks of each process.
#[derive(Clone, Copy, Debug)]
enum Pass {
    Is(u64),
    AtLeast(u64),
    Odd,
    /// It has ended, or its `t` is this.
    Over(u64),
}

/// What a count is compared with.
#[derive(Clone, Copy, Debug)]
enum Side {
    Number(u64),
    Word(usize),
    All,
}

impl Pass {
    fn random(rng: &mut Rng) -> Self {
        match rng.below(6) {
            0 | 1 => Pass::Is(rng.pick(&[0, 1, 2])),
            2 | 3 => Pass::AtLeast(rng.pick(&[1, 1, 2])),
            4 => Pass::Odd,
            _ => Pass::Over(rng.pick(&[0, 1])),
        }
    }

    fn text(self) -> String {
        match self {
            Pass::Is(n) => format!("p[*i].t == {n}"),
            Pass::AtLeast(n) => format!("!(p[*i].t < {n})"),
            Pass::Odd => "p[*i].t & 1 == 1".into(),
            Pass::Over(n) => format!("p[*i].done() || p[*i].t == {n}"),
        }
    }

    fn passes(self, (at, t): (usize, u64)) -> bool {
        match self {
            Pass::Is(n) => t == n,
            Pass::AtLeast(n) => t >= n,
            Pass::Odd => t & 1 == 1,
            Pass::Over(n) => at == usize::MAX || t == n,
        }
    }
}

/// What else a claim asks of the process that holds a number.
#[derive(Clone, Copy, Debug)]
enum Test {
    None,
    /// `t < x`
    Below,
    /// `t >= y`
    Since,
    /// `t` or the number itself is not this.
    Not(u64),
    Other(u64),
}

impl Test {
    fn text(self) -> String {
        match self {
            Test::None => String::new(),
            Test::Below => "p[w].t < x && ".into(),
            Test::Since => "!(p[w].t < y) && ".into(),
            Test::Not(n) => format!("p[w].t != {n} && "),
            Test::Other(n) => format!("(j != {n} || p[w].t > {n}) && "),
        }
    }

    fn passes(self, [x, y]: [u64; 2], t: u64, j: u64) -> bool {
        match self {
            Test::None => true,
            Test::Below => t < x,
            Test::Since => t >= y,
            Test::Not(n) => t != n,
            Test::Other(n) => j != n || t > n,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Protocol {
    words: Words,
    start: u64,
    first: u64,
    steps: Vec<Step>,
    other: Vec<Step>,
    pub claims: Vec<(String, Shown)>,
}

#[derive(Clone, Copy, Debug)]
pub struct Shown(Claim);

const WORDS: [&str; 2] = ["x", "y"];

fn step(rng: &mut Rng) -> Step {
    let word = rng.below(2);
    match rng.below(12) {
        0..=2 => Step::Take(0, 1),
        3 => Step::Take(word, rng.pick(&[1, 2])),
        4 => Step::Read(word),
        5..=7 => Step::Wait(rng.pick(&[1, 1, 0]), rng.pick(&["==", ">=", ">"]), rng.pick(&[0, 0, 1])),
        8 => Step::Give(1, rng.pick(&[0, 1, 1])),
        9 => Step::Add(rng.pick(&[1, 1, 0]), 1),
        10 => Step::Give(word, rng.pick(&[0, 1])),
        _ => Step::Stop(rng.pick(&[1, 2, 3])),
    }
}

impl Protocol {
    pub fn random(rng: &mut Rng) -> Self {
        let mut steps = match rng.below(3) {
            0 => vec![Step::Take(0, 1), Step::Wait(1, "==", 0), Step::Give(1, 1)],
            1 => vec![Step::Take(0, 1), Step::Wait(1, ">=", 0), Step::Add(1, 1)],
            _ => (0..1 + rng.below(3)).map(|_| step(rng)).collect(),
        };
        for _ in 0..rng.below(3) {
            let (at, new) = (rng.below(steps.len() + 1), step(rng));
            if at < steps.len() && rng.chance(50) { steps[at] = new } else { steps.insert(at, new) }
        }
        let words = rng.pick(&[Words::Long(64), Words::Long(64), Words::Long(32), Words::Long(16), Words::Byte, Words::Wrapping(8), Words::Wrapping(64)]);
        let long = matches!(words, Words::Long(_));
        let start = if long { 0 } else { (u64::MAX >> (64 - words.bits())) - rng.below(3) as u64 };
        if let Words::Wrapping(_) = words {
            steps = steps
                .into_iter()
                .flat_map(|step| match step {
                    Step::Take(w, n) => vec![Step::Read(w), Step::Swap(w, n)],
                    Step::Add(w, n) => vec![Step::Give(w, n)],
                    step => vec![step],
                })
                .collect();
        }
        let other = if !matches!(words, Words::Wrapping(_)) && rng.chance(30) { vec![step(rng)] } else { Vec::new() };
        let mut claims = Vec::new();
        for _ in 0..1 + rng.below(2) {
            claims.push(match rng.below(if long { 11 } else { 13 }) {
                0 | 1 => Claim::Few(Some(0)),
                2 => Claim::Few(Some(1)),
                3 => Claim::Few(None),
                n @ 4..=7 => {
                    let test = rng.pick(&[Test::None, Test::None, Test::Below, Test::Since, Test::Not(0), Test::Not(1), Test::Other(1)]);
                    Claim::Held(n as u64 & 1, rng.pick(&[0, 0, 0, 1]), test)
                }
                8..=10 => {
                    let side = rng.pick(&[Side::Word(0), Side::Word(0), Side::Word(1), Side::Number(0), Side::Number(1), Side::Number(2), Side::All]);
                    Claim::Many(Pass::random(rng), rng.pick(&["<=", "<=", "==", "<", ">="]), side)
                }
                n => Claim::Apart(n as u64 - 11),
            });
        }
        let claims = claims.into_iter().map(|c| (Self::text(words, c), Shown(c))).collect();
        let first = words.plus(start, rng.pick(&[0, 0, 0, 1])).unwrap_or(start);
        Protocol { words, start, first, steps, other, claims }
    }

    fn text(words: Words, claim: Claim) -> String {
        let end = |a: u64| match words {
            Words::Long(64) => format!("y + N as u64 + {a}"),
            Words::Wrapping(64) => format!("y.wrapping_add(N as u64).wrapping_add({a})"),
            _ => format!("y as u64 + N as u64 + {a}"),
        };
        let x = if words.bits() == 64 { "x" } else { "x as u64" };
        match claim {
            Claim::Few(Some(a)) => format!("{x} <= {}", end(a)),
            Claim::Few(None) => format!("({x}) < {}", end(0)),
            Claim::Held(a, more, test) => {
                let from = if a == 0 { "y".to_owned() } else { words.sum("y", a) };
                let held = if more == 0 { "p[w].t".to_owned() } else { format!("p[w].t.wrapping_add({more})") };
                format!("forall j in {from}..x {{ exists w in 0..N {{ {}{held} == j }} }}", test.text())
            }
            Claim::Many(pass, op, side) => {
                let side = match side {
                    Side::Number(n) => n.to_string(),
                    Side::Word(w) => format!("{} as u64", WORDS[w]),
                    Side::All => "N as u64".into(),
                };
                format!("((0..N).filter(|i| {}).count() as u64) {op} ({side})", pass.text())
            }
            Claim::Apart(a) => format!("x.wrapping_sub(y) as u64 <= N as u64 + {a}"),
        }
    }

    /// Whether its words start where a few steps reach their end.
    pub fn near_the_end(&self) -> bool {
        !matches!(self.words, Words::Long(_))
    }

    pub fn source(&self) -> String {
        let ty = format!("u{}", self.words.bits());
        let mut out = format!("param N: usize = 2;\nshared x: {ty} = {};\nshared y: {ty} = {};\n", self.start, self.first);
        for (head, steps) in [("p[w in 0..N]", &self.steps), ("q", &self.other)] {
            if steps.is_empty() {
                continue;
            }
            writeln!(out, "proc {head} {{\n    let mut t: {ty} = 0;\n    loop {{").unwrap();
            for step in steps {
                let line = match *step {
                    Step::Take(w, n) => format!("t = fetch {} += {n};", WORDS[w]),
                    Step::Read(w) => format!("t = load {};", WORDS[w]),
                    Step::Wait(w, op, n) => format!("loop {{ let d = load {}; if d {op} {} {{ break; }} }}", WORDS[w], self.words.sum("t", n)),
                    Step::Give(w, n) => format!("store {} = {};", WORDS[w], self.words.sum("t", n)),
                    Step::Add(w, n) => format!("fetch {} += {n};", WORDS[w]),
                    Step::Stop(n) => format!("if t >= {n} {{ break; }}"),
                    Step::Swap(w, n) => format!("loop {{ if (cas {}: t => {}).is_ok() {{ break; }} t = load {}; }}", WORDS[w], self.words.sum("t", n), WORDS[w]),
                };
                writeln!(out, "        {line}").unwrap();
            }
            out.push_str("    }\n}\n");
        }
        for (k, (text, _)) in self.claims.iter().enumerate() {
            writeln!(out, "invariant c{k}: {text};").unwrap();
        }
        out
    }

    /// Whether `claim` holds in every state that `members` processes reach, among the first `limit`.
    pub fn holds(&self, claim: Shown, members: usize, limit: usize) -> bool {
        type State = ([u64; 2], Vec<(usize, u64)>);
        let start: State = ([self.start, self.first], vec![(0, 0); members + usize::from(!self.other.is_empty())]);
        let mut seen: HashSet<State> = HashSet::from([start.clone()]);
        let mut left = std::collections::VecDeque::from([start]);
        while let Some((words, procs)) = left.pop_front() {
            let [x, y] = words;
            let fine = match claim.0 {
                Claim::Few(Some(a)) => x <= y.wrapping_add(members as u64 + a),
                Claim::Few(None) => x < y.wrapping_add(members as u64),
                Claim::Held(a, more, test) => {
                    let top = u64::MAX >> (64 - self.words.bits());
                    let held = |j: u64| procs[..members].iter().any(|p| p.1.wrapping_add(more) & top == j && test.passes(words, p.1, j));
                    self.words.plus(y, a).is_none_or(|from| (from..x).all(held))
                }
                Claim::Many(pass, op, side) => {
                    let many = procs[..members].iter().filter(|p| pass.passes(**p)).count() as u64;
                    let side = match side {
                        Side::Number(n) => n,
                        Side::Word(w) => words[w],
                        Side::All => members as u64,
                    };
                    match op {
                        "<=" => many <= side,
                        "<" => many < side,
                        ">=" => many >= side,
                        _ => many == side,
                    }
                }
                Claim::Apart(a) => x.wrapping_sub(y) & (u64::MAX >> (64 - self.words.bits())) <= members as u64 + a,
            };
            if !fine {
                return false;
            }
            for (k, (at, t)) in procs.iter().copied().enumerate() {
                let steps = if k < members { &self.steps } else { &self.other };
                let Some(step) = steps.get(at) else { continue };
                let (mut words, mut t, mut to) = (words, t, (at + 1) % steps.len());
                let sum = |a, b| self.words.plus(a, b);
                match *step {
                    Step::Take(w, n) => {
                        let Some(next) = sum(words[w], n) else { continue };
                        t = words[w];
                        words[w] = next;
                    }
                    Step::Read(w) => t = words[w],
                    Step::Wait(w, op, n) => {
                        let met = sum(t, n).is_some_and(|end| match op {
                            "==" => words[w] == end,
                            ">=" => words[w] >= end,
                            _ => words[w] > end,
                        });
                        if !met {
                            continue;
                        }
                    }
                    Step::Give(w, n) => {
                        let Some(next) = sum(t, n) else { continue };
                        words[w] = next;
                    }
                    Step::Add(w, n) => {
                        let Some(next) = sum(words[w], n) else { continue };
                        words[w] = next;
                    }
                    Step::Swap(w, n) if words[w] == t => words[w] = sum(t, n).unwrap_or(t),
                    Step::Swap(w, _) => {
                        to = at;
                        t = words[w];
                    }
                    Step::Stop(n) if t >= n => to = usize::MAX,
                    Step::Stop(_) => {}
                }
                let mut procs = procs.clone();
                procs[k] = (to, t);
                let next = (words, procs);
                if seen.len() < limit && seen.insert(next.clone()) {
                    left.push_back(next);
                }
            }
        }
        true
    }
}
