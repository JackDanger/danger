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
}

#[derive(Clone, Copy, Debug)]
enum Claim {
    /// `x <= y + N + a`, or `x < y + N` for nothing.
    Few(Option<u64>),
    /// Every number from `y + a` to `x` is held.
    Held(u64),
}

#[derive(Clone, Debug)]
pub struct Protocol {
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
        let other = if rng.chance(30) { vec![step(rng)] } else { Vec::new() };
        let mut claims = Vec::new();
        for _ in 0..1 + rng.below(2) {
            claims.push(match rng.below(6) {
                0 | 1 => Claim::Few(Some(0)),
                2 => Claim::Few(Some(1)),
                3 => Claim::Few(None),
                4 => Claim::Held(0),
                _ => Claim::Held(1),
            });
        }
        let claims = claims.into_iter().map(|c| (Self::text(c), Shown(c))).collect();
        Protocol { first: rng.pick(&[0, 0, 0, 1]), steps, other, claims }
    }

    fn text(claim: Claim) -> String {
        match claim {
            Claim::Few(Some(a)) => format!("x <= y + N as u64 + {a}"),
            Claim::Few(None) => "x < y + N as u64".to_owned(),
            Claim::Held(a) => format!("forall j in y + {a}..x {{ exists w in 0..N {{ p[w].t == j }} }}"),
        }
    }

    pub fn source(&self) -> String {
        let mut out = format!("param N: usize = 2;\nshared x: u64 = 0;\nshared y: u64 = {};\n", self.first);
        for (head, steps) in [("p[w in 0..N]", &self.steps), ("q", &self.other)] {
            if steps.is_empty() {
                continue;
            }
            writeln!(out, "proc {head} {{\n    let mut t: u64 = 0;\n    loop {{").unwrap();
            for step in steps {
                let line = match *step {
                    Step::Take(w, n) => format!("t = fetch {} += {n};", WORDS[w]),
                    Step::Read(w) => format!("t = load {};", WORDS[w]),
                    Step::Wait(w, op, n) => format!("loop {{ let d = load {}; if d {op} t + {n} {{ break; }} }}", WORDS[w]),
                    Step::Give(w, n) => format!("store {} = t + {n};", WORDS[w]),
                    Step::Add(w, n) => format!("fetch {} += {n};", WORDS[w]),
                    Step::Stop(n) => format!("if t >= {n} {{ break; }}"),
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
        let start: State = ([0, self.first], vec![(0, 0); members + usize::from(!self.other.is_empty())]);
        let mut seen: HashSet<State> = HashSet::from([start.clone()]);
        let mut left = std::collections::VecDeque::from([start]);
        while let Some((words, procs)) = left.pop_front() {
            let [x, y] = words;
            let fine = match claim.0 {
                Claim::Few(Some(a)) => x <= y + members as u64 + a,
                Claim::Few(None) => x < y + members as u64,
                Claim::Held(a) => (y + a..x).all(|j| procs[..members].iter().any(|p| p.1 == j)),
            };
            if !fine {
                return false;
            }
            for (k, (at, t)) in procs.iter().copied().enumerate() {
                let steps = if k < members { &self.steps } else { &self.other };
                let Some(step) = steps.get(at) else { continue };
                let (mut words, mut t, mut to) = (words, t, (at + 1) % steps.len());
                match *step {
                    Step::Take(w, n) => {
                        t = words[w];
                        words[w] += n;
                    }
                    Step::Read(w) => t = words[w],
                    Step::Wait(w, op, n) => {
                        let met = match op {
                            "==" => words[w] == t + n,
                            ">=" => words[w] >= t + n,
                            _ => words[w] > t + n,
                        };
                        if !met {
                            continue;
                        }
                    }
                    Step::Give(w, n) => words[w] = t + n,
                    Step::Add(w, n) => words[w] += n,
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
