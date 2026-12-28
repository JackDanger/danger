//! Random programs with accesses weaker than `seqcst`, and every interleaving of each.

use std::collections::BTreeSet;
use std::fmt::Write;

use super::programs::Rng;

/// The shared words: `x` and `y`, whose accesses are `seqcst`, `d` and `e`, and the elements of `a`.
const NAMES: [&str; 4] = ["x", "y", "d", "e"];
const LOCALS: usize = 2;

#[derive(Clone, Copy)]
enum Word {
    Named(usize),
    /// The element of `a` at the process index, at the one after it, or at 0.
    Own,
    Next,
    First,
}

#[derive(Clone, Copy)]
enum Value {
    Constant(u8),
    Local(usize),
    Flipped(usize),
}

#[derive(Clone, Copy)]
enum Does {
    Load(usize, Word),
    Store(Word, Value),
    /// Waits until the word is this.
    Until(Word, u8),
    /// Takes a token: the word goes from 0 to 1.
    Take(Word),
}

#[derive(Clone, Copy)]
struct Step {
    /// Taken only if the local has the value.
    when: Option<(usize, u8)>,
    does: Does,
    weak: bool,
}

struct Process {
    steps: Vec<Step>,
    again: bool,
}

pub struct Racing {
    /// The one that stands for each of `0..N`, and one beside them.
    set: Process,
    beside: Option<Process>,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    words: Vec<u8>,
    /// Where each process is and its locals. One past the last step is the end.
    at: Vec<(usize, [u8; LOCALS])>,
}

fn word(rng: &mut Rng, weak: bool) -> Word {
    if !weak {
        return Word::Named(rng.below(2));
    }
    [Word::Named(2), Word::Named(2), Word::Named(2), Word::Own, Word::Next, Word::First][rng.below(6)]
}

fn access(rng: &mut Rng) -> Step {
    let weak = rng.chance(75);
    let at = word(rng, weak);
    let does = match rng.below(3) {
        0 => Does::Load(rng.below(LOCALS), at),
        _ => Does::Store(at, [Value::Constant(rng.below(2) as u8), Value::Local(rng.below(LOCALS)), Value::Flipped(rng.below(LOCALS))][rng.below(3)]),
    };
    let when = rng.chance(20).then(|| (rng.below(LOCALS), rng.below(2) as u8));
    Step { when, does, weak: weak && !rng.chance(15) }
}

fn process(rng: &mut Rng, turn: u8) -> Process {
    let strong = |does| Step { when: None, does, weak: false };
    let mut steps: Vec<Step> = (0..=rng.below(3)).map(|_| access(rng)).collect();
    match rng.below(4) {
        // A token that one process at a time has.
        0 | 1 => {
            steps.insert(0, strong(Does::Take(Word::Named(0))));
            if !rng.chance(12) {
                steps.push(strong(Does::Store(Word::Named(0), Value::Constant(0))));
            }
        }
        // Turns.
        2 => {
            steps.insert(0, strong(Does::Until(Word::Named(1), turn)));
            steps.push(strong(Does::Store(Word::Named(1), Value::Constant(1 - turn))));
        }
        _ => {}
    }
    Process { steps, again: rng.chance(60) }
}

impl Racing {
    pub fn random(rng: &mut Rng) -> Racing {
        Racing { set: process(rng, 0), beside: rng.chance(60).then(|| process(rng, 1)) }
    }

    pub fn source(&self) -> String {
        let mut out = "param N: usize = 2;\nshared x: u8 = 0;\nshared y: u8 = 0;\nshared d: u8 = 0;\nshared e: u8 = 0;\nshared a: [u8; 4] = [0; 4];\n".to_owned();
        for (head, p) in [("p[i in 0..N]", Some(&self.set)), ("q", self.beside.as_ref())] {
            let Some(p) = p else { continue };
            write!(out, "proc {head} {{ let mut v0: u8 = 0; let mut v1: u8 = 0; {}", if p.again { "loop { label again; " } else { "" }).unwrap();
            for s in &p.steps {
                let order = if s.weak { "@relaxed" } else { "" };
                let name = |w: Word| match w {
                    Word::Named(k) => NAMES[k].to_owned(),
                    Word::Own if head == "q" => "a[1]".into(),
                    Word::Next if head == "q" => "a[2]".into(),
                    Word::Own => "a[i % 4]".into(),
                    Word::Next => "a[(i % 4 + 1) % 4]".into(),
                    Word::First => "a[0]".into(),
                };
                let text = match s.does {
                    Does::Load(k, w) => format!("v{k} = load{order} {};", name(w)),
                    Does::Store(w, Value::Constant(c)) => format!("store{order} {} = {c};", name(w)),
                    Does::Store(w, Value::Local(k)) => format!("store{order} {} = v{k};", name(w)),
                    Does::Store(w, Value::Flipped(k)) => format!("store{order} {} = v{k} ^ 1;", name(w)),
                    Does::Until(w, c) => format!("load {} until |w| w == {c};", name(w)),
                    Does::Take(w) => format!("loop {{ if (cas {}: 0 => 1).is_ok() {{ break; }} }}", name(w)),
                };
                match s.when {
                    Some((k, c)) => write!(out, "if v{k} == {c} {{ {text} }} ").unwrap(),
                    None => write!(out, "{text} ").unwrap(),
                }
            }
            out += if p.again { "} }\n" } else { "}\n" };
        }
        out + "invariant low: d <= 1;\n"
    }

    fn of(&self, members: usize, k: usize) -> &Process {
        if k < members { &self.set } else { self.beside.as_ref().expect("a process beside the set") }
    }

    /// Which word a process reaches: the elements of `a` come after the named ones.
    fn place(members: usize, k: usize, w: Word) -> usize {
        let index = if k < members { k % 4 } else { 1 };
        match w {
            Word::Named(n) => n,
            Word::Own => 4 + index,
            Word::Next => 4 + (index + 1) % 4,
            Word::First => 4,
        }
    }

    /// Goes past the steps whose condition fails, which only the process itself can change.
    fn settle(&self, members: usize, k: usize, (mut at, locals): (usize, [u8; LOCALS])) -> (usize, [u8; LOCALS]) {
        let p = self.of(members, k);
        for _ in 0..=p.steps.len() {
            if at == p.steps.len() && p.again {
                at = 0;
            }
            match p.steps.get(at).and_then(|s| s.when) {
                Some((v, c)) if locals[v] != c => at += 1,
                _ => break,
            }
        }
        (at, locals)
    }

    /// Whether some state of `members` processes has two about to reach one word, where one writes and
    /// one is weak. Nothing if there are more than `most` states.
    pub fn races(&self, members: usize, most: usize) -> Option<bool> {
        let count = members + usize::from(self.beside.is_some());
        let first = State { words: vec![0; 8], at: (0..count).map(|k| self.settle(members, k, (0, [0; LOCALS]))).collect() };
        let (mut seen, mut next) = (BTreeSet::from([first.clone()]), vec![first]);
        while let Some(s) = next.pop() {
            let step = |k: usize| self.of(members, k).steps.get(s.at[k].0);
            let reach = |k: usize| {
                step(k).map(|step| match step.does {
                    Does::Load(_, w) | Does::Until(w, _) => (Racing::place(members, k, w), false, step.weak),
                    Does::Store(w, _) | Does::Take(w) => (Racing::place(members, k, w), true, step.weak),
                })
            };
            for (j, k) in (0..count).flat_map(|k| (0..k).map(move |j| (j, k))) {
                if let (Some(a), Some(b)) = (reach(j), reach(k)) {
                    if a.0 == b.0 && (a.1 || b.1) && (a.2 || b.2) {
                        return Some(true);
                    }
                }
            }
            for k in 0..count {
                let Some(taken) = step(k) else { continue };
                let mut after = s.clone();
                let (at, locals) = &mut after.at[k];
                let value = |v: Value| match v {
                    Value::Constant(c) => c,
                    Value::Local(v) => s.at[k].1[v],
                    Value::Flipped(v) => s.at[k].1[v] ^ 1,
                };
                match taken.does {
                    Does::Load(v, w) => locals[v] = s.words[Racing::place(members, k, w)],
                    Does::Store(w, v) => after.words[Racing::place(members, k, w)] = value(v),
                    Does::Until(w, c) if s.words[Racing::place(members, k, w)] != c => continue,
                    Does::Take(w) if s.words[Racing::place(members, k, w)] != 0 => continue,
                    Does::Until(..) => {}
                    Does::Take(w) => after.words[Racing::place(members, k, w)] = 1,
                }
                *at += 1;
                let now = *at;
                let locals = *locals;
                after.at[k] = self.settle(members, k, (now, locals));
                if seen.len() > most {
                    return None;
                }
                if seen.insert(after.clone()) {
                    next.push(after);
                }
            }
        }
        Some(false)
    }
}
