//! Random litmus tests, each with every outcome that the axioms of C++ without load buffering (RC11,
//! with C++20's release sequences) allow. Nothing here has states or views, so it can judge a machine
//! that does.

use std::collections::BTreeSet;
use std::fmt::Write;

use super::programs::Rng;

const WORDS: [&str; 2] = ["x", "y"];
/// Outcomes that one program states.
const OUTCOMES: usize = 48;

/// One operation. A swap both reads and writes. The writes at the start belong to no process.
#[derive(Clone, Copy, Debug)]
struct Event {
    proc: Option<usize>,
    word: usize,
    reads: bool,
    writes: Option<u8>,
    acquires: bool,
    releases: bool,
    total: bool,
}

/// Pairs of events, as a set of successors for each.
#[derive(Clone, Debug, PartialEq)]
struct Relation(Vec<u32>);

impl Relation {
    fn of(count: usize, has: impl Fn(usize, usize) -> bool) -> Self {
        Relation((0..count).map(|a| (0..count).filter(|b| has(a, *b)).fold(0, |set, b| set | 1 << b)).collect())
    }

    fn has(&self, a: usize, b: usize) -> bool {
        self.0[a] >> b & 1 == 1
    }

    fn or(&self, other: &Relation) -> Relation {
        Relation(self.0.iter().zip(&other.0).map(|(a, b)| a | b).collect())
    }

    fn then(&self, other: &Relation) -> Relation {
        let after = |set: &u32| (0..other.0.len()).filter(|b| set >> b & 1 == 1).fold(0, |all, b| all | other.0[b]);
        Relation(self.0.iter().map(after).collect())
    }

    fn closed(&self) -> Relation {
        let more = self.or(&self.then(self));
        if more == *self { more } else { more.closed() }
    }

    fn has_cycle(&self) -> bool {
        let closed = self.closed();
        (0..self.0.len()).any(|a| closed.has(a, a))
    }
}

/// What a kind of program may hold.
#[derive(Clone, Copy, Debug)]
pub enum Mix {
    /// Any orderings but `seqcst`.
    Weak,
    /// Each word has `seqcst` operations alone, or ones that acquire where they read and release where
    /// they write.
    Apart,
}

#[derive(Debug)]
pub struct Litmus {
    /// The writes at the start come first, one for each word.
    events: Vec<Event>,
}

/// What each read found, and what each word holds in the end.
type Outcome = Vec<u8>;

impl Litmus {
    /// A test with an outcome that sequentially consistent words would not have, or one that some
    /// weaker ordering would.
    pub fn random(rng: &mut Rng, mix: Mix) -> Self {
        loop {
            let test = Self::any(rng, mix);
            let reads = test.events.iter().filter(|e| e.reads).count();
            if reads >= 2 && (2..=OUTCOMES).contains(&test.outcomes().len()) {
                return test;
            }
        }
    }

    fn any(rng: &mut Rng, mix: Mix) -> Self {
        let start = |word| Event { proc: None, word, reads: false, writes: Some(0), acquires: false, releases: false, total: false };
        let mut events: Vec<Event> = (0..WORDS.len()).map(start).collect();
        let total = match mix {
            Mix::Weak => [false; 2],
            Mix::Apart => rng.pick(&[[true, false], [false, true], [true, true]]),
        };
        let mut value = 0;
        for proc in 0..2 + rng.below(3) {
            for _ in 0..1 + rng.below(3) {
                let word = rng.below(2);
                let (reads, writes) = rng.pick(&[(true, false), (true, false), (false, true), (false, true), (true, true)]);
                let strong = matches!(mix, Mix::Apart);
                value += u8::from(writes);
                let (acquires, releases) = (reads && (strong || rng.chance(50)), writes && (strong || rng.chance(50)));
                events.push(Event { proc: Some(proc), word, reads, writes: writes.then_some(value), acquires, releases, total: total[word] });
            }
        }
        events.truncate(WORDS.len() + 7);
        Litmus { events }
    }

    /// Everything that the reads and the last writes could give if nothing were ordered.
    fn outcomes(&self) -> Vec<Outcome> {
        let written = |word: usize| self.events.iter().filter(move |e| e.word == word).filter_map(|e| e.writes);
        let mut all: Vec<Outcome> = vec![Vec::new()];
        for (word, own) in self.events.iter().filter(|e| e.reads).map(|e| (e.word, e.writes)).chain((0..WORDS.len()).map(|w| (w, None))) {
            all = all.iter().flat_map(|before| written(word).filter(|v| Some(*v) != own).map(move |v| [&before[..], &[v]].concat())).collect();
            if all.len() > OUTCOMES {
                return all;
            }
        }
        all
    }

    /// The outcomes that the axioms allow.
    pub fn allowed(&self) -> BTreeSet<Outcome> {
        let writes = |word: usize| (0..self.events.len()).filter(|&e| self.events[e].word == word && self.events[e].writes.is_some()).collect::<Vec<_>>();
        let reads: Vec<usize> = (0..self.events.len()).filter(|&e| self.events[e].reads).collect();
        let orders: Vec<Vec<Vec<usize>>> = (0..WORDS.len()).map(|w| ordered(&writes(w))).collect();
        let mut found = BTreeSet::new();
        let mut from = vec![usize::MAX; self.events.len()];
        self.reading(&reads, &mut from, &mut |from| {
            for first in &orders[0] {
                for second in &orders[1] {
                    if self.allows(from, [first, second]) {
                        let value = |e: usize| self.events[e].writes.unwrap();
                        let ends = [first, second].map(|order| value(*order.last().unwrap()));
                        found.insert(reads.iter().map(|r| value(from[*r])).chain(ends).collect());
                    }
                }
            }
        });
        found
    }

    fn reading(&self, reads: &[usize], from: &mut Vec<usize>, each: &mut dyn FnMut(&[usize])) {
        let Some((&read, rest)) = reads.split_first() else { return each(from) };
        for write in (0..self.events.len()).filter(|&w| w != read && self.events[w].word == self.events[read].word && self.events[w].writes.is_some()) {
            from[read] = write;
            self.reading(rest, from, each);
        }
    }

    fn allows(&self, from: &[usize], order: [&Vec<usize>; 2]) -> bool {
        let (events, count) = (&self.events, self.events.len());
        let rel = |has: &dyn Fn(usize, usize) -> bool| Relation::of(count, has);
        let place = |e: usize| order[events[e].word].iter().position(|w| *w == e);
        let program = rel(&|a, b| a < b && events[b].proc.is_some() && (events[a].proc.is_none() || events[a].proc == events[b].proc));
        let reads_from = rel(&|a, b| events[b].reads && from[b] == a);
        let written = rel(&|a, b| events[a].word == events[b].word && place(a).zip(place(b)).is_some_and(|(a, b)| a < b));
        let read_before = rel(&|a, b| a != b && events[a].reads && written.has(from[a], b));
        // An update takes the write right before its own.
        if (0..count).any(|e| events[e].reads && place(e).is_some_and(|at| at == 0 || order[events[e].word][at - 1] != from[e])) {
            return false;
        }
        let updated = rel(&|a, b| reads_from.has(a, b) && events[b].writes.is_some()).closed();
        let passed_on = reads_from.or(&updated.then(&reads_from));
        let synchronizes = rel(&|a, b| events[a].releases && events[b].acquires && passed_on.has(a, b));
        let before = program.or(&synchronizes).closed();
        let seen = reads_from.or(&written).or(&read_before).closed();
        if (0..count).any(|a| before.has(a, a) || before.then(&seen).has(a, a)) || program.or(&reads_from).has_cycle() {
            return false;
        }
        let elsewhere = rel(&|a, b| program.has(a, b) && events[a].word != events[b].word);
        let through = elsewhere.then(&before).then(&elsewhere);
        let here = rel(&|a, b| before.has(a, b) && events[a].word == events[b].word);
        let any = program.or(&through).or(&here).or(&written).or(&read_before);
        !rel(&|a, b| events[a].total && events[b].total && any.has(a, b)).has_cycle()
    }

    /// The program, with a claim `oK` that the K-th outcome never comes, and whether the axioms allow it.
    pub fn source(&self) -> (String, Vec<bool>) {
        let procs = self.events.iter().filter_map(|e| e.proc).max().unwrap() + 1;
        let mut out = String::from("shared x: u8 = 0;\nshared y: u8 = 0;\n");
        let mut names = Vec::new();
        for proc in 0..procs {
            let own: Vec<&Event> = self.events.iter().filter(|e| e.proc == Some(proc)).collect();
            let locals = own.iter().filter(|e| e.reads).count();
            writeln!(out, "proc p{proc} {{").unwrap();
            (0..locals).for_each(|k| writeln!(out, "    let mut r{k}: u8 = 0;").unwrap());
            let mut next = 0;
            for e in own {
                let word = WORDS[e.word];
                let order = match (e.total, e.acquires, e.releases) {
                    (true, ..) => "",
                    (_, true, true) => "@acqrel",
                    (_, true, false) => "@acquire",
                    (_, false, true) => "@release",
                    _ => "@relaxed",
                };
                let to = format!("r{next}");
                match e.writes {
                    Some(v) if e.reads => writeln!(out, "    {to} = swap{order} {word} = {v};"),
                    Some(v) => writeln!(out, "    store{order} {word} = {v};"),
                    None => writeln!(out, "    {to} = load{order} {word};"),
                }
                .unwrap();
                if e.reads {
                    names.push(format!("p{proc}[0].{to}"));
                    next += 1;
                }
            }
            out.push_str("}\n");
        }
        names.extend(WORDS.map(str::to_owned));
        let done: Vec<String> = (0..procs).map(|p| format!("p{p}[0].done()")).collect();
        let allowed = self.allowed();
        let outcomes = self.outcomes();
        for (k, outcome) in outcomes.iter().enumerate() {
            let has: Vec<String> = names.iter().zip(outcome).map(|(name, v)| format!("{name} == {v}")).collect();
            writeln!(out, "invariant o{k}: !({} && {});", done.join(" && "), has.join(" && ")).unwrap();
        }
        (out, outcomes.iter().map(|o| allowed.contains(o)).collect())
    }
}

/// Every order of the writes to a word. The one at the start stays first.
fn ordered(writes: &[usize]) -> Vec<Vec<usize>> {
    let Some((first, rest)) = writes.split_first() else { return Vec::new() };
    let mut all = vec![vec![*first]];
    for write in rest {
        all = all.iter().flat_map(|order| (1..=order.len()).map(move |at| [&order[..at], &[*write], &order[at..]].concat())).collect();
    }
    all
}
