//! Shared words and locks that no two processes use at once, so the release build needs no atomic
//! read-modify-write, no ordering and no mutex for them.
//!
//! Two accesses conflict when they are to the same word and one of them writes. If no run of a
//! sequentially consistent program comes to a state where two processes both have conflicting
//! accesses next, then the program orders every such pair by its other operations, and the accesses
//! may be plain: the program still has only its sequentially consistent runs. For a lock the whole
//! region counts as one access, and the lock is then never waited for.
//!
//! Some pairs are excluded by the text: one process makes both, each process has an element of its
//! own, or both hold one lock. For the rest, [`find`] states the claim and asks the prover.
use crate::ast::*;
use crate::formal::Certificate;
use crate::{flow, sugar};
use std::collections::BTreeSet;
use std::path::Path;

#[derive(Clone, Default, Debug)]
pub struct Alone {
    pub words: BTreeSet<String>,
    pub locks: BTreeSet<String>,
}

/// A point where a process is about to use a shared item, or stands in a lock's region.
struct Site {
    proc: usize,
    writes: bool,
    /// The element is the one with the process's own index.
    own: bool,
    held: Vec<String>,
    /// The access itself, or the entry of the lock. The other points are inside its region.
    enters: bool,
}

struct Item {
    name: String,
    lock: bool,
    sites: Vec<(usize, Site)>,
    refused: bool,
}

/// An item that is alone if the claims with these names hold.
struct Open {
    item: String,
    lock: bool,
    names: Vec<String>,
}

struct Walk<'a> {
    items: &'a mut Vec<Item>,
    proc: usize,
    index: Option<&'a str>,
    held: Vec<String>,
    next: &'a mut usize,
}

fn point(k: usize) -> String {
    format!("__dg_point_{k}")
}

impl Walk<'_> {
    fn item(&mut self, name: &str) -> Option<&mut Item> {
        self.items.iter_mut().find(|i| i.name == name)
    }

    /// Names each point after its number, so that a claim can mean that one alone.
    fn body(&mut self, stmts: &mut [Stmt]) {
        for s in stmts {
            let op = s.op().filter(|op| op.is_interleaving_point()).cloned();
            let locks = matches!(s.kind, StmtKind::Lock { .. });
            if op.is_some() || locks {
                let k = *self.next;
                *self.next += 1;
                s.source = point(k);
                for lock in self.held.clone() {
                    let site = Site { proc: self.proc, writes: true, own: false, held: self.held.clone(), enters: false };
                    if let Some(item) = self.item(&lock) {
                        item.sites.push((k, site));
                    }
                }
                if let Some((op, place)) = op.as_ref().and_then(|op| Some((op, op.place()?))) {
                    let own = matches!(place.index.as_deref(), Some([i]) if self.index.is_some_and(|var| i.is(var)));
                    let writes = !matches!(op, Op::Load { .. });
                    let waits = matches!(op, Op::Load { until: Some(_), .. });
                    let site = Site { proc: self.proc, writes, own, held: self.held.clone(), enters: true };
                    if let Some(item) = self.item(&place.name) {
                        // It waits for another process to write.
                        item.refused |= waits;
                        item.sites.push((k, site));
                    }
                }
            } else if matches!(s.kind, StmtKind::Send { .. } | StmtKind::Receive { .. } | StmtKind::Label(_) | StmtKind::Pause | StmtKind::Start { .. }) {
                for lock in self.held.clone() {
                    self.item(&lock).into_iter().for_each(|i| i.refused = true);
                }
            }
            if let StmtKind::Lock { lock, index, until, body, .. } = &mut s.kind {
                let again = self.held.contains(lock);
                let site = Site { proc: self.proc, writes: true, own: false, held: self.held.clone(), enters: true };
                let k = *self.next - 1;
                if let Some(item) = self.item(lock) {
                    item.refused |= again || index.is_some() || until.is_some();
                    item.sites.push((k, site));
                }
                // Processes that hold two elements of an array of locks run at once.
                let one = index.is_none();
                if one {
                    self.held.push(lock.clone());
                }
                self.body(body);
                if one {
                    self.held.pop();
                }
                continue;
            }
            for child in s.children_mut() {
                self.body(child);
            }
        }
    }
}

/// `next` numbers the points of the whole program, whose statements are renamed after them.
fn items(program: &mut Program) -> Vec<Item> {
    let mut items: Vec<Item> = program
        .shared
        .iter()
        .filter(|s| !s.durable && !s.havoc)
        .filter_map(|s| {
            let lock = match &s.kind {
                SharedKind::Atomic { .. } | SharedKind::AtomicArray { .. } => false,
                SharedKind::Mutex { len: None, .. } => true,
                SharedKind::Mutex { .. } => return None,
            };
            Some(Item { name: s.name.clone(), lock, sites: Vec::new(), refused: false })
        })
        .collect();
    let mut next = 0;
    for k in 0..program.procs.len() {
        let index = program.procs[k].index.as_ref().map(|(var, _, _)| var.clone());
        let index = index.filter(|var| flow::declared(&program.procs[k], var).is_some());
        let mut walk = Walk { items: &mut items, proc: k, index: index.as_deref(), held: Vec::new(), next: &mut next };
        walk.body(&mut program.procs[k].body);
    }
    items.retain(|i| !i.refused && i.sites.iter().any(|(_, s)| s.writes));
    items
}

fn member(proc: &Proc, var: &'static str) -> &'static str {
    if proc.index.is_some() { var } else { "0" }
}

/// The claims that together say that no two processes come to conflicting points of `item`: `None`
/// where they cannot be said, and none where the text already shows it.
fn claim(program: &Program, item: &Item) -> Option<Vec<String>> {
    let mut terms = Vec::new();
    for (k, a) in item.sites.iter().filter(|(_, a)| a.writes && a.enters) {
        for (q, proc) in program.procs.iter().enumerate() {
            if q == a.proc && proc.index.is_none() {
                continue;
            }
            let apart = |b: &Site| {
                (q == a.proc && a.own && b.own) || a.held.iter().any(|lock| *lock != item.name && b.held.contains(lock))
            };
            let others: Vec<String> = item
                .sites
                .iter()
                .filter(|(_, b)| b.proc == q && !apart(b))
                .map(|(j, _)| format!("{}[{}].at(\"{}\")", proc.name, member(proc, "__dg_b"), point(*j)))
                .collect();
            if others.is_empty() {
                continue;
            }
            let one = &program.procs[a.proc];
            let same = if q == a.proc { "__dg_a == __dg_b || " } else { "" };
            let mut term = format!("{same}!({}[{}].at(\"{}\") && ({}))", one.name, member(one, "__dg_a"), point(*k), others.join(" || "));
            for (p, var) in [(proc, "__dg_b"), (one, "__dg_a")] {
                if let Some((_, from, to)) = &p.index {
                    if crate::lexer::render(from) != "0" {
                        return None;
                    }
                    term = format!("forall {var} in 0..{} {{ {term} }}", crate::lexer::render(to));
                }
            }
            terms.push(term);
        }
    }
    Some(terms)
}

/// What the text shows of `program` without a proof, and the claims about the rest, with each point of
/// the program named as they name it.
fn claims(program: &Program) -> (Alone, Program, Vec<Open>) {
    let mut asked = program.clone();
    let mut alone = Alone::default();
    let mut open = Vec::new();
    let found = items(&mut asked);
    let mut invariants = Vec::new();
    for item in found {
        match claim(program, &item) {
            Some(terms) if terms.is_empty() => {
                if item.lock { alone.locks.insert(item.name) } else { alone.words.insert(item.name) };
            }
            Some(terms) => {
                let expr = |text: &str| sugar::quantify(&sugar::toks(text, 1)).expect("a claim is well formed");
                let all = terms.iter().enumerate().map(|(k, text)| Invariant { name: format!("__dg_alone_{}_{k}", item.name), expr: expr(text), when: Vec::new(), by: None, pre: crate::ast::PreScope::Declared });
                let first = invariants.len();
                invariants.extend(all);
                let names = invariants[first..].iter().map(|i| i.name.clone()).collect();
                open.push(Open { item: item.name, lock: item.lock, names });
            }
            None => {}
        }
    }
    let stated = std::mem::replace(&mut asked.invariants, invariants);
    asked.lemmas.extend(stated);
    asked.transitions.clear();
    asked.properties.clear();
    asked.expectations.clear();
    asked.acceptances.clear();
    (alone, asked, open)
}

/// `program` is the model of the whole native program, sequentially consistent and with no unwinding.
pub(crate) fn find(program: &Program, path: &Path, variants: &[String], covers: impl Fn(&Certificate) -> bool) -> Alone {
    if program.unwinds || program.procs.iter().any(|p| p.may_panic) {
        return Alone::default();
    }
    let (mut alone, asked, open) = claims(program);
    // The checker refuses a claim about a point that it does not have, which would say nothing.
    if open.is_empty() || !stated(&asked) {
        return alone;
    }
    let (findings, _) = crate::formal::prove_claims("alone", path, &asked, variants);
    let certificates = findings.iter().filter(|f| f.severity == crate::formal::Severity::Pass).filter_map(|f| f.certificate.as_ref());
    let proved: BTreeSet<&str> = certificates
        .filter(|c| c.kind == danger_rt::claims::Kind::Invariant && covers(c))
        .map(|c| c.invariant.as_str())
        .collect();
    for Open { item, lock, names } in open {
        if names.iter().all(|name| proved.contains(name.as_str())) {
            if lock { alone.locks.insert(item) } else { alone.words.insert(item) };
        }
    }
    alone
}

fn stated(program: &Program) -> bool {
    crate::sema::analyze(program).is_ok_and(|(symbols, infos)| crate::model::generate(program, &symbols, &infos, &[], "alone").is_ok())
}

/// What a proof of every claim would add, for a test of the code it licenses.
#[cfg(test)]
pub(crate) fn assumed(program: &Program) -> Alone {
    let (mut alone, _, open) = claims(program);
    for Open { item, lock, .. } in open {
        if lock { alone.locks.insert(item) } else { alone.words.insert(item) };
    }
    alone
}

#[cfg(test)]
#[path = "../tests/support/programs.rs"]
#[allow(dead_code, clippy::duplicate_mod)]
mod programs;

#[cfg(test)]
mod tests {
    use super::*;
    use super::programs::Rng;
    use std::collections::HashSet;

    fn model(source: &str) -> Program {
        crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{source}")).for_build(Only::Model)
    }

    fn shown(source: &str) -> String {
        let alone = claims(&model(source)).0;
        alone.words.into_iter().chain(alone.locks).collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn the_text_shows_which_items_need_no_proof() {
        let head = "shared x: u64 = 0; shared m: Mutex<u64> = 0; shared n: Mutex<u64> = 0; shared c: [u64; 4] = [0; 4]; shared ms: [Mutex<u64>; 2] = [0; 2];";
        for (body, alone) in [
            ("proc p { fetch x += 1; lock g = m { *g += 1; } }", "x m"),
            ("proc p[i in 0..2] { fetch x += 1; }", ""),
            ("proc p[i in 0..2] { lock g = m { fetch x += 1; } }", "x"),
            ("proc p[i in 0..2] { lock g = m { fetch x += 1; } let v = load x; }", ""),
            ("proc p[i in 0..2] { lock g = m { fetch x += 1; } } proc q { lock g = n { let v = load x; } }", "n"),
            ("proc p[i in 0..2] { lock g = m { lock h = n { *h += 1; } } }", "n"),
            ("proc p { lock g = m { lock h = m { *h += 1; } } }", ""),
            ("proc p { lock g = m until *g == 1 { *g = 2; } }", ""),
            ("proc p { lock g = m { label here; *g = 2; } }", ""),
            ("proc p { lock g = ms[0] { fetch x += 1; } } proc q { lock g = ms[1] { fetch x += 1; } }", ""),
            ("proc p[i in 0..4] { fetch c[i] += 1; let v = load c[i]; }", "c"),
            ("proc p[i in 0..4] { fetch c[i] += 1; let v = load c[0]; }", ""),
            ("proc p[i in 0..4] { let i: usize = 1; fetch c[i] += 1; }", ""),
            ("proc p { let v = load x; } proc q { let v = load x; }", ""),
            ("proc p { store x = 1; } proc q { load x until |v| v == 1; }", ""),
        ] {
            let found = shown(&format!("{head}\n{body}"));
            assert_eq!(found, alone, "{body}");
        }
    }

    #[derive(Clone, Copy, PartialEq)]
    enum Step {
        Use { word: usize, writes: bool, own: bool },
        Tell(usize, u8),
        Await(usize, u8),
        Lock(usize),
        Unlock(usize),
    }

    const WORDS: [&str; 3] = ["x", "y", "c"];
    const CELLS: usize = 2;
    const LOCKS: [&str; 2] = ["m", "n"];
    const FLAGS: [&str; 2] = ["f", "g"];

    /// Processes that run straight through, each with the number of its members.
    struct Straight(Vec<(Vec<Step>, usize)>);

    impl Straight {
        fn random(rng: &mut Rng) -> Self {
            let mut procs = Vec::new();
            for _ in 0..2 {
                let mut steps = Vec::new();
                let mut held: Vec<usize> = Vec::new();
                for _ in 0..3 + rng.below(4) {
                    match rng.below(10) {
                        0..=3 => {
                            let word = rng.below(WORDS.len());
                            steps.push(Step::Use { word, writes: rng.chance(60), own: word == CELLS && rng.chance(70) });
                        }
                        4 => steps.push(Step::Tell(rng.below(2), 1 + rng.below(2) as u8)),
                        5 | 6 if held.is_empty() => steps.push(Step::Await(rng.below(2), 1 + rng.below(2) as u8)),
                        _ => match (0..LOCKS.len()).find(|l| held.iter().all(|h| h < l)) {
                            Some(lock) if rng.chance(60) => {
                                held.push(lock);
                                steps.push(Step::Lock(lock));
                            }
                            _ => steps.extend(held.pop().map(Step::Unlock)),
                        },
                    }
                }
                steps.extend(held.iter().rev().map(|l| Step::Unlock(*l)));
                procs.push((steps, 1 + rng.below(2)));
            }
            Straight(procs)
        }

        fn source(&self) -> String {
            let mut text = "shared x: u8 = 0; shared y: u8 = 0; shared c: [u8; 2] = [0; 2]; shared m: Mutex<u8> = 0; shared n: Mutex<u8> = 0; shared f: u8 = 0; shared g: u8 = 0;\n".to_owned();
            for (p, (steps, members)) in self.0.iter().enumerate() {
                text += &format!("proc p{p}[i in 0..{members}] {{\n");
                for (k, step) in steps.iter().enumerate() {
                    text += &match step {
                        Step::Use { word, writes, own } => {
                            let index = if *word != CELLS { "" } else if *own { "[i]" } else { "[1]" };
                            if *writes { format!("fetch {}{index} |= 1;\n", WORDS[*word]) } else { format!("let v{k} = load {}{index};\n", WORDS[*word]) }
                        }
                        Step::Tell(flag, value) => format!("store {} = {value};\n", FLAGS[*flag]),
                        Step::Await(flag, value) => format!("load {} until |v| v == {value};\n", FLAGS[*flag]),
                        Step::Lock(lock) => format!("lock d{lock} = {} {{ *d{lock} |= 1;\n", LOCKS[*lock]),
                        Step::Unlock(_) => "}\n".to_owned(),
                    };
                }
                text += "}\n";
            }
            text
        }

        /// The words and locks that some run has two processes at.
        fn shared(&self) -> BTreeSet<&'static str> {
            let members: Vec<(usize, &[Step])> = self.0.iter().flat_map(|(steps, n)| (0..*n).map(move |i| (i, steps.as_slice()))).collect();
            let mut found = BTreeSet::new();
            let start = (vec![0usize; members.len()], [0u8; 2]);
            let mut seen = HashSet::from([start.clone()]);
            let mut open = vec![start];
            while let Some((at, flags)) = open.pop() {
                let held = |p: usize| {
                    let mut held = Vec::new();
                    for step in &members[p].1[..at[p]] {
                        match step {
                            Step::Lock(l) => held.push(*l),
                            Step::Unlock(_) => drop(held.pop()),
                            _ => {}
                        }
                    }
                    held
                };
                let next = |p: usize| members[p].1.get(at[p]).copied();
                for p in 0..members.len() {
                    for q in (0..members.len()).filter(|q| *q != p) {
                        match (next(p), next(q)) {
                            (Some(Step::Use { word, writes: true, own }), Some(Step::Use { word: other, own: theirs, .. })) if word == other => {
                                let cell = |own: bool, i: usize| if own { i } else { 1 };
                                if word != CELLS || cell(own, members[p].0) == cell(theirs, members[q].0) {
                                    found.insert(WORDS[word]);
                                }
                            }
                            (Some(Step::Lock(l)), theirs) if theirs == Some(Step::Lock(l)) || held(q).contains(&l) => {
                                found.insert(LOCKS[l]);
                            }
                            _ => {}
                        }
                    }
                    let mut flags = flags;
                    match next(p) {
                        None => continue,
                        Some(Step::Await(flag, value)) if flags[flag] != value => continue,
                        Some(Step::Lock(l)) if (0..members.len()).any(|q| held(q).contains(&l)) => continue,
                        Some(Step::Tell(flag, value)) => flags[flag] = value,
                        _ => {}
                    }
                    let mut at = at.clone();
                    at[p] += 1;
                    if seen.insert((at.clone(), flags)) {
                        open.push((at, flags));
                    }
                }
            }
            found
        }
    }

    #[test]
    fn what_is_alone_is_used_by_one_process_at_a_time_in_every_run() {
        if !crate::formal::live_z3() {
            return;
        }
        let setting = |name: &str, otherwise: u64| std::env::var(name).ok().map_or(otherwise, |v| v.parse().unwrap());
        let first = setting("DANGER_SOUNDNESS_SEED", 4000);
        let count = setting("DANGER_SOUNDNESS_ALONE", 24);
        let (mut asked, mut proved, mut shared) = (0, 0, 0);
        for seed in first..first + count {
            let program = Straight::random(&mut Rng::new(seed));
            let source = program.source();
            let model = model(&source);
            let by_text = claims(&model).0;
            let alone = find(&model, Path::new(""), &[], |c| c.given.is_empty() && c.assumptions.is_empty() && c.bounds.is_empty());
            let ours: BTreeSet<&str> = alone.words.iter().chain(&alone.locks).map(String::as_str).collect();
            let theirs = program.shared();
            let wrong: Vec<_> = ours.intersection(&theirs).collect();
            assert!(wrong.is_empty(), "seed {seed}: two processes are at {wrong:?}\n{source}");
            proved += ours.len() - by_text.words.len() - by_text.locks.len();
            asked += claims(&model).2.len();
            shared += theirs.len();
        }
        println!("alone: {count} programs, {proved} of {asked} proved, {shared} shared");
        assert!(proved as u64 * 4 > count && shared as u64 * 2 > count, "too few to mean anything: {proved} of {asked} proved, {shared} shared");
    }

    /// With each claim dropped, some program has two processes at an item that is called alone.
    #[test]
    fn the_random_programs_would_show_a_missing_claim() {
        let wrong = (4000..4100).filter(|seed| {
            let program = Straight::random(&mut Rng::new(*seed));
            let alone = assumed(&model(&program.source()));
            let theirs = program.shared();
            alone.words.iter().chain(&alone.locks).any(|item| theirs.contains(item.as_str()))
        });
        assert!(wrong.count() > 20);
    }
}
