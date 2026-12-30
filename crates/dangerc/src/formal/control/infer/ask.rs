//! How one claim is asked of the solver by itself: with few hypotheses first, then with all, and
//! last in parts and by cases.


use super::super::solver::{number, Ask, Halt, Solver, Verdict};
use super::super::saved::trail;
use super::super::term::{Env, Scalar, Set, Sort, Terms, Value, T};
use super::Search;

/// How many values a claim's arbitrary value may take for a hard question to be split by them, and
/// how many questions may come of that.
const FEW_VALUES: u64 = 8;
const MOST_CASES: u64 = 64;
/// How often a question may gain hypotheses, and how many it gains at a time.
const ROUNDS: usize = 60;
const STATED: usize = 4;
const GAINED: usize = 12;
const LARGE: usize = 4;
/// The most terms in a hypothesis that counts as small.
const SMALL: usize = 24;
/// Added to the way that settled a question by its cases.
const BY_CASES: u32 = 32;

/// What proved each claim at the steps before, which the question about the next step starts from.
///
/// Steps are asked about in waves, and those of a wave learn from the waves before it only. So each
/// question is the same one whether the steps are asked about in turn or many at a time.
#[derive(Clone, Default)]
pub(super) struct Lessons {
    /// The terms from here on may stand for something else in another search.
    shared: T,
    /// For each claim, what each of its steps so far rested on.
    each: Vec<Vec<Vec<T>>>,
}

/// How many steps of a claim come before each wave.
const WAVES: [usize; 3] = [0, 1, 4];

impl Lessons {
    pub fn over(terms: &Terms, claims: usize) -> Lessons {
        Lessons { shared: terms.len() as T, each: vec![Vec::new(); claims] }
    }

    /// The wave of the step of claim `g` that comes `more` steps after the ones learned from.
    pub fn wave(&self, g: usize, more: usize) -> usize {
        let place = self.each[g].len() + more;
        WAVES.iter().rposition(|start| *start <= place).unwrap_or_default()
    }

    pub fn learn(&mut self, g: usize, used: &[T]) {
        let shared = self.shared;
        self.each[g].push(used.iter().copied().filter(|t| *t < shared).collect());
    }

    fn of(&self, g: usize) -> Set {
        self.each.get(g).map(|all| all[..WAVES[self.wave(g, 0)]].iter().flatten().copied().collect()).unwrap_or_default()
    }
}

pub(super) const LAST_WAVE: usize = WAVES.len() - 1;

#[derive(Clone, Copy)]
pub(super) struct Question<'a> {
    pub known: &'a [T],
    pub others: &'a [T],
    /// Which of the hypotheses to try before others: what lemmas say after the step, and before it.
    pub stated: &'a [T],
    pub lemmas: &'a [T],
    pub claim: T,
    pub skolems: &'a [T],
}

impl Search<'_, '_> {
    /// Whether `claims` all follow from `hypotheses`, asked of a solver that keeps nothing else.
    /// `Unsat` says that they do.
    pub(super) fn follow(&self, z3: &mut Solver, hypotheses: &[T], claims: &[T], effort: Ask) -> Result<Verdict, Halt> {
        Ok(self.asked(z3, hypotheses, claims, effort, &mut 0)?.0)
    }

    /// Also returns the terms that the solver knows by name. `from` is what settled the last such question.
    fn asked(&self, z3: &mut Solver, hypotheses: &[T], claims: &[T], effort: Ask, from: &mut usize) -> Result<(Verdict, Set), Halt> {
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(z3, hypotheses, &mut declared)?;
        let mut text = String::new();
        for t in claims {
            self.terms.declare(*t, &mut declared, &mut text);
        }
        let broken: Vec<String> = claims.iter().map(|t| format!("(not {})", self.terms.text(*t))).collect();
        z3.send(&format!("{text}(assert (or false {}))\n", broken.join(" ")))?;
        Ok((z3.check_step(effort, from, self.meter)?, declared))
    }

    /// Whether the claim follows from what is `known` and from `others`. It starts from `known`
    /// alone and what proved claim `like` before, and takes from `others` what each counterexample contradicts.
    pub(super) fn judged(&mut self, z3: &mut Solver, question: &Question<'_>, like: Option<usize>) -> Result<(Verdict, Option<Vec<T>>), Halt> {
        let mut whole = true;
        let Question { known, others, stated, lemmas, claim, skolems } = *question;
        let mut used = parts(&self.terms, known);
        let mut left = parts(&self.terms, others);
        let own: Set = used.iter().copied().collect();
        let (all, work) = (left.clone(), z3.work);
        let name = known.iter().chain([&claim]).fold(trail::Name::of(all.len()), |name, t| name.and(&self.terms.text(*t)));
        let told = trail::ask(name);
        let mut hints = told.as_ref().map(|told| told.ways.clone()).unwrap_or_default().into_iter();
        // Only a question that was asked part by part has an entry.
        let apart = told.is_some();
        let mut ways = Vec::new();
        let told = told.map(|told| told.places.iter().filter_map(|k| all.get(*k as usize)).copied().collect());
        let lesson: Set = told.or_else(|| like.map(|g| self.lessons.of(g))).unwrap_or_default();
        used.extend(left.iter().filter(|t| lesson.contains(t) && !own.contains(t)));
        left.retain(|t| !own.contains(t) && !lesson.contains(t));
        let first = [parts(&self.terms, stated).into_iter().collect(), parts(&self.terms, lemmas).into_iter().collect()];
        let each = parts(&self.terms, &[claim]);
        if each.len() > 1 && !apart {
            match self.pursued(z3, &mut used, &mut left, &first, claim, None, &mut 0)? {
                Verdict::Unsat => return Ok((Verdict::Unsat, Some(used))),
                Verdict::Sat => return Ok((Verdict::Sat, None)),
                Verdict::Unknown => {}
            }
        }
        for part in each {
            let mut way = hints.next().unwrap_or_default();
            let verdict = self.pursued(z3, &mut used, &mut left, &first, part, Some(skolems), &mut way)?;
            ways.push(way);
            match verdict {
                Verdict::Unsat => continue,
                Verdict::Sat => return Ok((Verdict::Sat, None)),
                Verdict::Unknown => {}
            }
            if left.is_empty() {
                return Ok((Verdict::Unknown, None));
            }
            let all: Vec<T> = known.iter().chain(others).copied().collect();
            let verdict = self.follow(z3, &all, &[part], Ask::Full)?;
            if verdict != Verdict::Unsat {
                return Ok((verdict, None));
            }
            whole = false;
        }
        if whole {
            let needed: Set = used.iter().copied().collect();
            let places = (0..).zip(&all).filter(|(_, t)| needed.contains(*t)).map(|(k, _)| k).collect();
            self.meter.note((name, trail::Needed { places, ways }, z3.work - work));
        }
        Ok((Verdict::Unsat, whole.then_some(used)))
    }

    /// Whether `claim` follows from a few of `others`, and those that were tried. `Unknown` says that all
    /// have to be asked at once.
    pub(super) fn by_few(&mut self, z3: &mut Solver, others: &[T], claim: T) -> Result<(Verdict, Vec<T>), Halt> {
        let (mut used, mut left) = (Vec::new(), parts(&self.terms, others));
        for part in parts(&self.terms, &[claim]) {
            let verdict = self.pursued(z3, &mut used, &mut left, &Default::default(), part, Some(&[]), &mut 0)?;
            if verdict != Verdict::Unsat {
                return Ok((verdict, used));
            }
        }
        Ok((Verdict::Unsat, used))
    }

    /// Whether a few hypotheses prove `claim`. They stay in `used`, since they may serve again. A
    /// question that is hard as a whole is split into cases. `Sat` says that some state agrees with
    /// every hypothesis and not with the claim, and `Unknown` that all have to be asked at once. Without
    /// `skolems` it gives up as soon as a question is hard. `way` is what to try first, and becomes what
    /// settled the question.
    #[allow(clippy::too_many_arguments)]
    fn pursued(&mut self, z3: &mut Solver, used: &mut Vec<T>, left: &mut Vec<T>, first: &[Set; 2], claim: T, skolems: Option<&[T]>, way: &mut u32) -> Result<Verdict, Halt> {
        let mut cases = vec![Vec::new()];
        let told = std::mem::take(way);
        let mut whole = told & BY_CASES == 0 || skolems.is_none();
        if !whole {
            cases = self.split(z3, &[&used[..], left].concat(), skolems.unwrap_or_default())?;
        }
        let mut rounds = 0;
        let mut from = (told % BY_CASES).saturating_sub(1) as usize;
        let mut declared = Set::default();
        // What the solver has not heard yet of the question that it holds, if it holds one.
        let mut news: Option<usize> = None;
        while let Some(case) = cases.last() {
            let effort = if skolems.is_none() { Ask::Glance } else if whole { Ask::Short } else { Ask::Full };
            let verdict = match news.take() {
                Some(known) => {
                    self.assume(z3, &used[known..], &mut declared)?;
                    if skolems.is_none() { z3.check_step(effort, &mut 0, self.meter)? } else { z3.check_again(self.meter)? }
                }
                None => {
                    let verdict;
                    (verdict, declared) = self.asked(z3, &[used, &case[..]].concat(), &[claim], effort, &mut from)?;
                    verdict
                }
            };
            match verdict {
                Verdict::Unsat => {
                    *way = (*way).max(z3.way());
                    cases.pop();
                    continue;
                }
                Verdict::Unknown if whole && skolems.is_some() => {
                    cases = self.split(z3, &[&used[..], left].concat(), skolems.unwrap_or_default())?;
                    whole = false;
                    *way = 0;
                    continue;
                }
                Verdict::Unknown => return Ok(Verdict::Unknown),
                Verdict::Sat => {}
            }
            let (gained, mut env) = self.contradicted(z3, &declared, left, first)?;
            rounds += 1;
            if gained.is_empty() {
                let mut holds = |t: &T| self.terms.word(*t, &mut env, &mut Value::zero) != 0;
                let agrees = used.iter().chain(case).all(&mut holds) && !holds(&claim);
                return Ok(if agrees { Verdict::Sat } else { Verdict::Unknown });
            }
            if rounds > ROUNDS {
                return Ok(Verdict::Unknown);
            }
            left.retain(|t| !gained.contains(t));
            let from = used.len();
            used.extend(gained);
            used[from..].sort_unstable();
            news = Some(from);
        }
        *way += if whole { 0 } else { BY_CASES };
        Ok(Verdict::Unsat)
    }

    /// Some of `left` that are false in the solver's counterexample, and that state. What lemmas say after the step
    /// comes first, since a claim often follows from that alone, and then lemmas and small ones.
    fn contradicted(&self, z3: &mut Solver, declared: &Set, left: &[T], [stated, lemmas]: &[Set; 2]) -> Result<(Set, Env), Halt> {
        let leaves = self.terms.leaves(declared);
        let names: Vec<String> = leaves.iter().map(|t| self.terms.text(*t)).collect();
        let values = z3.values(&names)?;
        let known: Vec<(T, u64)> = leaves.into_iter().zip(&values).filter_map(|(t, v)| Some((t, number(v)?))).collect();
        let mut env = self.terms.environment(&known);
        let mut broken: Vec<(usize, T)> = Vec::new();
        for t in left {
            if self.terms.word(*t, &mut env, &mut Value::zero) == 0 {
                broken.push((self.terms.size(*t), *t));
            }
        }
        self.meter.charge(env.len() as u64)?;
        broken.sort_unstable();
        let after: Set = broken.iter().filter(|(_, t)| stated.contains(t)).take(STATED).map(|(_, t)| *t).collect();
        if !after.is_empty() {
            return Ok((after, env));
        }
        let before = broken.iter().filter(|(_, t)| lemmas.contains(t)).take(STATED);
        let small = broken.iter().filter(|(size, t)| *size <= SMALL && !lemmas.contains(t)).take(GAINED);
        let gained: Set = before.chain(small).map(|(_, t)| *t).collect();
        Ok((if gained.is_empty() { broken.iter().take(LARGE).map(|(_, t)| *t).collect() } else { gained }, env))
    }

    /// The cases of `skolems` that can take only a few values, such as the index of a process.
    fn split(&mut self, z3: &mut Solver, hypotheses: &[T], skolems: &[T]) -> Result<Vec<Vec<T>>, Halt> {
        let mut cases = vec![Vec::new()];
        let words: Vec<T> = skolems.iter().copied().filter(|s| self.terms.sort(*s) == Sort::Scalar(Scalar::Bv(64))).collect();
        if words.is_empty() {
            return Ok(cases);
        }
        z3.reset()?;
        let mut declared = Set::default();
        self.assume(z3, hypotheses, &mut declared)?;
        for s in words {
            if cases.len() as u64 * FEW_VALUES > MOST_CASES {
                break;
            }
            let most = self.terms.bv(64, FEW_VALUES);
            let few = self.terms.cmp("bvult", s, most);
            self.doubt(z3, &[few], &mut declared)?;
            let verdict = z3.check_once(self.meter)?;
            z3.send("(pop)\n")?;
            if verdict != Verdict::Unsat {
                continue;
            }
            let values: Vec<T> = (0..FEW_VALUES).map(|n| self.terms.bv(64, n)).collect();
            let each: Vec<T> = values.into_iter().map(|n| self.terms.eq(s, n)).collect();
            cases = cases.iter().flat_map(|case| each.iter().map(move |is| [case.as_slice(), &[*is]].concat())).collect();
        }
        Ok(cases)
    }
}

/// The conjuncts of `all`.
pub fn parts(terms: &Terms, all: &[T]) -> Vec<T> {
    let mut seen = Set::default();
    let mut out = Vec::new();
    for t in all {
        let each: &[T] = match terms.applied(*t) {
            Some(("and", parts)) => parts,
            _ => std::slice::from_ref(t),
        };
        out.extend(each.iter().filter(|t| terms.as_bool(**t) != Some(true) && seen.insert(**t)));
    }
    out
}
