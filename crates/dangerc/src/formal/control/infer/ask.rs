//! How one claim is asked of the solver by itself: with few hypotheses first, then with all, and
//! last in parts and by cases.


use super::super::solver::{number, Ask, Halt, Solver, Verdict};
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
        Ok((z3.check_alone_from(effort, from, self.meter)?, declared))
    }

    /// Whether the claim follows from what is `known` and from `others`. It starts from `known`
    /// alone, and takes from `others` what each counterexample contradicts.
    pub(super) fn judged(&mut self, z3: &mut Solver, question: &Question<'_>) -> Result<(Verdict, Option<Vec<T>>), Halt> {
        let mut whole = true;
        let Question { known, others, stated, lemmas, claim, skolems } = *question;
        let mut used = parts(&self.terms, known);
        let mut left = parts(&self.terms, others);
        let own: Set = used.iter().copied().collect();
        left.retain(|t| !own.contains(t));
        let first = [parts(&self.terms, stated).into_iter().collect(), parts(&self.terms, lemmas).into_iter().collect()];
        for part in parts(&self.terms, &[claim]) {
            match self.pursued(z3, &mut used, &mut left, &first, part, skolems)? {
                Verdict::Unsat => continue,
                Verdict::Sat => return Ok((Verdict::Sat, None)),
                Verdict::Unknown => {}
            }
            let all: Vec<T> = known.iter().chain(others).copied().collect();
            let verdict = self.follow(z3, &all, &[part], Ask::Full)?;
            if verdict != Verdict::Unsat {
                return Ok((verdict, None));
            }
            whole = false;
        }
        Ok((Verdict::Unsat, whole.then_some(used)))
    }

    /// Whether `claim` follows from a few of `others`, and those that were tried. `Unknown` says that all
    /// have to be asked at once.
    pub(super) fn by_few(&mut self, z3: &mut Solver, others: &[T], claim: T) -> Result<(Verdict, Vec<T>), Halt> {
        let (mut used, mut left) = (Vec::new(), parts(&self.terms, others));
        for part in parts(&self.terms, &[claim]) {
            let verdict = self.pursued(z3, &mut used, &mut left, &Default::default(), part, &[])?;
            if verdict != Verdict::Unsat {
                return Ok((verdict, used));
            }
        }
        Ok((Verdict::Unsat, used))
    }

    /// Whether a few hypotheses prove `claim`. They stay in `used`, since they may serve again. A
    /// question that is hard as a whole is split into cases. `Sat` says that some state agrees with
    /// every hypothesis and not with the claim, and `Unknown` that all have to be asked at once.
    fn pursued(&mut self, z3: &mut Solver, used: &mut Vec<T>, left: &mut Vec<T>, first: &[Set; 2], claim: T, skolems: &[T]) -> Result<Verdict, Halt> {
        let mut cases = vec![Vec::new()];
        let mut whole = true;
        let mut rounds = 0;
        let mut from = 0;
        while let Some(case) = cases.last() {
            let effort = if whole { Ask::Short } else { Ask::Full };
            let (verdict, declared) = self.asked(z3, &[used, &case[..]].concat(), &[claim], effort, &mut from)?;
            match verdict {
                Verdict::Unsat => {
                    cases.pop();
                    continue;
                }
                Verdict::Unknown if whole => {
                    cases = self.split(z3, &[&used[..], left].concat(), skolems)?;
                    whole = false;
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
        }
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
        for s in skolems {
            if self.terms.sort(*s) != Sort::Scalar(Scalar::Bv(64)) {
                continue;
            }
            let most = self.terms.bv(64, FEW_VALUES);
            let few = self.terms.cmp("bvult", *s, most);
            if cases.len() as u64 * FEW_VALUES > MOST_CASES || self.follow(z3, hypotheses, &[few], Ask::Glance)? != Verdict::Unsat {
                continue;
            }
            let values: Vec<T> = (0..FEW_VALUES).map(|n| self.terms.bv(64, n)).collect();
            let each: Vec<T> = values.into_iter().map(|n| self.terms.eq(*s, n)).collect();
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
