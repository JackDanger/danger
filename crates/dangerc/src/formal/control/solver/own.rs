//! Answers most questions without z3: they are short, and over truth values and words of fixed size.
//!
//! A counterexample from here is one, since it was tried on the question as it was read. That there
//! is none is only this module's word for it. So it may choose what a search looks at next, and
//! nothing that is reported may rest on it: see [`super::Alone`].
//!
//! An answer depends on nothing but the text of the question.

mod bits;
mod dag;
mod sat;

use bits::Bits;
use dag::{Dag, Map, Op, FALSE, N, TRUE};
use sat::{Lit, Sat};

/// How many literals the clauses of a question may have for each unit of the work it may take. Longer ones
/// came to no answer, and took most of the time and gigabytes to write.
const EACH: u64 = 25;
/// The most that they may have in any question.
const LITERALS: u64 = 1 << 25;
/// How many literals may be written to say that reads at one index agree. Past that, it is said of those
/// that turn out to need it.
const PAIRS: usize = 1 << 17;
/// How often what a question states outright is put in place of what it equals.
const ROUNDS: usize = 12;
/// The longest words to divide by one that is not known. In bits, longer ones seldom come to an end.
const DIVIDED: u32 = 16;
/// The most terms in what stands for an unknown.
const LARGE: usize = 200;
/// How deep one line may nest. Terms have names, so lines are flat.
const DEEP: usize = 100;
/// The longest word.
const WIDE: u32 = 128;

/// The most literals allowed in a deterministically encoded certificate query.
const CERT_LITERALS: usize = 1 << 23;
/// The maximum SMT-LIB2 script size accepted for strict certificate loading.
const MAX_SCRIPT_BYTES: usize = 4 * 1_048_576;
/// Work budget for exporting a single RUP certificate.
const CERT_WORK: u64 = 50_000_000;

/// An array expression tracked symbolically by read-over-write.
#[derive(Clone, PartialEq, Eq)]
enum ArrayExpr {
    Var { id: u128, index: u32, elem: u32 },
    Const { index: u32, elem: u32, val: N },
    Store { base: Box<ArrayExpr>, idx: N, val: N },
    Ite { cond: N, then_arr: Box<ArrayExpr>, else_arr: Box<ArrayExpr> },
}

impl ArrayExpr {
    fn dims(&self) -> (u32, u32) {
        match self {
            ArrayExpr::Var { index, elem, .. } | ArrayExpr::Const { index, elem, .. } => (*index, *elem),
            ArrayExpr::Store { base, .. } => base.dims(),
            ArrayExpr::Ite { then_arr, .. } => then_arr.dims(),
        }
    }
}

pub(super) struct Own {
    dag: Dag,
    names: Map<String, N>,
    arrays: Map<String, ArrayExpr>,
    /// How many unknowns there are.
    unknown: u128,
    /// What each scope asserts, and the number `n` of an assertion named `h{n}`.
    scopes: Vec<Vec<(N, Option<usize>)>>,
    /// How much of the script was read.
    read: usize,
    /// How many scopes there were when an assertion could not be read.
    lost: Option<usize>,
    model: Option<Model>,
    /// The work since it was last asked for.
    work: u64,
    /// Empty between questions. Only its memory is kept.
    sat: Sat,
}

/// A value for each unknown that has one. Any other is zero.
#[derive(Default)]
struct Model {
    words: Map<N, u128>,
    arrays: Map<(u128, u128), u128>,
}

/// What a question without an answer rests on, by the numbers of its named assertions.
pub(super) struct Rests {
    pub few: Vec<usize>,
    /// Those that were not to be chosen from, if it is known which of them count.
    pub given: Option<Vec<usize>>,
}

/// Why nothing can be said. z3 is asked instead.
struct Lost;

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

/// Whether to answer without z3 at all. `DANGER_PROVE_OWN=off` asks z3 everything.
pub(super) fn wanted() -> bool {
    static WANTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *WANTED.get_or_init(|| std::env::var("DANGER_PROVE_OWN").as_deref() != Ok("off"))
}

impl Own {
    pub fn new() -> Self {
        Own { dag: Dag::new(), names: Map::default(), arrays: Map::default(), unknown: 0, scopes: vec![Vec::new()], read: 0, lost: None, model: None, sat: Sat::new(), work: 0 }
    }

    /// Starts over, in the same memory.
    pub fn forget(&mut self) {
        *self = Own { sat: std::mem::take(&mut self.sat), ..Own::new() };
    }

    pub fn work(&mut self) -> u64 {
        std::mem::take(&mut self.work)
    }

    /// Reads what `script` has beyond what was read of it before.
    fn listen(&mut self, script: &str) {
        let mut reader = Reader { text: script, at: self.read };
        while let Some(token) = reader.next() {
            let from = reader.at;
            if token != "(" || self.command(&mut reader).is_err() {
                reader.at = from;
                reader.skip();
            }
        }
        self.read = script.len();
    }

    fn command(&mut self, reader: &mut Reader<'_>) -> Result<(), Lost> {
        match reader.word()? {
            "assert" => {
                let said = reader.assertion(self);
                if said.is_err() {
                    self.lost.get_or_insert(self.scopes.len());
                }
                self.scopes.last_mut().ok_or(Lost)?.push(said?);
            }
            "define-fun" => {
                let name = reader.word()?;
                self.names.remove(name);
                self.arrays.remove(name);
                reader.expect("(")?;
                reader.expect(")")?;
                let from = reader.at;
                if reader.width().is_ok() {
                    let term = reader.term(self, 0)?;
                    self.names.insert(name.to_owned(), term);
                } else {
                    reader.at = from;
                    let expected = reader.array_sort()?;
                    let arr = reader.array(self, 0)?;
                    if arr.dims() != expected {
                        return Err(Lost);
                    }
                    self.arrays.insert(name.to_owned(), arr);
                }
            }
            "declare-const" => {
                let name = reader.word()?;
                self.names.remove(name);
                self.arrays.remove(name);
                self.unknown += 1;
                let from = reader.at;
                if let Ok(width) = reader.width() {
                    let var = self.dag.var(width, self.unknown);
                    self.names.insert(name.to_owned(), var);
                } else {
                    reader.at = from;
                    let (index, elem) = reader.array_sort()?;
                    self.arrays.insert(name.to_owned(), ArrayExpr::Var { id: self.unknown, index, elem });
                }
            }
            "push" => self.scopes.push(Vec::new()),
            "pop" => {
                self.scopes.pop();
                self.lost = self.lost.filter(|depth| *depth <= self.scopes.len());
            }
            "set-option" | "set-logic" => return Err(Lost),
            _ => {
                self.lost = Some(0);
                return Err(Lost);
            }
        }
        reader.expect(")")
    }

    /// Whether something satisfies all that `script` asserts. None if that is not known after `most`
    /// work.
    pub fn check(&mut self, script: &str, most: u64) -> Option<bool> {
        self.listen(script);
        self.model = None;
        if self.lost.is_some() {
            return None;
        }
        let asked: Vec<N> = self.scopes.iter().flatten().map(|(n, _)| *n).collect();
        let len = self.dag.len();
        let found = self.search(&asked, most);
        self.dag.cut(len);
        let Some(model) = found? else { return Some(false) };
        let holds = self.values(&model, &asked).iter().all(|v| *v == 1);
        debug_assert!(holds, "a model does not satisfy the question that it is for:\n{script}");
        self.model = holds.then_some(model);
        holds.then_some(true)
    }

    /// The same where `more` is asserted too, which is no part of the script.
    pub fn check_with(&mut self, script: &str, more: &str, most: u64) -> Option<bool> {
        self.listen(script);
        let (len, lost) = (self.dag.len(), self.lost);
        self.scopes.push(Vec::new());
        self.read = 0;
        self.listen(more);
        self.read = script.len();
        let found = self.check(script, most);
        self.scopes.pop();
        self.lost = lost;
        self.dag.cut(len);
        found
    }

    fn search(&mut self, asked: &[N], most: u64) -> Option<Option<Model>> {
        let mut said = Vec::new();
        let left = settled(&mut self.dag, asked.to_vec(), &mut said);
        self.work += self.dag.len() as u64;
        if left.contains(&FALSE) {
            return Some(None);
        }
        if self.dag.below(&left, |_| false).into_iter().any(|n| divided(&self.dag, n)) {
            return None;
        }
        let mut bits = Bits::new(&self.dag, std::mem::take(&mut self.sat));
        bits.bound(&left);
        left.iter().for_each(|n| bits.assert(*n));
        let long = literals(most);
        let answer = if bits.pairs() > PAIRS {
            bits.agreeing(most, long)
        } else if bits.agree(long) {
            bits.sat.solve(&[], most)
        } else {
            None
        };
        self.work += bits.sat.work + bits.sat.vars() as u64;
        let found = match answer {
            None => None,
            Some(Ok(())) => Some(Some(self.read(&bits, &said))),
            Some(Err(_)) => {
                let verified = bits.sat.verify_unsat();
                debug_assert!(verified, "RUP verification failed on UNSAT answer");
                verified.then_some(None)
            }
        };
        self.sat = bits.sat.kept();
        found
    }

    /// The model that `bits` found, and in it what each word that `said` puts in place of another is.
    fn read(&self, bits: &Bits<'_>, said: &[(N, N)]) -> Model {
        let read = |n: N| bits.found(n).map(|all| all.iter().enumerate().map(|(k, l)| u128::from(bits.sat.is_true(*l)) << k).sum::<u128>());
        let mut model = Model::default();
        for n in 0..self.dag.len() as N {
            if self.dag.at(n).op == Op::Var {
                model.words.extend(read(n).map(|v| (n, v)));
            }
        }
        for (array, reads) in &bits.reads {
            model.arrays.extend(reads.iter().filter_map(|(at, n)| Some(((*array, read(*at)?), read(*n)?))));
        }
        // What a word was put in place of has its value.
        for (var, is) in said.iter().rev() {
            let value = self.values(&model, &[*is])[0];
            model.words.insert(*var, value);
        }
        model
    }

    /// The numbers of a few named assertions of `script` that no assignment satisfies together with those that
    /// have no name. None if that is not known after `most` work. The tries to do without one more take about
    /// `each_most` at most, and none is made where no search was needed.
    pub fn core(&mut self, script: &str, most: u64, each_most: u64) -> Option<Vec<usize>> {
        self.rests(script, usize::MAX, (most, each_most)).ok().map(|rests| rests.few)
    }

    /// The same, where only the names below `choices` are chosen from. The others are given, and it says which of
    /// them count. Without any work left, only what is seen at once counts. Otherwise whether something satisfies them
    /// all, if that is known.
    pub fn rests(&mut self, script: &str, choices: usize, (most, each_most): (u64, u64)) -> Result<Rests, Option<bool>> {
        // Nothing read the end of it if the answer was kept.
        self.listen(script);
        if self.lost.is_some() {
            return Err(None);
        }
        let all = || self.scopes.iter().flatten();
        let plain: Vec<N> = all().filter(|(_, name)| name.is_none()).map(|(n, _)| *n).collect();
        let (named, names): (Vec<N>, Vec<usize>) = all().filter_map(|(n, name)| Some((*n, (*name)?))).unzip();
        let chosen: Vec<bool> = names.iter().map(|n| *n < choices).collect();
        let mut found = self.blamed(&plain, &named, &chosen, &(0..named.len()).collect::<Vec<_>>(), (most, each_most))?;
        let end = self.work.saturating_add(each_most);
        // The first ones stay, which are the simplest.
        for without in found.0.clone().into_iter().rev() {
            if !found.0.contains(&without) || self.work >= end {
                continue;
            }
            let fewer: Vec<usize> = (0..named.len()).filter(|k| !chosen[*k] || (*k != without && found.0.contains(k))).collect();
            // What was seen without a search is not worth one now.
            let left = if found.1.is_some() { 0 } else { end - self.work };
            if let Ok(blamed) = self.blamed(&plain, &named, &chosen, &fewer, (left, left)) {
                found = blamed;
            }
        }
        let numbers = |places: Vec<usize>| {
            let mut out: Vec<usize> = places.into_iter().map(|k| names[k]).collect();
            out.sort_unstable();
            out
        };
        Ok(Rests { few: numbers(found.0), given: found.1.map(numbers) })
    }

    /// The places of a few of the `chosen` among `some` of `named` that nothing satisfies together with `plain` and the
    /// others, in order, and those of the others that count if that is known. Otherwise whether something does, if that
    /// is known.
    fn blamed(&mut self, plain: &[N], named: &[N], chosen: &[bool], some: &[usize], (most, each_most): (u64, u64)) -> Result<Blamed, Option<bool>> {
        let len = self.dag.len();
        let mut traces = Traces::new(chosen);
        let asked = plain.iter().map(|n| (*n, NOBODY)).chain(some.iter().map(|k| (named[*k], traces.one(*k)))).collect();
        let left = traced(&mut self.dag, asked, &mut traces);
        self.work += self.dag.len() as u64;
        let split = |traces: &Traces, trace: Trace| -> (Vec<usize>, Vec<usize>) { traces.of(trace).into_iter().partition(|k| chosen[*k]) };
        let found = match left {
            Err(trace) => {
                let (few, given) = split(&traces, trace);
                Ok((few, Some(given)))
            }
            Ok(_) if most == 0 => Err(None),
            Ok(left) => {
                let sure: Vec<N> = left.iter().filter(|(_, trace)| !traces.chosen[*trace as usize]).map(|(n, _)| *n).collect();
                let mut bits = Bits::new(&self.dag, std::mem::take(&mut self.sat));
                bits.bound(&sure);
                sure.iter().for_each(|n| bits.assert(*n));
                let each: Vec<(Lit, Trace)> = left.iter().filter(|(_, trace)| traces.chosen[*trace as usize]).map(|(n, trace)| (bits.truth(*n), *trace)).collect();
                let assumed: Vec<Lit> = each.iter().map(|(l, _)| *l).collect();
                let said = if bits.agree(literals(most)) { bits.sat.solve(&assumed, most) } else { None };
                let holds = said.as_ref().map(Result::is_ok);
                let mut core = said.and_then(Result::err);
                for without in assumed.iter().rev() {
                    let Some(all) = core.as_ref().filter(|c| c.contains(without)) else { continue };
                    let fewer: Vec<Lit> = assumed.iter().copied().filter(|l| l != without && all.contains(l)).collect();
                    if let Some(Err(blamed)) = bits.sat.solve(&fewer, each_most) {
                        core = Some(blamed);
                    }
                }
                self.work += bits.sat.work + bits.sat.vars() as u64;
                self.sat = bits.sat.kept();
                core.map(|core| {
                    let blamed = core.iter().filter_map(|l| Some(each.iter().find(|(e, _)| e == l)?.1));
                    let trace = blamed.fold(NOBODY, |all, trace| traces.both(all, trace));
                    (split(&traces, trace).0, None)
                }).ok_or(holds)
            }
        };
        self.dag.cut(len);
        found
    }

    /// What each of `terms` is in the last model, as z3 writes it. None if one cannot be read.
    pub fn told(&mut self, terms: &[String]) -> Option<Vec<String>> {
        let len = self.dag.len();
        let read: Result<Vec<N>, Lost> = terms.iter().map(|t| Reader { text: t, at: 0 }.term(self, 0)).collect();
        let out = read.ok().zip(self.model.as_ref()).map(|(all, model)| {
            let values = self.values(model, &all);
            all.iter().zip(values).map(|(n, v)| written(self.dag.width(*n), v)).collect()
        });
        self.dag.cut(len);
        out
    }

    fn values(&self, model: &Model, all: &[N]) -> Vec<u128> {
        let mut known: Map<N, u128> = Map::default();
        for n in self.dag.below(all, |_| false) {
            let node = self.dag.at(n);
            let args: Vec<u128> = node.args.iter().map(|a| known[a]).collect();
            let value = match node.op {
                Op::Var => model.words.get(&n).copied(),
                Op::Read => model.arrays.get(&(node.num, args[0])).copied(),
                _ => Some(self.dag.value(node.op, node.width.max(1), node.num, &args, &node.args)),
            };
            known.insert(n, value.unwrap_or(0));
        }
        all.iter().map(|n| known[n]).collect()
    }

    fn apply(&mut self, op: &str, at: &[u32], args: &[N]) -> Result<N, Lost> {
        let dag = &mut self.dag;
        let width = args.first().map_or(0, |a| dag.width(*a));
        let same = args.iter().all(|a| dag.width(*a) == width);
        Ok(match (op, args) {
            ("not", [a]) if width == 0 => dag.not(*a),
            ("and", _) if same && width == 0 => dag.and(args),
            ("or", _) if same && width == 0 => dag.or(args),
            ("=>", [a, b]) if same && width == 0 => {
                let not = dag.not(*a);
                dag.or(&[not, *b])
            }
            ("=", [a, b]) if same => dag.eq(*a, *b),
            ("distinct", [a, b]) if same => {
                let eq = dag.eq(*a, *b);
                dag.not(eq)
            }
            ("distinct", args) if same && args.len() > 2 => {
                let mut neqs = Vec::with_capacity(args.len() * (args.len() - 1) / 2);
                for i in 0..args.len() {
                    for j in i + 1..args.len() {
                        let eq = dag.eq(args[i], args[j]);
                        neqs.push(dag.not(eq));
                    }
                }
                dag.and(&neqs)
            }
            ("ite", [c, a, b]) if width == 0 && dag.width(*a) == dag.width(*b) => dag.ite(*c, *a, *b),
            _ if width == 0 => return Err(Lost),
            ("bvult", [a, b]) | ("bvugt", [b, a]) if same => dag.less(*a, *b),
            ("bvuge", [a, b]) | ("bvule", [b, a]) if same => {
                let less = dag.less(*a, *b);
                dag.not(less)
            }
            ("bvslt", [a, b]) | ("bvsgt", [b, a]) if same => {
                let [a, b] = [dag.raised(*a), dag.raised(*b)];
                dag.less(a, b)
            }
            ("bvsge", [a, b]) | ("bvsle", [b, a]) if same => {
                let [a, b] = [dag.raised(*a), dag.raised(*b)];
                let less = dag.less(a, b);
                dag.not(less)
            }
            ("bvadd", _) if same => dag.add(args),
            ("bvsub", [a, b]) if same => {
                let minus = dag.neg(*b);
                dag.add(&[*a, minus])
            }
            ("bvneg", [a]) => dag.neg(*a),
            ("bvnot", [_]) => dag.other(Op::Flip, width, 0, args),
            ("bvmul", [_, _]) if same => dag.other(Op::Mul, width, 0, args),
            ("bvudiv", [_, _]) if same => dag.other(Op::Div, width, 0, args),
            ("bvurem", [_, _]) if same => dag.other(Op::Rem, width, 0, args),
            ("bvsdiv", [a, b]) if same => {
                let one = dag.word(1, 1);
                let sign_a = dag.other(Op::Extract, 1, u128::from(width - 1), &[*a]);
                let sign_b = dag.other(Op::Extract, 1, u128::from(width - 1), &[*b]);
                let a_neg = dag.eq(sign_a, one);
                let b_neg = dag.eq(sign_b, one);
                let neg_a = dag.neg(*a);
                let neg_b = dag.neg(*b);
                let abs_a = dag.ite(a_neg, neg_a, *a);
                let abs_b = dag.ite(b_neg, neg_b, *b);
                let q = dag.other(Op::Div, width, 0, &[abs_a, abs_b]);
                let neg_q = dag.neg(q);
                let same_sign = dag.eq(a_neg, b_neg);
                dag.ite(same_sign, q, neg_q)
            }
            ("bvsrem", [a, b]) if same => {
                let one = dag.word(1, 1);
                let sign_a = dag.other(Op::Extract, 1, u128::from(width - 1), &[*a]);
                let sign_b = dag.other(Op::Extract, 1, u128::from(width - 1), &[*b]);
                let a_neg = dag.eq(sign_a, one);
                let b_neg = dag.eq(sign_b, one);
                let neg_a = dag.neg(*a);
                let neg_b = dag.neg(*b);
                let abs_a = dag.ite(a_neg, neg_a, *a);
                let abs_b = dag.ite(b_neg, neg_b, *b);
                let r = dag.other(Op::Rem, width, 0, &[abs_a, abs_b]);
                let neg_r = dag.neg(r);
                dag.ite(a_neg, neg_r, r)
            }
            ("bvshl", [_, _]) if same => dag.other(Op::Shl, width, 0, args),
            ("bvlshr", [_, _]) if same => dag.other(Op::Lshr, width, 0, args),
            ("bvashr", [_, _]) if same => dag.other(Op::Ashr, width, 0, args),
            ("bvand", [first, rest @ ..]) if same && !rest.is_empty() => rest.iter().fold(*first, |acc, b| dag.other(Op::Both, width, 0, &[acc, *b])),
            ("bvxor", [first, rest @ ..]) if same && !rest.is_empty() => rest.iter().fold(*first, |acc, b| dag.other(Op::Xor, width, 0, &[acc, *b])),
            ("bvor", [first, rest @ ..]) if same && !rest.is_empty() => rest.iter().fold(*first, |acc, b| {
                let none = [dag.other(Op::Flip, width, 0, &[acc]), dag.other(Op::Flip, width, 0, &[*b])];
                let none = dag.other(Op::Both, width, 0, &none);
                dag.other(Op::Flip, width, 0, &[none])
            }),
            ("concat", [_, b]) if width + dag.width(*b) <= WIDE => dag.other(Op::Concat, width + dag.width(*b), 0, args),
            _ => match (op, at, args) {
                ("zero_extend", [more], [_]) if width.saturating_add(*more) <= WIDE => dag.other(Op::Widen, width + more, 0, args),
                ("sign_extend", [more], [a]) if width.saturating_add(*more) <= WIDE => {
                    if *more == 0 {
                        *a
                    } else {
                        let sign = dag.other(Op::Extract, 1, u128::from(width - 1), &[*a]);
                        let one = dag.word(1, 1);
                        let is_neg = dag.eq(sign, one);
                        let ones = dag.word(*more, u128::MAX);
                        let zeros = dag.word(*more, 0);
                        let ext = dag.ite(is_neg, ones, zeros);
                        dag.other(Op::Concat, width + more, 0, &[ext, *a])
                    }
                }
                ("extract", [high, low], [_]) if low <= high && *high < width => dag.other(Op::Extract, high - low + 1, u128::from(*low), args),
                _ => return Err(Lost),
            },
        })
    }

    fn select(&mut self, arr: &ArrayExpr, place: N) -> Result<N, Lost> {
        let (index, elem) = arr.dims();
        if self.dag.width(place) != index {
            return Err(Lost);
        }
        Ok(match arr {
            ArrayExpr::Var { id, .. } => self.dag.other(Op::Read, elem, *id, &[place]),
            ArrayExpr::Const { val, .. } => *val,
            ArrayExpr::Store { base, idx, val } => {
                let eq = self.dag.eq(*idx, place);
                if eq == TRUE {
                    *val
                } else if eq == FALSE {
                    self.select(base, place)?
                } else {
                    let rest = self.select(base, place)?;
                    self.dag.ite(eq, *val, rest)
                }
            }
            ArrayExpr::Ite { cond, then_arr, else_arr } => {
                if *cond == TRUE {
                    self.select(then_arr, place)?
                } else if *cond == FALSE {
                    self.select(else_arr, place)?
                } else {
                    let a = self.select(then_arr, place)?;
                    let b = self.select(else_arr, place)?;
                    self.dag.ite(*cond, a, b)
                }
            }
        })
    }

    fn array_eq(&mut self, a: &ArrayExpr, b: &ArrayExpr) -> Result<N, Lost> {
        let (index, elem) = a.dims();
        if (index, elem) != b.dims() {
            return Err(Lost);
        }
        if a == b {
            return Ok(TRUE);
        }
        match (a, b) {
            (ArrayExpr::Const { val: v1, .. }, ArrayExpr::Const { val: v2, .. }) => return Ok(self.dag.eq(*v1, *v2)),
            (ArrayExpr::Store { base, idx, val }, other) | (other, ArrayExpr::Store { base, idx, val }) if **base == *other => {
                let old = self.select(base, *idx)?;
                return Ok(self.dag.eq(old, *val));
            }
            (ArrayExpr::Store { base: b1, idx: i1, val: v1 }, ArrayExpr::Store { base: b2, idx: i2, val: v2 }) if b1 == b2 && i1 == i2 => {
                return Ok(self.dag.eq(*v1, *v2));
            }
            _ => {}
        }
        // Extensional expansion for small index domains (at most 16 elements).
        if index <= 4 {
            let mut eqs = Vec::with_capacity(1 << index);
            for k in 0..(1u128 << index) {
                let idx = self.dag.word(index, k);
                let va = self.select(a, idx)?;
                let vb = self.select(b, idx)?;
                eqs.push(self.dag.eq(va, vb));
            }
            return Ok(self.dag.and(&eqs));
        }
        Err(Lost)
    }

    fn load_strict(&mut self, script: &str) -> Result<Vec<N>, String> {
        if !script.is_ascii() || script.len() > MAX_SCRIPT_BYTES {
            return Err("SMT-LIB2 script must be ASCII and at most 4 MiB".into());
        }
        let mut reader = Reader { text: script, at: 0 };
        let mut asked = Vec::new();
        let mut saw_logic = false;
        let mut saw_other = false;
        let mut saw_check_sat = false;
        while let Some(token) = reader.next() {
            if saw_check_sat {
                return Err("unexpected tokens after (check-sat)".into());
            }
            if token != "(" {
                return Err(format!("expected `(` in SMT-LIB2 script, got `{token}`"));
            }
            let cmd = reader.word().map_err(|_| "unexpected end of SMT-LIB2 command".to_owned())?;
            match cmd {
                "set-logic" => {
                    if saw_logic || saw_other {
                        return Err("set-logic must appear at most once before other commands".into());
                    }
                    let logic = reader.word().map_err(|_| "missing logic name".to_owned())?;
                    if !matches!(logic, "QF_UF" | "QF_BV" | "QF_ABV" | "QF_AUFBV" | "ALL") {
                        return Err(format!("unsupported SMT-LIB2 logic `{logic}` for RUP certificates"));
                    }
                    reader.expect(")").map_err(|_| "expected `)` after set-logic".to_owned())?;
                    saw_logic = true;
                }
                "declare-const" => {
                    saw_other = true;
                    let name = reader.word().map_err(|_| "missing constant name".to_owned())?;
                    if matches!(name, "(" | ")") {
                        return Err("invalid constant name".into());
                    }
                    if self.names.contains_key(name) || self.arrays.contains_key(name) {
                        return Err(format!("duplicate SMT-LIB2 declaration `{name}`"));
                    }
                    self.unknown += 1;
                    let from = reader.at;
                    if let Ok(width) = reader.width() {
                        let var = self.dag.var(width, self.unknown);
                        self.names.insert(name.to_owned(), var);
                    } else {
                        reader.at = from;
                        let (index, elem) = reader.array_sort().map_err(|_| format!("unsupported sort for `{name}`"))?;
                        self.arrays.insert(name.to_owned(), ArrayExpr::Var { id: self.unknown, index, elem });
                    }
                    reader.expect(")").map_err(|_| format!("expected `)` after declare-const `{name}`"))?;
                }
                "define-fun" => {
                    saw_other = true;
                    let name = reader.word().map_err(|_| "missing function name".to_owned())?;
                    if matches!(name, "(" | ")") {
                        return Err("invalid function name".into());
                    }
                    if self.names.contains_key(name) || self.arrays.contains_key(name) {
                        return Err(format!("duplicate SMT-LIB2 definition `{name}`"));
                    }
                    reader.expect("(").map_err(|_| format!("expected `()` parameter list for `{name}`"))?;
                    reader.expect(")").map_err(|_| format!("parameterized define-fun `{name}` is not supported"))?;
                    let from = reader.at;
                    if let Ok(expected_width) = reader.width() {
                        let term = reader.term(self, 0).map_err(|_| format!("unsupported body in define-fun `{name}`"))?;
                        if self.dag.width(term) != expected_width {
                            return Err(format!("sort mismatch in define-fun `{name}`"));
                        }
                        self.names.insert(name.to_owned(), term);
                    } else {
                        reader.at = from;
                        let expected = reader.array_sort().map_err(|_| format!("unsupported return sort in define-fun `{name}`"))?;
                        let arr = reader.array(self, 0).map_err(|_| format!("unsupported array body in define-fun `{name}`"))?;
                        if arr.dims() != expected {
                            return Err(format!("array sort mismatch in define-fun `{name}`"));
                        }
                        self.arrays.insert(name.to_owned(), arr);
                    }
                    reader.expect(")").map_err(|_| format!("expected `)` after define-fun `{name}`"))?;
                }
                "assert" => {
                    saw_other = true;
                    let term = reader.term(self, 0).map_err(|_| "unsupported expression in assert".to_owned())?;
                    if self.dag.width(term) != 0 {
                        return Err("assert expects a Bool term".into());
                    }
                    reader.expect(")").map_err(|_| "expected `)` after assert".to_owned())?;
                    asked.push(term);
                }
                "check-sat" => {
                    reader.expect(")").map_err(|_| "expected `)` after check-sat".to_owned())?;
                    saw_check_sat = true;
                }
                other => return Err(format!("unsupported SMT-LIB2 command `{other}` for RUP certificates")),
            }
        }
        if !saw_check_sat {
            return Err("SMT-LIB2 script must end with (check-sat)".into());
        }
        Ok(asked)
    }
}

fn sha256_u32_slice(words: &[u32]) -> String {
    let mut bytes = Vec::with_capacity(8 + words.len() * 4);
    bytes.extend_from_slice(&(words.len() as u64).to_le_bytes());
    for &w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    crate::cli::toolchain::sha256_bytes(&bytes)
}

/// Deterministically encodes a strict SMT-LIB2 script into CNF with zero SAT search.
fn encode_cnf(script: &str) -> Result<(usize, Vec<u32>, Sat), String> {
    let mut own = Own::new();
    let asked = own.load_strict(script)?;
    let mut said = Vec::new();
    let left = settled(&mut own.dag, asked, &mut said);
    if left.contains(&FALSE) {
        let mut sat = Sat::new();
        let yes = sat.var();
        sat.add(&[yes]);
        sat.add(&[]);
        return Ok((sat.vars(), sat.orig().to_vec(), sat));
    }
    if own.dag.below(&left, |_| false).into_iter().any(|n| divided(&own.dag, n)) {
        return Err("symbolic bitvector division wider than 16 bits is not supported for RUP certificates".into());
    }
    let mut bits = Bits::new(&own.dag, Sat::new());
    bits.bound(&left);
    left.iter().for_each(|&n| bits.assert(n));
    if !bits.agree(CERT_LITERALS) || bits.sat.literals() > CERT_LITERALS {
        return Err("certificate CNF encoding exceeded literal limit".into());
    }
    Ok((bits.sat.vars(), bits.sat.orig().to_vec(), bits.sat))
}

fn check_obligation_label(label: Option<&str>) -> Result<(), String> {
    if let Some(s) = label {
        if s.is_empty()
            || !s.is_ascii()
            || s.bytes().any(|b| b.is_ascii_whitespace() || matches!(b, b'(' | b')' | b';' | b'"'))
        {
            return Err(format!("invalid RUP obligation label `{s}`"));
        }
    }
    Ok(())
}

/// Solves `script` deterministically, self-checks the RUP proof strictly, and formats
/// a `(danger-rup-v1 ...)` certificate S-expression.
pub(crate) fn export_rup(obligation: Option<&str>, script: &str) -> Result<String, String> {
    check_obligation_label(obligation)?;
    let (vars, orig, mut sat) = encode_cnf(script)?;
    match sat.solve(&[], CERT_WORK) {
        Some(Err(_)) => {}
        Some(Ok(())) => return Err("obligation is satisfiable (does not hold)".into()),
        None => return Err("work limit exceeded while exporting RUP certificate".into()),
    }
    let proof = sat.proof();
    sat::verify_rup_strict(vars, &orig, proof)?;
    let qsha = crate::cli::toolchain::sha256_bytes(script.as_bytes());
    let osha = sha256_u32_slice(&orig);
    let mut out = String::from("(danger-rup-v1");
    if let Some(label) = obligation {
        out.push_str(" :obligation ");
        out.push_str(label);
    }
    out.push_str(&format!(" :query-sha256 {qsha} :vars {vars} :orig-sha256 {osha} :proof ("));
    let mut i = 0;
    let mut first = true;
    while i < proof.len() {
        let len = proof[i] as usize;
        let lits = &proof[i + 1..i + 1 + len];
        i += 1 + len;
        if !first {
            out.push(' ');
        }
        first = false;
        out.push('(');
        for (k, &l) in lits.iter().enumerate() {
            if k > 0 {
                out.push(' ');
            }
            out.push_str(&l.to_string());
        }
        out.push(')');
    }
    out.push_str("))");
    Ok(out)
}

/// Replays a parsed `(danger-rup-v1 ...)` certificate against `script` with zero SAT search.
pub(crate) fn replay_rup_parts(
    expected_obligation: Option<&str>,
    script: &str,
    obligation: Option<&str>,
    query_sha: &str,
    vars: usize,
    orig_sha: &str,
    proof_clauses: &[Vec<u32>],
) -> Result<(), String> {
    if obligation != expected_obligation {
        return Err(format!("RUP obligation mismatch: expected {expected_obligation:?}, got {obligation:?}"));
    }
    let expected_qsha = crate::cli::toolchain::sha256_bytes(script.as_bytes());
    if query_sha != expected_qsha {
        return Err("RUP query SHA-256 mismatch".into());
    }
    let (actual_vars, orig, _sat) = encode_cnf(script)?;
    if vars != actual_vars {
        return Err(format!("RUP variable count mismatch: expected {actual_vars}, got {vars}"));
    }
    let expected_osha = sha256_u32_slice(&orig);
    if orig_sha != expected_osha {
        return Err("RUP CNF orig SHA-256 mismatch".into());
    }
    let mut proof_flat = Vec::new();
    for clause in proof_clauses {
        let len = u32::try_from(clause.len()).map_err(|_| "RUP clause too long".to_owned())?;
        proof_flat.push(len);
        proof_flat.extend_from_slice(clause);
    }
    sat::verify_rup_strict(actual_vars, &orig, &proof_flat)
}

fn literals(work: u64) -> usize {
    work.saturating_mul(EACH).min(LITERALS) as usize
}

fn written(width: u32, value: u128) -> String {
    match width {
        0 => (value == 1).to_string(),
        _ if width.is_multiple_of(4) => format!("#x{value:0digits$x}", digits = width as usize / 4),
        _ => format!("#b{value:0digits$b}", digits = width as usize),
    }
}

/// What is left of `asked` once everything it states outright is put in place of what it equals.
/// `said` gets each unknown that is gone, and what it equals.
fn settled(dag: &mut Dag, mut asked: Vec<N>, said: &mut Vec<(N, N)>) -> Vec<N> {
    for _ in 0..ROUNDS {
        let whole = dag.and(&asked);
        if whole == FALSE {
            return vec![FALSE];
        }
        let units: Vec<N> = match dag.at(whole).op {
            Op::And => dag.at(whole).args.to_vec(),
            _ => vec![whole],
        };
        let mut to: Map<N, N> = Map::default();
        let mut rest = Vec::with_capacity(units.len());
        for a in units.into_iter().filter(|a| *a != TRUE) {
            match valued(dag, a).filter(|(var, _)| !to.contains_key(var)) {
                Some((var, is)) => {
                    to.insert(var, is);
                    said.push((var, is));
                }
                None => rest.push(a),
            }
        }
        // The unknowns in what stands for others. None of them may be replaced in the same round.
        let mut within: Map<N, ()> = Map::default();
        let mut kept = Vec::with_capacity(rest.len());
        'next: for a in rest {
            for (var, is) in equated(dag, a) {
                if to.contains_key(&var) || within.contains_key(&var) {
                    continue;
                }
                let below = dag.below(&[is], |_| false);
                let vars: Vec<N> = below.iter().copied().filter(|n| dag.at(*n).op == Op::Var).collect();
                if below.len() <= LARGE && !vars.iter().any(|v| *v == var || to.contains_key(v)) {
                    within.extend(vars.into_iter().map(|v| (v, ())));
                    to.insert(var, is);
                    said.push((var, is));
                    continue 'next;
                }
            }
            kept.push(a);
        }
        let gone = to.len();
        // What is asserted holds wherever else it stands.
        for &a in &kept {
            let node = dag.at(a);
            let (n, is) = if node.op == Op::Not { (node.args[0], FALSE) } else { (a, TRUE) };
            to.entry(n).or_insert(is);
        }
        let mut next = Vec::with_capacity(kept.len());
        for &a in &kept {
            let node = dag.at(a);
            let (n, not) = if node.op == Op::Not { (node.args[0], true) } else { (a, false) };
            // It keeps its own form, over what its parts became.
            let args = dag.at(n).args.clone();
            let term = if args.is_empty() { to.get(&n).copied().filter(|is| dag.num(*is).is_some()).unwrap_or(n) } else { replaced(dag, &args, &mut to, |dag, args| dag.over(n, args)) };
            next.push(if not { dag.not(term) } else { term });
        }
        let same = gone == 0 && next == kept;
        asked = next;
        if same {
            break;
        }
    }
    asked
}

/// The places of a few choices, and those of the others that count if that is known.
pub type Blamed = (Vec<usize>, Option<Vec<usize>>);

/// Which named assertions something comes from, as a place in [`Traces`].
type Trace = u32;
const NOBODY: Trace = 0;

/// Sets of named assertions, each kept once.
struct Traces {
    words: usize,
    sets: Vec<Box<[u64]>>,
    /// Those that may be chosen from, and for each set whether it has one of them.
    choices: Box<[u64]>,
    chosen: Vec<bool>,
    known: Map<Box<[u64]>, Trace>,
    joined: Map<(Trace, Trace), Trace>,
}

impl Traces {
    fn new(chosen: &[bool]) -> Self {
        let words = chosen.len().div_ceil(64);
        let none = vec![0; words].into_boxed_slice();
        let mut choices = none.clone();
        (0..chosen.len()).filter(|k| chosen[*k]).for_each(|k| choices[k / 64] |= 1 << (k % 64));
        Traces { words, sets: vec![none.clone()], choices, chosen: vec![false], known: [(none, NOBODY)].into_iter().collect(), joined: Map::default() }
    }

    fn kept(&mut self, set: Box<[u64]>) -> Trace {
        if let Some(known) = self.known.get(&set) {
            return *known;
        }
        let trace = self.sets.len() as Trace;
        self.chosen.push(set.iter().zip(&self.choices).any(|(a, b)| a & b != 0));
        self.sets.push(set.clone());
        self.known.insert(set, trace);
        trace
    }

    fn one(&mut self, k: usize) -> Trace {
        let mut set = vec![0; self.words].into_boxed_slice();
        set[k / 64] |= 1 << (k % 64);
        self.kept(set)
    }

    fn both(&mut self, a: Trace, b: Trace) -> Trace {
        if a == b || b == NOBODY {
            return a;
        }
        if a == NOBODY {
            return b;
        }
        let pair = (a.min(b), a.max(b));
        if let Some(known) = self.joined.get(&pair) {
            return *known;
        }
        let set = self.sets[a as usize].iter().zip(&self.sets[b as usize]).map(|(a, b)| a | b).collect();
        let out = self.kept(set);
        self.joined.insert(pair, out);
        out
    }

    fn of(&self, trace: Trace) -> Vec<usize> {
        let set = &self.sets[trace as usize];
        (0..self.words * 64).filter(|k| set[k / 64] >> (k % 64) & 1 == 1).collect()
    }
}

/// [`settled`], where each assertion says what it comes from: what is left, or what a contradiction comes from.
fn traced(dag: &mut Dag, mut asked: Vec<(N, Trace)>, traces: &mut Traces) -> Result<Vec<(N, Trace)>, Trace> {
    for _ in 0..ROUNDS {
        // What is said by fewer comes first, so that what others say too is not blamed on them.
        asked.sort_by_key(|(_, trace)| traces.chosen[*trace as usize]);
        let mut said: Map<N, Trace> = Map::default();
        let mut units: Vec<(N, Trace)> = Vec::with_capacity(asked.len());
        let mut open: Vec<(N, Trace)> = asked.iter().rev().copied().collect();
        while let Some((a, trace)) = open.pop() {
            if a == TRUE || said.contains_key(&a) {
                continue;
            }
            if a == FALSE {
                return Err(trace);
            }
            if dag.at(a).op == Op::And {
                open.extend(dag.at(a).args.iter().rev().map(|n| (*n, trace)));
                continue;
            }
            let not = dag.not(a);
            if let Some(other) = said.get(&not) {
                return Err(traces.both(trace, *other));
            }
            said.insert(a, trace);
            units.push((a, trace));
        }
        let mut to: Map<N, (N, Trace)> = Map::default();
        let mut rest = Vec::with_capacity(units.len());
        for (a, trace) in units {
            match valued(dag, a).filter(|(var, _)| !to.contains_key(var)) {
                Some((var, is)) => drop(to.insert(var, (is, trace))),
                None => rest.push((a, trace)),
            }
        }
        let mut within: Map<N, ()> = Map::default();
        let mut kept = Vec::with_capacity(rest.len());
        'next: for (a, trace) in rest {
            for (var, is) in equated(dag, a) {
                if to.contains_key(&var) || within.contains_key(&var) {
                    continue;
                }
                let below = dag.below(&[is], |_| false);
                let vars: Vec<N> = below.iter().copied().filter(|n| dag.at(*n).op == Op::Var).collect();
                if below.len() <= LARGE && !vars.iter().any(|v| *v == var || to.contains_key(v)) {
                    within.extend(vars.into_iter().map(|v| (v, ())));
                    to.insert(var, (is, trace));
                    continue 'next;
                }
            }
            kept.push((a, trace));
        }
        let gone = to.len();
        for &(a, trace) in &kept {
            let node = dag.at(a);
            let (n, is) = if node.op == Op::Not { (node.args[0], FALSE) } else { (a, TRUE) };
            to.entry(n).or_insert((is, trace));
        }
        let mut next = Vec::with_capacity(kept.len());
        for &(a, trace) in &kept {
            let node = dag.at(a);
            let (n, not) = if node.op == Op::Not { (node.args[0], true) } else { (a, false) };
            let args = dag.at(n).args.clone();
            let (term, from) = if args.is_empty() {
                to.get(&n).copied().filter(|(is, _)| dag.num(*is).is_some()).unwrap_or((n, NOBODY))
            } else {
                for below in dag.below(&args, |n| to.contains_key(&n)) {
                    let old = dag.at(below).args.clone();
                    let (new, from) = placed(&old, &to, traces);
                    let term = if new[..] == old[..] { below } else { dag.over(below, &new) };
                    to.insert(below, (term, from));
                }
                let (new, from) = placed(&args, &to, traces);
                (dag.over(n, &new), from)
            };
            next.push((if not { dag.not(term) } else { term }, traces.both(trace, from)));
        }
        let same = gone == 0 && next.iter().map(|(n, _)| n).eq(kept.iter().map(|(n, _)| n));
        asked = next;
        if same {
            break;
        }
    }
    if let Some((_, trace)) = asked.iter().find(|(n, _)| *n == FALSE) {
        return Err(*trace);
    }
    Ok(asked)
}

/// What `to` puts in place of `args`, and what that comes from.
fn placed(args: &[N], to: &Map<N, (N, Trace)>, traces: &mut Traces) -> (Vec<N>, Trace) {
    let mut from = NOBODY;
    let new = args
        .iter()
        .map(|a| match to.get(a) {
            Some((is, trace)) => {
                from = traces.both(from, *trace);
                *is
            }
            None => *a,
        })
        .collect();
    (new, from)
}

/// Whether `n` is what [`DIVIDED`] rules out.
fn divided(dag: &Dag, n: N) -> bool {
    let node = dag.at(n);
    matches!(node.op, Op::Div | Op::Rem) && node.width > DIVIDED && dag.num(node.args[1]).is_none()
}

/// The unknown that an assertion gives a value, and which.
fn valued(dag: &Dag, a: N) -> Option<(N, N)> {
    let node = dag.at(a);
    let var = |n: N| dag.at(n).op == Op::Var;
    match (node.op, &node.args[..]) {
        (Op::Var, _) => Some((a, TRUE)),
        (Op::Not, &[b]) if var(b) => Some((b, FALSE)),
        (Op::Eq, &[p, q]) if var(p) && dag.num(q).is_some() => Some((p, q)),
        (Op::Eq, &[p, q]) if var(q) && dag.num(p).is_some() => Some((q, p)),
        _ => None,
    }
}

/// The unknowns that an assertion says are the same as something else.
fn equated(dag: &mut Dag, a: N) -> Vec<(N, N)> {
    let node = dag.at(a);
    let &[p, q] = &node.args[..] else { return Vec::new() };
    match node.op {
        Op::Eq if dag.width(p) > 0 => dag.solved(p, q),
        Op::Eq => [(p, q), (q, p)].into_iter().filter(|(n, _)| dag.at(*n).op == Op::Var).collect(),
        _ => Vec::new(),
    }
}

/// What `make` gives for `all` with every term in `to` replaced. `to` gets the terms this makes.
fn replaced(dag: &mut Dag, all: &[N], to: &mut Map<N, N>, make: impl Fn(&mut Dag, &[N]) -> N) -> N {
    let now = |to: &Map<N, N>, n: N| to.get(&n).copied().unwrap_or(n);
    for n in dag.below(all, |n| to.contains_key(&n)) {
        let old = dag.at(n).args.clone();
        let new: Vec<N> = old.iter().map(|a| now(to, *a)).collect();
        let term = if new[..] == old[..] { n } else { dag.over(n, &new) };
        to.insert(n, term);
    }
    let new: Vec<N> = all.iter().map(|a| now(to, *a)).collect();
    make(dag, &new)
}

impl<'a> Reader<'a> {
    fn next(&mut self) -> Option<&'a str> {
        let bytes = self.text.as_bytes();
        loop {
            while bytes.get(self.at).is_some_and(u8::is_ascii_whitespace) {
                self.at += 1;
            }
            if bytes.get(self.at) == Some(&b';') {
                while bytes.get(self.at).is_some_and(|&b| b != b'\n') {
                    self.at += 1;
                }
                continue;
            }
            break;
        }
        let from = self.at;
        let first = bytes.get(from)?;
        self.at += 1;
        if !matches!(first, b'(' | b')') {
            while bytes.get(self.at).is_some_and(|b| !matches!(b, b'(' | b')') && !b.is_ascii_whitespace()) {
                self.at += 1;
            }
        }
        self.text.get(from..self.at)
    }

    fn word(&mut self) -> Result<&'a str, Lost> {
        self.next().ok_or(Lost)
    }

    fn number<T: std::str::FromStr>(&mut self) -> Result<T, Lost> {
        self.word()?.parse().map_err(|_| Lost)
    }

    fn expect(&mut self, token: &str) -> Result<(), Lost> {
        if self.word()? == token { Ok(()) } else { Err(Lost) }
    }

    /// Reads on to the end of what stands in brackets here.
    fn skip(&mut self) {
        let mut open = 1;
        while open > 0 {
            match self.next() {
                Some("(") => open += 1,
                Some(")") => open -= 1,
                Some(_) => {}
                None => return,
            }
        }
    }

    /// The size of the words of a sort, and 0 for truth values.
    fn width(&mut self) -> Result<u32, Lost> {
        match self.word()? {
            "Bool" => return Ok(0),
            "(" => self.expect("_")?,
            _ => return Err(Lost),
        }
        self.expect("BitVec")?;
        let width = self.number()?;
        self.expect(")")?;
        if (1..=WIDE).contains(&width) { Ok(width) } else { Err(Lost) }
    }

    /// The `(index_width, elem_width)` of an `(Array K V)` sort.
    fn array_sort(&mut self) -> Result<(u32, u32), Lost> {
        self.expect("(")?;
        self.expect("Array")?;
        let index = self.width()?;
        let elem = self.width()?;
        self.expect(")")?;
        if index > 0 { Ok((index, elem)) } else { Err(Lost) }
    }

    fn array(&mut self, own: &mut Own, depth: usize) -> Result<ArrayExpr, Lost> {
        let token = self.word()?;
        if token != "(" {
            return own.arrays.get(token).cloned().ok_or(Lost);
        }
        if depth >= DEEP {
            return Err(Lost);
        }
        match self.word()? {
            "store" => {
                let base = self.array(own, depth + 1)?;
                let idx = self.term(own, depth + 1)?;
                let val = self.term(own, depth + 1)?;
                self.expect(")")?;
                let (index, elem) = base.dims();
                if own.dag.width(idx) == index && own.dag.width(val) == elem {
                    Ok(ArrayExpr::Store { base: Box::new(base), idx, val })
                } else {
                    Err(Lost)
                }
            }
            "ite" => {
                let cond = self.term(own, depth + 1)?;
                let then_arr = self.array(own, depth + 1)?;
                let else_arr = self.array(own, depth + 1)?;
                self.expect(")")?;
                if own.dag.width(cond) == 0 && then_arr.dims() == else_arr.dims() {
                    Ok(ArrayExpr::Ite { cond, then_arr: Box::new(then_arr), else_arr: Box::new(else_arr) })
                } else {
                    Err(Lost)
                }
            }
            "(" => {
                self.expect("as")?;
                self.expect("const")?;
                let (index, elem) = self.array_sort()?;
                self.expect(")")?;
                let val = self.term(own, depth + 1)?;
                self.expect(")")?;
                if own.dag.width(val) == elem {
                    Ok(ArrayExpr::Const { index, elem, val })
                } else {
                    Err(Lost)
                }
            }
            _ => Err(Lost),
        }
    }

    fn assertion(&mut self, own: &mut Own) -> Result<(N, Option<usize>), Lost> {
        let from = self.at;
        let mut name = None;
        let term = if self.word()? == "(" && self.word()? == "!" {
            let term = self.term(own, 0)?;
            self.expect(":named")?;
            name = Some(self.word()?.strip_prefix('h').and_then(|n| n.parse().ok()).ok_or(Lost)?);
            self.expect(")")?;
            term
        } else {
            self.at = from;
            self.term(own, 0)?
        };
        if own.dag.width(term) == 0 { Ok((term, name)) } else { Err(Lost) }
    }

    fn term(&mut self, own: &mut Own, depth: usize) -> Result<N, Lost> {
        let token = self.word()?;
        match token {
            "true" => return Ok(TRUE),
            "false" => return Ok(FALSE),
            "(" if depth < DEEP => {}
            _ if token.starts_with('#') => {
                let (digits, each) = token.strip_prefix("#x").map(|d| (d, 4)).or(token.strip_prefix("#b").map(|d| (d, 1))).ok_or(Lost)?;
                let width = digits.len() as u32 * each;
                let value = u128::from_str_radix(digits, 1 << each).map_err(|_| Lost)?;
                return if width <= WIDE { Ok(own.dag.word(width, value)) } else { Err(Lost) };
            }
            _ => return own.names.get(token).copied().ok_or(Lost),
        }
        let mut op = self.word()?;
        let mut at: Vec<u32> = Vec::new();
        match op {
            "_" => {
                let value = self.word()?.strip_prefix("bv").and_then(|n| n.parse().ok()).ok_or(Lost)?;
                let width = self.number()?;
                self.expect(")")?;
                return if (1..=WIDE).contains(&width) { Ok(own.dag.word(width, value)) } else { Err(Lost) };
            }
            "select" => {
                let arr = self.array(own, depth + 1)?;
                let place = self.term(own, depth + 1)?;
                self.expect(")")?;
                return own.select(&arr, place);
            }
            "(" => {
                self.expect("_")?;
                op = self.word()?;
                loop {
                    match self.word()? {
                        ")" => break,
                        n => at.push(n.parse().map_err(|_| Lost)?),
                    }
                }
            }
            _ => {}
        }
        let before_args = self.at;
        let mut args = Vec::new();
        loop {
            let from = self.at;
            if self.word()? == ")" {
                return own.apply(op, &at, &args);
            }
            self.at = from;
            match self.term(own, depth + 1) {
                Ok(arg) => args.push(arg),
                Err(Lost) if args.is_empty() && at.is_empty() && matches!(op, "=" | "distinct") => {
                    self.at = before_args;
                    let a = self.array(own, depth + 1)?;
                    let b = self.array(own, depth + 1)?;
                    self.expect(")")?;
                    let eq = own.array_eq(&a, &b)?;
                    return Ok(if op == "distinct" { own.dag.not(eq) } else { eq });
                }
                Err(Lost) => return Err(Lost),
            }
        }
    }
}

#[cfg(test)]
mod tests;
