// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements as linear forms over atoms, and what each atom brings with it.

use super::Call;
use super::atoms::{Atom, Is};
use super::kit::{K, Numerals};
use super::proof::{Node as P, Pf};
use super::read::{Shape, words};
use super::solve::How;
use super::write::{Ex, Node, Says};
use crate::int::Int;
use antt_values::{Cx, Map, Set, Val, View};
use std::collections::BTreeMap;
use std::rc::Rc;

/// A numeral's power takes its step under fewer successors than this; another's under so many written ones, or at such a numeral.
const SUCCESSORS: u32 = 64;
const WRITTEN: u32 = 3;
/// A numeral's power is worked out up to so many bits.
const BITS: u64 = 4_096;

/// A constant, and atoms with their coefficients, sorted, none of them 0.
pub struct Form {
    pub c: Int,
    pub a: Vec<(Atom, Int)>,
}

/// What comes with an atom.
#[derive(Default)]
pub struct Brings {
    /// what is read before it
    operands: Vec<Ex>,
    pub facts: Vec<(Says, Pf)>,
    /// the theorem that splits on it, with its numbers, and what each case is handed
    pub cases: Option<(K, Vec<Val>, [Vec<Says>; 2])>,
}

#[derive(Default)]
pub struct Forms {
    forms: Map<Says, Rc<Form>>,
    brings: Map<(Atom, How), Rc<Brings>>,
    closures: Map<(Says, How), Rc<[Atom]>>,
}

impl Forms {
    /// An atom has shown what it is.
    pub fn forget(&mut self) {
        self.brings.clear();
        self.closures.clear();
    }
}

type Terms = Vec<(Option<Atom>, Int)>;

pub fn le(a: Ex, b: Ex) -> Says {
    Says { eq: false, a, b }
}

pub fn eq(a: Ex, b: Ex) -> Says {
    Says { eq: true, a, b }
}

impl Call<'_, '_, '_> {
    /// `b - a`, multiplied out.
    pub fn form(&mut self, it: Says) -> Rc<Form> {
        if let Some(known) = self.known.forms.forms.get(&it) {
            return known.clone();
        }
        let mut terms = self.terms([(it.b, Int::ONE), (it.a, Int::from(-1))]);
        terms.sort_by_key(|it| it.0);
        let (c, a) = (Int::ZERO, Vec::new());
        let mut form = Form { c, a };
        for (x, k) in terms {
            match (x, form.a.last_mut()) {
                (None, _) => form.c = &form.c + &k,
                (Some(x), Some(last)) if last.0 == x => last.1 = &last.1 + &k,
                (Some(x), _) => form.a.push((x, k)),
            }
        }
        form.a.retain(|it| !it.1.is_zero());
        let form = Rc::new(form);
        self.known.forms.forms.insert(it, form.clone());
        form
    }

    /// The sum of these multiples. A node is gone into once, after all that stand over it.
    fn terms(&mut self, of: impl IntoIterator<Item = (Ex, Int)>) -> Terms {
        self.tc.m.meter.probe();
        let (mut todo, mut found) = (BTreeMap::<Ex, Int>::new(), Terms::new());
        let add = |todo: &mut BTreeMap<Ex, Int>, e, k: Int| {
            let had = todo.entry(e).or_insert(Int::ZERO);
            *had = &*had + &k;
        };
        of.into_iter().for_each(|(e, k)| add(&mut todo, e, k));
        while let Some((e, k)) = todo.pop_last() {
            self.toil(words(&k));
            match self.known.exs.node(e).clone() {
                _ if k.is_zero() => {}
                Node::Num(n) => {
                    self.pays_for(&k, &n);
                    found.push((None, &k * &n));
                }
                Node::At(x) => found.push((Some(Atom(x)), k)),
                Node::Suc(a) => {
                    found.push((None, k.clone()));
                    add(&mut todo, a, k);
                }
                Node::Add(a, b) => {
                    add(&mut todo, a, k.clone());
                    add(&mut todo, b, k);
                }
                Node::Mul(a, b) => match (self.numeral(a).cloned(), self.numeral(b).cloned()) {
                    (Some(n), _) => add(&mut todo, b, self.times(&k, &n)),
                    (_, Some(n)) => add(&mut todo, a, self.times(&k, &n)),
                    _ => {
                        let [left, right] = [(a, k), (b, Int::ONE)].map(|it| self.terms([it]));
                        for (x, k) in &left {
                            for (y, n) in &right {
                                let both = self.product(*x, *y);
                                found.push((both, self.times(k, n)));
                            }
                        }
                    }
                },
            }
        }
        found
    }

    fn times(&mut self, a: &Int, b: &Int) -> Int {
        self.pays_for(a, b);
        a * b
    }

    fn product(&mut self, x: Option<Atom>, y: Option<Atom>) -> Option<Atom> {
        let (Some(x), Some(y)) = (x, y) else {
            return x.or(y);
        };
        let mut all = [x, y].map(|it| self.factors(it)).concat();
        all.sort_unstable();
        Some(self.monomial(all))
    }

    fn factors(&self, it: Atom) -> Vec<Atom> {
        match &self.class(it).is {
            Is::Monomial(all) => all.to_vec(),
            _ => vec![it],
        }
    }

    /// What an unknown of the solver's stands for.
    pub fn unknown(&mut self, it: Atom) -> Ex {
        let all = self.factors(it);
        self.product_of(&all)
    }

    fn product_of(&mut self, all: &[Atom]) -> Ex {
        let all = Vec::from_iter(all.iter().map(|it| self.ex(Node::At(it.0))));
        let last = |rest, it| self.ex(Node::Mul(it, rest));
        all.into_iter().rev().reduce(last).expect("a factor")
    }

    /// All atoms that come with the statement, in the order of reading: those of its sides, each after its operands and before
    /// what it brings, and then its monomials. A product that is multiplied out stands after its factors.
    pub fn closure(&mut self, cx: Cx, it: Says, mut how: How) -> Rc<[Atom]> {
        how.past_the_counts = false;
        if let Some(known) = self.known.forms.closures.get(&(it, how)) {
            return known.clone();
        }
        enum Todo {
            Says(Says),
            Ex(Ex),
            Atom(Atom),
            Met(Atom),
        }
        let (mut todo, mut found) = (vec![Todo::Says(it)], Vec::new());
        let (mut exs, mut atoms) = (Set::default(), Set::default());
        while let Some(next) = todo.pop() {
            self.toil(1);
            match next {
                Todo::Says(it) => {
                    if how.products {
                        let form = self.form(it);
                        todo.extend(form.a.iter().rev().map(|it| Todo::Atom(it.0)));
                    }
                    todo.extend([Todo::Ex(it.b), Todo::Ex(it.a)]);
                }
                Todo::Ex(e) if exs.insert(e) => match *self.known.exs.node(e) {
                    Node::Num(_) => {}
                    Node::At(x) => todo.push(Todo::Atom(Atom(x))),
                    Node::Suc(a) => todo.push(Todo::Ex(a)),
                    Node::Add(a, b) | Node::Mul(a, b) => {
                        let whole = self.known.products.get(&e).filter(|it| atoms.insert(**it));
                        todo.extend(whole.map(|it| Todo::Met(*it)));
                        todo.extend([Todo::Ex(b), Todo::Ex(a)]);
                    }
                },
                Todo::Atom(x) if atoms.insert(x) => {
                    let brings = self.brought_by(cx, x, how);
                    let cases = brings.cases.iter().flat_map(|it| it.2.iter().flatten());
                    let after = (brings.facts.iter().map(|it| &it.0)).chain(cases);
                    todo.extend(after.rev().map(|it| Todo::Says(*it)));
                    todo.push(Todo::Met(x));
                    todo.extend(brings.operands.iter().rev().map(|it| Todo::Ex(*it)));
                }
                Todo::Met(x) => found.push(x),
                _ => {}
            }
        }
        let found = Rc::<[Atom]>::from(found);
        (self.known.forms.closures).insert((it, how), found.clone());
        found
    }

    /// A number of our own writing.
    fn own_number(&mut self, cx: Cx, op: K, args: [Val; 2], how: How) -> Ex {
        let v = self.operation(cx, op, &args);
        let outer = std::mem::replace(&mut self.known.atoms.writes, op != K::Div && op != K::Mod);
        let it = self.number(cx, v, how.products);
        self.known.atoms.writes = outer;
        it
    }

    pub fn brought_by(&mut self, cx: Cx, x: Atom, mut how: How) -> Rc<Brings> {
        self.tc.m.meter.probe();
        how.past_the_counts = false;
        if let Some(known) = self.known.forms.brings.get(&(x, how)) {
            return known.clone();
        }
        let (me, zero) = (self.ex(Node::At(x.0)), self.ex(Node::Num(Int::ZERO)));
        let is = match self.class(x).is.clone() {
            Is::Plain if how.wide >= 1 => {
                (self.computes_to_a_predecessor(cx, x)).map_or(Is::Plain, Is::Pred)
            }
            is => is,
        };
        let mut it = Brings::default();
        match is {
            Is::Plain | Is::Op(K::Mul, ..) => {}
            Is::Pred(a) => {
                let (e, next) = (self.number(cx, a, how.products), self.ex(Node::Suc(me)));
                let cases = [vec![eq(e, zero), eq(me, zero)], vec![eq(next, e)]];
                (it.operands, it.cases) = (vec![e], Some((K::PredCases, vec![a], cases)));
            }
            Is::Op(K::Div | K::Mod, a, b) => self.of_a_division(cx, x, (a, b), how, &mut it),
            Is::Op(K::Pow, c, e) => self.of_a_power(cx, me, (c, e), how, &mut it),
            Is::Op(op, a, b) => {
                let [s, t] = [a, b].map(|v| self.number(cx, v, how.products));
                let (k, cases) = match op {
                    K::Sub => {
                        let (back, less) = (self.ex(Node::Add(me, t)), self.above(t, s));
                        (K::SubSplit, [[le(t, s), eq(back, s)], [less, eq(me, zero)]])
                    }
                    _ => {
                        let ([x, y], k) = match op {
                            K::Min => ([s, t], K::MinSplit),
                            _ => ([t, s], K::MaxSplit),
                        };
                        (k, [[le(s, t), eq(me, x)], [self.above(s, t), eq(me, y)]])
                    }
                };
                (it.operands, it.cases) = (vec![s, t], Some((k, vec![a, b], cases.map(Vec::from))));
            }
            Is::Monomial(all) if how.wide >= 2 => self.of_a_monomial(cx, &all, how, &mut it),
            Is::Monomial(_) => {}
        }
        let it = Rc::new(it);
        self.known.forms.brings.insert((x, how), it.clone());
        it
    }

    /// The facts come with both quotient and remainder, the cases with the remainder.
    fn of_a_division(&mut self, cx: Cx, x: Atom, (a, b): (Val, Val), how: How, it: &mut Brings) {
        let by = self.number(cx, b, false);
        let numeral = self.numeral(by).filter(|n| n.is_pos()).cloned();
        if numeral.is_none() && !how.sums {
            return;
        }
        let [t, s] = [b, a].map(|v| self.number(cx, v, how.products));
        let [q, r] = [K::Div, K::Mod].map(|op| self.own_number(cx, op, [a, b], how));
        let (next, of) = (self.ex(Node::Suc(r)), self.written_number(cx, a));
        // (the quotient is met first)
        let is_the_remainder = r == self.ex(Node::At(x.0));
        it.operands = vec![t, s];
        it.operands.extend(is_the_remainder.then_some(q));
        if let Some(n) = numeral {
            let less = self.tc.numeral(&(&n - &Int::ONE));
            let (less, whole) = (self.pf(P::Tm(less, 0)), self.ex(Node::Mul(t, q)));
            let whole = self.ex(Node::Add(whole, r));
            it.facts
                .push((eq(whole, s), self.by(K::DivFact, &[of, less])));
            it.facts
                .push((le(next, t), self.by(K::ModFact, &[of, less])));
            return;
        }
        let quotient = self.operation(cx, K::Div, &[a, b]);
        let whole = self.own_number(cx, K::Mul, [b, quotient], how);
        let (whole, by) = (self.ex(Node::Add(whole, r)), self.written_number(cx, b));
        it.facts.push((eq(whole, s), self.by(K::DivAny, &[of, by])));
        if is_the_remainder {
            let zero = self.ex(Node::Num(Int::ZERO));
            let by_zero = vec![eq(t, zero), eq(q, zero), eq(r, s)];
            let cases = [by_zero, vec![le(next, t), le(q, s)]];
            it.cases = Some((K::ModCases, vec![a, b], cases));
        }
    }

    /// The numeral to which the base of a power in head form computes.
    fn numeral_base(&mut self, c: Val) -> Option<Int> {
        let c = self.tc.m.force(c);
        self.tc.number(c)
    }

    /// How many successors stand on the number, up to `most`, as it is written or as it computes.
    fn successors(&mut self, mut v: Val, most: u32, computed: bool) -> u32 {
        for n in 0..most {
            let top = match computed {
                true => self.top(v).head,
                false => self.tc.m.open(v),
            };
            match self.tc.m.view(top) {
                View::Con(c, fields) if c == self.kit.suc => v = fields.get(0),
                _ => return n,
            }
        }
        most
    }

    /// From which of the wider readings on a power takes its step; 0: with the products.
    fn steps_from(&mut self, x: Atom, (c, e): (Val, Val)) -> Option<u8> {
        if self.numeral_base(c).is_none() {
            return (1..=WRITTEN)
                .contains(&self.successors(e, WRITTEN + 1, false))
                .then_some(2);
        }
        (1..SUCCESSORS)
            .contains(&self.successors(e, SUCCESSORS, true))
            .then_some(())?;
        let written = |it: &mut Self, v| {
            let v = it.top(v).folded;
            let (View::Call(d, _, args) | View::Rigid(d, _, args)) = it.tc.m.view(v) else {
                return false;
            };
            d == it.kit.def(K::Pow) && args.len() == 2 && {
                let base = it.tc.m.open(args.get(0));
                it.tc.number(base).is_some() && it.successors(args.get(1), 1, false) == 1
            }
        };
        let all = self.writings(x).to_vec();
        Some(u8::from(!all.into_iter().any(|v| written(self, v))))
    }

    /// The first of the wider readings that has something to say of the atom.
    pub fn wants_a_reading(&mut self, cx: Cx, x: Atom) -> [bool; 4] {
        let mut from = [false; 4];
        match self.class(x).is {
            Is::Plain => from[1] = self.computes_to_a_predecessor(cx, x).is_some(),
            Is::Op(K::Mul, ..) => from[0] = true,
            Is::Op(K::Pow, c, e) => {
                if let Some(k) = self.steps_from(x, (c, e)) {
                    (from[usize::from(k)], from[2]) = (true, true);
                }
                let e = self.tc.m.open(e);
                from[3] = self.numeral_base(c).is_some() || self.shape_of_exponent(c, e).is_some();
            }
            _ => {}
        }
        from
    }

    /// A small numeral or a sum. An unknown's exponent is not computed.
    fn shape_of_exponent(&mut self, c: Val, e: Val) -> Option<Shape> {
        let e = self.tc.fold(e);
        let read = self.numeral_base(c).is_some() || !e.waits() || {
            let View::Call(d, ..) = self.tc.m.view(e) else {
                return None;
            };
            d == self.kit.def(K::Add)
        };
        match read.then(|| self.top(e).shape)? {
            it @ Shape::Numeral(n) if *self.numeral(n)? <= Int::from(i128::from(WRITTEN)) => {
                Some(it)
            }
            it @ Shape::Op(K::Add, ..) => Some(it),
            _ => None,
        }
    }

    fn of_a_power(&mut self, cx: Cx, me: Ex, (c, e): (Val, Val), how: How, it: &mut Brings) {
        let Node::At(x) = *self.known.exs.node(me) else {
            unreachable!("an atom")
        };
        if !how.products && how.wide == 0 {
            return;
        }
        let (base, one) = (self.numeral_base(c), self.ex(Node::Num(Int::ONE)));
        let steps = (self.steps_from(Atom(x), (c, e))).is_some_and(|from| from <= how.wide);
        let shape = match steps {
            true if base.is_some() => Some(self.top(e).shape),
            true => Some(Shape::Suc(self.under_a_successor(e))),
            false if how.wide >= 3 => self.shape_of_exponent(c, e),
            false => None,
        };
        let (k, args, [left, right]) = match shape {
            Some(Shape::Numeral(n)) if self.numeral(n).is_some_and(Int::is_zero) => {
                let c = self.written_number(cx, c);
                return it.facts.push((eq(me, one), self.by(K::PowNone, &[c])));
            }
            Some(Shape::Numeral(n)) => {
                let less = self.numeral(n).expect("a numeral") - &Int::ONE;
                let less = self.tc.numeral_value(&less);
                let power = self.operation(cx, K::Pow, &[c, less]);
                (K::PowStep, vec![c, less], [c, power])
            }
            Some(Shape::Suc(less)) => {
                let power = self.operation(cx, K::Pow, &[c, less]);
                (K::PowStep, vec![c, less], [c, power])
            }
            Some(Shape::Op(_, a, b)) if [a, b].iter().all(|&v| self.is_narrow(&base, v)) => {
                let both = [a, b].map(|v| self.operation(cx, K::Pow, &[c, v]));
                (K::PowSum, vec![c, a, b], both)
            }
            _ => (K::Pow, Vec::new(), [c, c]),
        };
        if k != K::Pow {
            let whole = self.own_number(cx, K::Mul, [left, right], how);
            let args = Vec::from_iter(args.into_iter().map(|v| self.written_number(cx, v)));
            it.facts.push((eq(me, whole), self.by(k, &args)));
        }
        if let Some(n) = base.filter(|n| how.wide >= 3 && n.is_pos()) {
            let less = self.tc.numeral(&(&n - &Int::ONE));
            let args = [self.pf(P::Tm(less, 0)), self.written_number(cx, e)];
            it.facts.push((le(one, me), self.by(K::PowPos, &args)));
        }
    }

    fn under_a_successor(&mut self, v: Val) -> Val {
        let v = self.tc.m.open(v);
        self.tc.m.part(v, 0)
    }

    /// Whether the numeral's power at this exponent is short enough to be worked out, or is not worked out.
    fn is_narrow(&mut self, base: &Option<Int>, e: Val) -> bool {
        let (Some(base), Shape::Numeral(n)) = (base, self.top(e).shape) else {
            return true;
        };
        let bits = self.numeral(n).and_then(Int::to_i128);
        bits.is_some_and(|n| n.saturating_mul(base.bits().into()) <= BITS.into())
    }

    /// The first factor that equals something is put in, on the rest.
    fn of_a_monomial(&mut self, cx: Cx, all: &[Atom], how: How, it: &mut Brings) {
        for (k, &x) in all.iter().enumerate() {
            let is_a_power = matches!(self.class(x).is, Is::Op(K::Pow, ..));
            let brings = is_a_power.then(|| self.brought_by(cx, x, how));
            let first = brings.and_then(|it| it.facts.first().copied());
            if let Some((says, proof)) = first.filter(|it| it.0.eq) {
                let rest = self.product_of(&[&all[..k], &all[k + 1..]].concat());
                let [a, b] = [says.a, says.b].map(|e| self.ex(Node::Mul(e, rest)));
                if self.multiplies_out(b) {
                    let rest = self.pf(P::Ex(rest));
                    it.facts.push((eq(a, b), self.pf(P::Times(proof, rest))));
                }
                return;
            }
        }
    }
}
