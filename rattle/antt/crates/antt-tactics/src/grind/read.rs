// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a value to its term. The reading is a loop, so no depth of value fills the stack.

use super::code::Part;
use super::equal::{READ, TERMS};
use super::terms::{Code, Head, N};
use super::told::{Count, OrBroken};
use super::{Search, Try};
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::tc::RIGID;
use antt_values::cube::FIELDS;
use antt_values::value::{ATOMS, OPEN};
use antt_values::{Binder, Cx, DataId, Kind, Lenv, Machine, Node, Ren, Set, Tag, Tm, Val, View};

/// How many constructors and records in a row are read, as a rule and under `Means::far`, and how many codes one inside the other,
/// as a rule and under `Means::deep_code`. What lies below is left unread.
const IN_A_ROW: u16 = 10;
const FAR: u16 = 256;
const CODES: [u8; 2] = [3, 100];
/// How many terms of any kind are read one inside the other.
const DEEP: u32 = 2_000;
/// The steps in which a value that stands in code or far down must come to its head form: a hundredth of the search's, within these.
const IN_CODE: [u64; 2] = [300, 3_000];
/// How many calls are noted that have computed to one term.
const CALLS: usize = 16;
/// The steps for a value far down that is read at last; a third of them for one that an instance brings.
const FAR_DOWN: u64 = 30_000;
/// The steps in which to see what type a text gives to its part.
const BY_USE: u64 = 2_000;
/// How many of a call's arguments and their fields are gone through for the type of a value.
const IN_A_CALL: usize = 24;
/// So many calls at a value's head are opened one by one, so that a power is seen before it is computed.
const OPENED: u32 = 8;

/// What tells the type of a value, if that should be wanted.
#[derive(Clone, Copy)]
enum Place {
    Is(Val),
    /// argument k of an application or a constant
    Argument(Val, u32),
    /// index k of a match
    Index(Val, u32),
    /// field k of a value of this type
    Field(Val, Val, u32),
    /// a part of a closure, which comes with its type and the call that has computed to it
    Left((Val, Val), Val, Tm),
}

#[derive(Clone, Copy)]
struct Ask {
    v: Val,
    place: Place,
    row: u16,
    codes: u8,
    /// how many terms stand around it
    deep: u32,
    /// it stands in code or far down, and is computed only if that is quick
    quick: bool,
    /// the steps in which it has to come to its head form, if these are bounded
    most: Option<u64>,
    /// it is the cases of a match of this sort, and its place holds the call that computed to the match
    cases: Option<u32>,
}

/// A term whose parts are being read.
struct Begun {
    of: Val,
    is: Is,
    parts: usize,
    forms: [Val; 2],
    /// set if the value does not tell its type: that type, or `NONE`
    typed: Option<Val>,
}

enum Is {
    Head(Head),
    Cases(Head, u32),
    /// the function, then its arguments
    Applied,
    /// the value is read as its one part
    Part,
}

enum Work {
    Read(Ask),
    Make(Begun),
}

impl Begun {
    fn new((of, is): (Val, Is), parts: usize, forms: [Val; 2], typed: Option<Val>) -> Begun {
        Begun {
            of,
            is,
            parts,
            forms,
            typed,
        }
    }
}

impl Ask {
    fn part(self, v: Val, place: Place) -> Ask {
        Ask {
            v,
            place,
            row: 0,
            deep: self.deep + 1,
            cases: None,
            ..self
        }
    }

    fn told(self, v: Val) -> Ask {
        self.part(v, Place::Is(Val::NONE))
    }

    /// The type of a value that does not tell it.
    fn its_type(self, ty: Val) -> Ask {
        Ask {
            codes: 0,
            deep: 0,
            quick: true,
            ..self.told(ty)
        }
    }
}

impl Search<'_, '_, '_> {
    /// The term of a value of type `ty`, which may be `NONE` if the value is a type or tells its type. It is not yet in sight.
    pub fn read(&mut self, v: Val, ty: Val) -> N {
        self.read_at(v, Place::Is(ty))
    }

    fn read_at(&mut self, v: Val, place: Place) -> N {
        self.read_within(v, place, None)
    }

    /// `most`: the steps in which each part has to come to its head form, or else is left unread.
    fn read_within(&mut self, v: Val, place: Place, most: Option<u64>) -> N {
        self.probe();
        if let Some(&known) = self.terms.read.get(&v) {
            return known;
        }
        let first = Ask {
            v,
            place,
            row: 0,
            codes: 0,
            deep: 0,
            quick: false,
            most,
            cases: None,
        };
        let (mut work, mut done) = (vec![Work::Read(first)], Vec::new());
        while let Some(next) = work.pop() {
            match next {
                // Terms that wait for their parts count as nested computations.
                Work::Read(_) if !self.tc.m.meter.may_nest(work.len() as u32) => {
                    antt_values::limit::limit(antt_values::Limit::Nesting)
                }
                Work::Read(ask) => done.extend(self.begin(ask, &mut work)),
                Work::Make(it) => {
                    let from = done.len() - it.parts;
                    let n = self.finish(&it, &done[from..]);
                    done.truncate(from);
                    done.push(n);
                }
            }
        }
        done[0]
    }

    /// The values of the variables that a λ names only inside calls: they come into sight with it, though the calls do not.
    pub fn named_in_calls(&mut self, n: N) -> Vec<N> {
        let mut all = Vec::new();
        for (closure, call) in self.terms.closures.get(&n).cloned().unwrap_or_default() {
            let plan = self.code_plan(Code::Lam, closure);
            let text = self.tc.m.text_in(closure);
            let free = Vec::from_iter(self.tc.m.free(text, false));
            for (x, v) in (free.into_iter()).zip(self.tc.m.parts(closure).from(1).iter()) {
                let is_a_part =
                    (plan.parts.iter()).any(|it| self.tc.m.terms.var(it.text) == Some(x));
                if !is_a_part && self.is_in_scope(v) {
                    let (ty, x) = (self.type_of(n), self.tc.m.out().var(x));
                    all.push(self.read_at(v, Place::Left((closure, ty), call, x)));
                }
            }
        }
        all
    }

    /// Reads an unread value one stretch further, unless it is slow to compute.
    pub fn read_on(&mut self, n: N) -> N {
        let Head::Unread(v) = self.head(n) else {
            return n;
        };
        if self.far_head(n).is_none() {
            return n;
        }
        let (ty, most) = (
            self.type_of(n),
            if self.node(n).holes {
                IN_CODE[0]
            } else {
                FAR_DOWN
            },
        );
        let it = self.read_within(v, Place::Is(ty), Some(most));
        self.note_twins(n, it);
        it
    }

    /// Notes the call of a definition that has computed to the term.
    fn came_of(&mut self, n: N, shown: Val) {
        let (m, val) = (&*self.tc.m, self.node(n).val);
        let shut = || m.kind_of(val) == Some(Kind::Rigid) && m.aux(val) == m.aux(shown);
        if m.kind_of(shown) == Some(Kind::Call) && !shut() {
            let all = self.terms.calls.entry(n).or_default();
            if all.len() < CALLS && !all.contains(&shown) {
                all.push(shown);
            }
        }
    }

    /// The call as it is written: its definition, applied. It converts with what the call computes to.
    pub fn call_as_written(&mut self, call: Val) -> N {
        let View::Call(d, lv, args) = self.view(call) else {
            unreachable!("a call")
        };
        let (name, levels) = (self.tc.m.call_value(d, lv, &[]), self.tc.m.levels_at(call));
        let mut f = self.node_of(Head::Const(d, levels), &[], [name; 2], Val::NONE);
        for k in 0..args.len() {
            let x = self.read_at(args.get(k), Place::Argument(call, k as u32));
            let front = self.tc.m.like(call, self.tc.m.parts(call).to(k + 2).iter());
            f = self.node_of(Head::App, &[f, x], [front; 2], Val::NONE);
        }
        f
    }

    fn note_twins(&mut self, unread: N, read: N) {
        self.terms.twins.insert(unread, read);
        self.terms.twins.entry(read).or_insert(unread);
    }

    /// A late means: reads the unread values that soon come to a number, a stuck term or a constant; failing those, to code.
    pub fn read_far_down(&mut self) -> Try<bool> {
        let unread = |&n: &N| matches!(self.head(n), Head::Unread(_)) && self.is_added(n);
        let all = Vec::from_iter(self.terms.left.iter().copied().filter(unread));
        for code in [false, true] {
            let mut any = false;
            for &n in &all {
                let Some(head) = self.far_head(n) else {
                    continue;
                };
                let plain = head.stuck() || matches!(head.tag(), Tag::Nat | Tag::Lit | Tag::Con0);
                let suc = matches!(self.view(head), View::Con(c, _) if c == self.kit.suc);
                let built = matches!(head.tag(), Tag::Con | Tag::Rec);
                any |= (plain || suc || code && !built) && self.show_unread(n);
            }
            self.has_steps()?;
            if any {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn far_head(&mut self, n: N) -> Option<Val> {
        let v = (!self.terms.slow.contains(&n)).then(|| self.node(n).val);
        let head = v.and_then(|v| self.tc.a_look(FAR_DOWN, |tc| tc.m.force(v)));
        self.terms.slow.extend(head.is_none().then_some(n));
        head.or_broken(&self.broken)
    }

    /// The type that the value tells before it is computed.
    fn type_before(&mut self, v: Val) -> Option<Val> {
        let v = v.waits().then(|| self.tc.m.open(v))?;
        self.tc.own_type(v)
    }

    fn type_at(&mut self, v: Val, place: Place) -> Val {
        let ty = self.type_of_place(v, place).some();
        ty.or_else(|| self.type_before(v)).unwrap_or(Val::NONE)
    }

    /// Its type by the place that it has among the arguments of the call, or in their fields.
    fn type_in_the_call(&mut self, v: Val, call: Val) -> Option<Val> {
        let args = self.tc.m.parts(call.some()?).from(1);
        let placed = |(x, k)| (x, Place::Argument(call, k));
        let mut todo = Vec::from_iter(args.iter().zip(0..).map(placed));
        for at in 0..IN_A_CALL {
            let (x, place) = *todo.get(at)?;
            let known = self.tc.as_known(x);
            if x == v || known == v {
                return self.type_of_place(x, place).some();
            } else if matches!(known.tag(), Tag::Con | Tag::Rec) {
                let ty = self.type_of_place(x, place);
                let ty = self.force(ty);
                let fields = self.tc.m.parts(known).iter().zip(0..);
                todo.extend(fields.map(|(y, k)| (y, Place::Field(ty, known, k))));
            }
        }
        None
    }

    /// What `work` gives within so many steps. Running out of them does not count as a bound that the call has met.
    pub fn at_a_look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let met = self.tc.met_a_bound;
        let done = crate::tc::within(self, |it| it.tc, steps, work);
        self.tc.met_a_bound = met;
        done.or_broken(&self.broken)
    }

    fn type_of_place(&mut self, v: Val, place: Place) -> Val {
        self.probe();
        let m = &mut *self.tc.m;
        match place {
            Place::Is(ty) => ty,
            Place::Argument(whole, k) => {
                let (ty, args) = m.function(whole);
                m.along(ty, args.to(k as usize), true)
            }
            Place::Index(frame, k) => {
                let whole = m.elim_whole(frame, 0);
                let (ty, args) = m.function(whole);
                let before = args.len() - (m.parts(frame).len() - 2) + k as usize;
                m.along(ty, args.to(before), true)
            }
            Place::Field(ty, value, k) => self.type_of_field(ty, value, k as usize),
            Place::Left(code, call, part) => {
                let ty = (self.type_before(v)).or_else(|| self.type_in_the_call(v, call));
                let opened = self.tc.m.open(v);
                let used = |s: &mut Self| s.type_by_use(code, part, opened);
                let ty = ty.or_else(|| self.at_a_look(BY_USE, used)?);
                // (last, since the value may stand at another type here)
                let met = self.terms.type_met.get(&opened).copied();
                let fits = |&it: &Val| self.is_in_scope(it) || self.tc.names_a_rigid(opened);
                let ty = ty.or_else(|| met.filter(fits));
                ty.unwrap_or(Val::NONE)
            }
        }
    }

    /// The value with calls folded, its head form, and the last call that was opened. None if it had few steps and needs more.
    fn head_forms(&mut self, ask: Ask) -> Option<[Val; 3]> {
        let work = |s: &mut Self| {
            let folded = s.tc.fold(ask.v);
            let (mut v, mut last) = (folded, Val::NONE);
            for _ in 0..OPENED {
                if let (Tag::Flex, View::Elim(_, on, ..) | View::App(on, _) | View::Proj(on, _)) =
                    (v.tag(), s.view(v))
                {
                    // Forcing puts the head form in place of what is applied, projected or matched, so the folded form is noted first.
                    let head = s.force(on);
                    if head.neutral() {
                        s.terms.folded.insert(head, on);
                        break;
                    }
                    let next = s.tc.m.replay(v, head);
                    v = s.tc.m.open(next);
                    continue;
                } else if v.tag() != Tag::Call {
                    break;
                } else if s.tc.m.kind(v) == Kind::Op {
                    if s.is_too_costly(v) {
                        return [folded, v, last];
                    }
                    break;
                }
                last = v;
                let next = s.tc.m.step(v);
                v = s.tc.m.open(next);
            }
            let v = s.force(v);
            [folded, s.as_a_lambda(v).unwrap_or(v), last]
        };
        // (what an instance brings may compute for long at large numerals)
        let brought = self.terms.brought.tall > 0 && !self.reads_at_length();
        match (ask.v.waits(), ask.quick) {
            // (a hypothesis that the goal binds is first met as a part of its code)
            (true, true) if self.reads_at_length() => {
                self.at_a_look(self.until.saturating_sub(self.steps()) / 8, work)
            }
            (true, true) => {
                self.at_a_look((self.how.steps / 100).clamp(IN_CODE[0], IN_CODE[1]), work)
            }
            (true, false) if let Some(most) = ask.most => self.at_a_look(most, work),
            (true, false) if brought => self.at_a_look(FAR_DOWN / 3, work),
            _ => Some(work(self)),
        }
    }

    /// A power or a left shift at numerals for which the steps that are left cannot pay.
    fn is_too_costly(&mut self, call: Val) -> bool {
        let View::Call(d, _, args) = self.view(call) else {
            return false;
        };
        let power = self.kit.operation(d);
        if args.len() != 2 || power.is_some_and(|it| it != K::Pow) {
            return false;
        }
        let y = self.force(args.get(1));
        if y.as_nat().is_some_and(|it| it < 64)
            || power.is_none() && !self.tc.name_of(d.0).ends_with("shift_left")
        {
            return false;
        }
        self.tc.number(y).is_some_and(|y| {
            let x = self.force(args.get(0));
            let x = self.tc.number(x);
            x.is_some_and(|x| self.costs_too_much(power.is_some(), &x, &y))
        })
    }

    /// Whether the steps left cannot pay for `x ^ y`, or for `x` shifted left by `y`.
    pub fn costs_too_much(&mut self, power: bool, x: &Int, y: &Int) -> bool {
        let bits = u128::from(x.bits());
        let by = y.to_i128().map_or(u128::MAX, |it| it as u128);
        if bits <= u128::from(power) {
            return false;
        }
        let two = !power || *x == Int::pow2(x.bits() - 1);
        let all = match power {
            true => (bits - u128::from(two)).saturating_mul(by),
            false => bits.saturating_add(by),
        };
        let limbs = all / 64 + 1;
        let cost = match two && all <= 1 << 23 {
            true => limbs,
            false => limbs.saturating_mul(limbs) / 3,
        };
        let left = |end: u64| u128::from(self.tc.more(end.saturating_sub(self.steps())));
        if all > 1 << 30 || cost > left(self.until.max(self.ends)) {
            self.broken.at(Count::Steps);
            return true;
        } else if cost > left(self.until) / 2 {
            self.spares_the_tries(2 * cost as u64);
        }
        false
    }

    /// The search is about to end, and what is new is left unread.
    pub fn reads_no_more(&self) -> bool {
        self.terms.counted / READ > self.most(TERMS) || self.tries == 0 && self.has_steps().is_err()
    }

    /// The term if it is at hand; else the work for it is pushed.
    fn begin(&mut self, ask: Ask, work: &mut Vec<Work>) -> Option<N> {
        self.toil(1);
        if let Some(sort) = ask.cases {
            return self.begin_cases(ask, sort, work);
        }
        if let Some(&known) = self.terms.read.get(&ask.v) {
            return Some(known);
        }
        if ask.deep > 0 && self.reads_no_more() {
            // The top is still read, since callers count on its head.
            let untold = self.node_of(Head::Untold, &[], [Val::NONE; 2], Val::NONE);
            return Some(self.node_of(Head::Unread(ask.v), &[untold], [ask.v; 2], Val::NONE));
        }
        let place = self.keeps_its_type(ask.v).map_or(ask.place, Place::Is);
        let far = match self.how.means.far || !self.may_be_put_off() {
            true => FAR,
            false => IN_A_ROW,
        };
        let (down, built) = (ask.row > far, |v: Val| {
            matches!(v.tag(), Tag::Con | Tag::Rec)
        });
        let ask = Ask {
            quick: ask.quick || down,
            ..ask
        };
        let forms = match ask.deep > DEEP && (ask.deep > 4 * DEEP || !self.reads_at_length())
            || down && built(self.tc.as_known(ask.v))
        {
            true => None,
            false => self.head_forms(ask),
        };
        let Some([shown, v, last]) = forms.filter(|it| !(down && built(it[1]))) else {
            return self.unread(ask, place, work);
        };
        if let Some(&known) = self.terms.read.get(&v) {
            self.terms.read.insert(ask.v, known);
            self.came_of(known, shown);
            return Some(known);
        }
        let (mut parts, mut typed, mut is) = (Vec::new(), false, None);
        let mut of_type = Val::NONE;
        let arguments = |whole: Val, args: antt_values::Run| {
            let each = args.iter().zip(0..);
            Vec::from_iter(each.map(|(x, k)| ask.part(x, Place::Argument(whole, k))))
        };
        let folded = |s: &Self, v| s.terms.folded.get(&v).copied().unwrap_or(v);
        let code = ask.codes >= CODES[usize::from(self.how.means.deep_code)];
        match self.view(v) {
            View::Nat(_) | View::Big => {
                let n = self.tc.number(v).expect("a numeral");
                let it = self.numeral_term(&n);
                self.came_of(it, shown);
                return Some(it);
            }
            View::Con(c, fields) if self.tc.m.con_ref(c).data == self.kit.nat.0 => {
                match fields.is_empty() {
                    true => return Some(self.numeral_term(&Int::ZERO)),
                    false => (is, parts) = (Some(Head::Suc), vec![ask.told(fields.get(0))]),
                }
            }
            View::Char(_) | View::Str => is = Some(Head::Lit(self.tc.m.quote(self.call.cx, v))),
            View::Var(l) if l >= RIGID => is = Some(Head::Hole(l)),
            View::Var(l) => is = Some(Head::Var(l, self.tc.m.binder_of(v))),
            View::Dim(l) | View::CofVar(l) => is = Some(Head::Var(l, u32::MAX)),
            View::Type(l) => is = Some(Head::Type(self.tc.m.solved_level(l))),
            View::Rigid(d, _, args) | View::Call(d, _, args)
                if self.tc.m.is_operation(v) && self.is_whole(v) =>
            {
                (is, parts) = (Some(Head::Op(d)), arguments(v, args));
            }
            View::Rigid(d, _, args) if args.is_empty() => {
                is = Some(Head::Const(d, self.tc.m.levels_at(v)))
            }
            View::Rigid(d, lv, args) => {
                parts.push(ask.told(self.tc.m.call_value(d, lv, &[])));
                parts.extend(arguments(v, args));
            }
            View::App(f, args) => {
                parts.push(ask.told(folded(self, f)));
                parts.extend(arguments(v, args));
            }
            View::Proj(r, label) => {
                (is, parts) = (Some(Head::Proj(label)), vec![ask.told(folded(self, r))])
            }
            View::Elim(sort, on, cases, indices) => {
                let (on, cases) = (folded(self, on), self.tc.m.open(cases));
                let cases = self.tc.m.cases_as_written(cases);
                parts = vec![
                    ask.told(on),
                    Ask {
                        cases: Some(sort),
                        ..ask.part(cases, Place::Is(last))
                    },
                ];
                let each = indices.iter().zip(0..);
                parts.extend(each.map(|(x, k)| ask.part(x, Place::Index(v, k))));
                is = Some(Head::Elim(sort));
            }
            View::Data(d, sort, _, args) => {
                is = Some(Head::Data(d, sort, self.tc.m.levels_at(v)));
                parts = arguments(v, args);
            }
            View::Record(r, _, args) => {
                is = Some(Head::Record(r, self.tc.m.levels_at(v)));
                parts = arguments(v, args);
            }
            View::Con(..) | View::Rec(..) => {
                let (head, fields) = match self.view(v) {
                    View::Con(c, fields) => (Head::Con(c), fields),
                    View::Rec(labels, fields) => (Head::Rec(labels), fields),
                    _ => unreachable!(),
                };
                typed = !matches!(head, Head::Con(c) if !self.typed(c));
                let ty = match head {
                    Head::Con(c) if !typed => {
                        let (d, _, con, _) = self.tc.m.con_of(c);
                        (self.tc.m).data_value(d, con.sort, Lenv::NONE, &[])
                    }
                    _ => self.type_at(ask.v, place),
                };
                let former = self.force(ty);
                if let Some(&known) = self.terms.read_typed.get(&(v, former)) {
                    return Some(known);
                }
                of_type = ty;
                let field = |(x, k)| Ask {
                    row: ask.row + 1,
                    ..ask.part(x, Place::Field(former, v, k))
                };
                parts.extend(fields.iter().zip(0..).map(field));
                parts.extend(typed.then(|| ask.its_type(ty)));
                is = Some(head);
            }
            View::Nothing => is = Some(Head::Untold),
            View::ExtLam(f) if let Some(p) = self.path_applied(v, f, place) => {
                work.push(Work::Make(Begun::new(
                    (ask.v, Is::Part),
                    1,
                    [v, shown],
                    None,
                )));
                work.push(Work::Read(ask.told(p)));
                return None;
            }
            View::Ext(..) if let Some([ty, a, b]) = self.path_of(v) => {
                parts = vec![
                    ask.told(ty),
                    ask.part(a, Place::Is(ty)),
                    ask.part(b, Place::Is(ty)),
                ];
                is = Some(Head::Path);
            }
            View::Lam(Binder::Term, _) | View::Pi(..) | View::RecTy(..)
                if self.is_plain_code(v) =>
            {
                let shorter = (v.tag() == Tag::Lam && !self.how.means.long_functions)
                    .then(|| self.shorter(v));
                if let Some(f) = shorter.flatten() {
                    self.terms.functions[0] = true;
                    self.met.wants.long_functions = self.terms.functions[1];
                    work.push(Work::Make(Begun::new(
                        (ask.v, Is::Part),
                        1,
                        [v, shown],
                        None,
                    )));
                    work.push(Work::Read(ask.part(f, place)));
                    return None;
                }
                let kind = match v.tag() {
                    Tag::Lam => Code::Lam,
                    Tag::Pi => Code::Pi,
                    _ => Code::RecTy,
                };
                if kind == Code::Lam {
                    of_type = self.type_at(ask.v, place);
                    if let Some(&known) = self.terms.read_typed.get(&(v, of_type)) {
                        return Some(known);
                    }
                }
                if code {
                    self.met.wants.deep_code = true;
                    return self.unread(ask, place, work);
                }
                let (head, its) = self.code(kind, (v, of_type), ask, last);
                if kind == Code::Lam && self.code_plan(kind, v).parts.iter().any(|it| !it.plain) {
                    self.terms.left_by.insert(v, last);
                }
                (is, parts, typed) = (Some(head), its, kind == Code::Lam);
                parts.extend(typed.then(|| ask.its_type(of_type)));
            }
            _ => {
                let is_a_type = matches!(v.tag(), Tag::Pi | Tag::Data | Tag::Imm | Tag::Dim)
                    || matches!(
                        self.tc.m.kind(v),
                        Kind::Ext | Kind::RecTy | Kind::Sub | Kind::V | Kind::HComType
                    );
                typed = !(v.neutral() && v.tag() != Tag::Pi || is_a_type);
                let ty = match typed {
                    true => self.type_at(ask.v, place),
                    false => Val::NONE,
                };
                of_type = ty;
                let m = &mut *self.tc.m;
                let text = if let Some(Kind::RecordPart | Kind::DataPart) = m.kind_of(v) {
                    // A former that lacks arguments is known by those that it has.
                    let (former, args) = (m.constant_node(v), m.function(v).1);
                    let places = Vec::from_iter((0..args.len() as u32).map(|x| m.out().var(x)));
                    parts = arguments(v, args);
                    m.out().app(former, &places)
                } else if let Some((text, vars)) = self.written_out(v, ty) {
                    parts.extend(vars.into_iter().map(|x| ask.told(x)));
                    text
                } else {
                    return self.unread(ask, place, work);
                };
                parts.extend(typed.then(|| ask.its_type(ty)));
                is = Some(Head::Unknown(text));
            }
        }
        let is = is.map_or(Is::Applied, Is::Head);
        let typed = typed.then_some(of_type);
        let begun = Begun::new((ask.v, is), parts.len(), [v, shown], typed);
        if parts.is_empty() {
            return Some(self.finish(&begun, &[]));
        }
        work.push(Work::Make(begun));
        work.extend(parts.into_iter().rev().map(Work::Read));
        None
    }

    /// η for paths: `p` for `λ i. p i`, where `p` is stuck, does not name `i` and has the type of the place.
    fn path_applied(&mut self, path: Val, f: Val, place: Place) -> Option<Val> {
        let m = &mut *self.tc.m;
        let i = Val::dim(m.fresh(path.flags()));
        let at = m.app(f, i);
        let at = m.open(at);
        let View::ExtApp(p, dims) = m.view(at) else {
            return None;
        };
        (p.stuck() && dims.len() == 1 && dims.get(0) == i && !m.atoms_in(p).contains(&i))
            .then_some(())?;
        // Its own type may have other faces.
        let (own, wanted) = (m.type_of(p), self.type_at(path, place));
        self.one_type(own, wanted).then_some(p)
    }

    /// It holds no blank, and nothing that only an operation of the cube can use.
    fn is_plain_code(&self, closure: Val) -> bool {
        let m = &*self.tc.m;
        let cube = |x| {
            matches!(
                m.kind_of(x),
                Some(Kind::Native | Kind::Delay | Kind::Line | Kind::DimClo)
            )
        };
        !(m.terms.rooted(m.text_in(closure)) || m.parts(closure).iter().any(cube))
    }

    /// It has all its arguments.
    fn is_whole(&mut self, v: Val) -> bool {
        let ty = self.tc.m.type_of(v);
        self.force(ty).tag() != Tag::Pi
    }

    fn unread(&mut self, ask: Ask, place: Place, work: &mut Vec<Work>) -> Option<N> {
        let known = self.tc.as_known(ask.v);
        let ty = self.type_at(ask.v, place);
        // (a lemma's own values are read on where its keys are chosen and fitted)
        self.met.wants.far |= ask.most != Some(IN_CODE[0]) && !self.tc.names_a_rigid(ask.v);
        let is = Is::Head(Head::Unread(known));
        work.push(Work::Make(Begun::new(
            (ask.v, is),
            1,
            [known; 2],
            Some(Val::NONE),
        )));
        work.push(Work::Read(ask.its_type(ty)));
        None
    }

    fn code(
        &mut self,
        kind: Code,
        (closure, ty): (Val, Val),
        ask: Ask,
        last: Val,
    ) -> (Head, Vec<Ask>) {
        let (plan, at) = (self.code_plan(kind, closure), self.tc.m.scope_of(closure));
        let terms = self.tc.m.terms;
        let written = |t| {
            matches!(
                terms.node(t),
                Node::Pi(..) | Node::RecTy(..) | Node::Ext(..)
            )
        };
        let part = |it: &Part| Ask {
            codes: ask.codes + u8::from(kind != Code::Cases && !written(it.text)),
            quick: ask.quick || !it.plain,
            ..ask.part(
                self.tc.m.later_in(at, it.text),
                Place::Left((closure, ty), last, it.text),
            )
        };
        (
            Head::Code(kind, plan.skeleton),
            plan.parts.iter().map(part).collect(),
        )
    }

    /// Cases are read as a function of the indices and the subject, at the sort of the match.
    fn begin_cases(&mut self, ask: Ask, sort: u32, work: &mut Vec<Work>) -> Option<N> {
        let v = ask.v;
        if let Some(&known) = self.terms.cases.get(&(v, sort)) {
            return Some(known);
        }
        let m = &mut *self.tc.m;
        let (head, parts, val) = if m.kind(v) == Kind::Cases && !m.terms.rooted(m.text_in(v)) {
            let Place::Is(last) = ask.place else {
                unreachable!("cases")
            };
            let written = m.terms.cases(m.text_in(v)).map(|it| it.0);
            let val = match written == Some(sort) {
                true => v,
                false => m.elim_part(v, Some(sort)),
            };
            let (head, parts) = self.code(Code::Cases, (v, Val::NONE), ask, last);
            (self.at_sort(head, sort), parts, val)
        } else {
            // An eliminator whose arguments are values: each is a part.
            let part = m.elim_part(v, Some(sort));
            let (ls, args) = (m.levels_at(part), m.parts(part).from(2));
            let e = m.elim_node(DataId(m.aux(part)), sort, ls);
            let vars = Vec::from_iter((0..args.len() as u32).map(|x| m.out().var(x)));
            let each = |(x, k)| ask.part(x, Place::Argument(part, k));
            let head = Head::Code(Code::Cases, self.tc.app(e, &vars));
            (head, args.iter().zip(0..).map(each).collect(), part)
        };
        let is = Is::Cases(head, sort);
        work.push(Work::Make(Begun::new((v, is), parts.len(), [val; 2], None)));
        work.extend(parts.into_iter().rev().map(Work::Read));
        None
    }

    /// The first term of its type, if that type ends in an empty one, so that all its elements convert.
    fn the_proof(&mut self, n: N) -> N {
        use Head::*;
        let may = matches!(
            self.head(n),
            Var(..) | Const(..) | App | Proj(_) | Elim(_) | Rec(_)
        );
        let may = (may || matches!(self.head(n), Code(super::terms::Code::Lam, _)))
            && !self.node(n).holes;
        let Some(ty) = may.then(|| self.type_of(n).some()).flatten() else {
            return n;
        };
        if !self.has_one_proof(ty) {
            return n;
        }
        let ty = self.read(ty, Val::NONE);
        let (own, its) = (self.needs(n), self.needs(ty));
        if let Some(&first) = self.terms.proofs.get(&ty) {
            return first;
        } else if self.proofs.both(its, own) == its {
            self.terms.proofs.insert(ty, n);
            self.terms.proofs.insert(n, n);
        }
        n
    }

    /// It ends in an empty type.
    pub fn has_one_proof(&mut self, ty: Val) -> bool {
        let look = |s: &mut Self| s.ends_in_nothing(ty, s.cx.depth, 12);
        self.at_a_look(BY_USE, look) == Some(true)
    }

    fn ends_in_nothing(&mut self, ty: Val, depth: u32, left: u32) -> bool {
        self.probe();
        let ty = self.force(ty);
        let m = &mut *self.tc.m;
        let parts = match m.view(ty) {
            View::Data(..) => return m.is_an_empty_type(ty),
            _ if left == 0 => return false,
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let x = m.variable(depth, dom).1;
                vec![m.pi_cod(ty, x)]
            }
            View::Record(..) | View::RecTy(..) => {
                let whole = m.var(depth as usize, ty);
                Vec::from_iter((0..m.tele(ty, FIELDS).len()).map(|k| m.field_type(ty, whole, k)))
            }
            _ => return false,
        };
        (parts.into_iter()).all(|it| self.ends_in_nothing(it, depth + 1, left - 1))
    }

    fn finish(&mut self, it: &Begun, parts: &[N]) -> N {
        let mut parts = std::borrow::Cow::from(parts);
        if self.how.means.one_proof && !matches!(it.is, Is::Part | Is::Head(Head::Proj(_))) {
            let from = usize::from(matches!(it.is, Is::Applied | Is::Head(Head::Elim(_))));
            for part in &mut parts.to_mut()[from..] {
                *part = self.the_proof(*part);
            }
        }
        let (parts, [v, shown]) = (&*parts, it.forms);
        let n = match it.is {
            Is::Part => parts[0],
            Is::Applied => {
                let (front, all) = (usize::from(self.tc.m.has_lenv(v)), self.tc.m.parts(v));
                let (mut f, n) = (parts[0], parts.len() - 1);
                for (k, &x) in (1..).zip(&parts[1..]) {
                    let args = all.from(1).to(k).iter();
                    let forms = match k == n {
                        true => [v, shown],
                        false if front == 1 => [self.tc.m.like(v, all.to(1 + k).iter()); 2],
                        false => [self.tc.m.mk_frame(Kind::App, 0, all.get(0), args); 2],
                    };
                    let had = self.terms.counted;
                    f = self.node_of(Head::App, &[f, x], forms, Val::NONE);
                    if k < n {
                        self.terms.counted = had;
                    }
                }
                f
            }
            Is::Head(Head::Suc) if let Some(k) = self.numeral(parts[0]) => {
                self.numeral_term(&(k + &Int::ONE))
            }
            Is::Head(Head::Rec(_)) if let Some(whole) = self.all_fields_of(v, parts) => whole,
            Is::Head(head) | Is::Cases(head, _) => self.node_of(head, parts, [v, shown], Val::NONE),
        };
        self.came_of(n, shown);
        let unread = self.terms.unread.get(&v).copied();
        match (&it.is, it.typed) {
            (Is::Head(Head::Unread(_)), _) => {
                if self.terms.unread.insert(v, n) != Some(n) {
                    self.terms.left.push(n);
                }
            }
            (Is::Part, _) => {}
            (Is::Cases(_, sort), _) => _ = self.terms.cases.insert((it.of, *sort), n),
            (_, Some(ty)) => {
                let built = matches!(it.is, Is::Head(Head::Con(_) | Head::Rec(_)));
                let key = if built { self.force(ty) } else { ty };
                self.terms.read_typed.insert((v, key), n);
                if v.tag() == Tag::Lam && self.node(n).holes {
                    self.terms.functions[1] = true;
                    self.met.wants.long_functions = self.terms.functions[0];
                }
                if let Some(call) = self.terms.left_by.remove(&v) {
                    self.terms.closures.entry(n).or_default().push((v, call));
                }
                // (a value that names no variable of a lemma may stand outside it, where its type names none)
                let outside = self.node(n).holes && !self.tc.names_a_rigid(v);
                if ty != Val::NONE && v.tag() != Tag::Con0 && !outside {
                    self.terms.type_met.entry(v).or_insert(ty);
                }
            }
            (_, None) => {
                self.terms.read.insert(v, n);
                self.terms.read.insert(it.of, n);
            }
        }
        let alike = |&u: &N| u != n && (it.typed.is_none() || self.kids(u).last() == parts.last());
        if let Some(unread) = unread.filter(alike) {
            self.note_twins(unread, n);
        }
        n
    }

    /// If the record's fields are the projections of one term of its type: that term.
    fn all_fields_of(&mut self, record: Val, parts: &[N]) -> Option<N> {
        let View::Rec(labels, _) = self.view(record) else {
            return None;
        };
        let (&ty, fields) = parts.split_last()?;
        let whole = *self.kids(*fields.first()?).first()?;
        let its = |(&x, &label)| self.head(x) == Head::Proj(label) && self.kid(x, 0) == whole;
        (fields.iter().zip(self.tc.m.terms.labels(labels)).all(its)).then_some(())?;
        let own = self.type_of(whole).some()?;
        (self.read(own, Val::NONE) == ty).then_some(whole)
    }

    /// The value as a text over its variables, of which the first is the innermost.
    fn written_out(&mut self, v: Val, ty: Val) -> Option<(antt_values::Tm, Vec<Val>)> {
        (self.written_over(v, ty, false)).or_else(|| self.written_over(v, ty, true))
    }

    /// `types`: over the variables in their types too, since the end of a path is read off its type.
    fn written_over(
        &mut self,
        v: Val,
        ty: Val,
        types: bool,
    ) -> Option<(antt_values::Tm, Vec<Val>)> {
        let (mut todo, mut seen, mut vars) = (vec![v], Set::default(), Vec::new());
        while let Some(x) = todo.pop() {
            if x.flags() & OPEN == 0 || !seen.insert(x) {
                continue;
            }
            self.toil(1);
            match x.tag() {
                Tag::Var => {
                    vars.push(x);
                    todo.extend(types.then(|| self.tc.m.part(x, 0)));
                }
                _ => todo.extend(self.tc.m.parts(x).iter().rev()),
            }
        }
        let m = &mut *self.tc.m;
        if v.flags() & ATOMS != 0 {
            vars.extend(m.atoms_in(v));
        }
        let (n, stamp) = (vars.len() as u32, m.stamp());
        let own = Ren::own(Cx::empty(self.cx.env.lv));
        let mut r = Ren {
            src: self.cx.depth,
            dst: n,
            calls: true,
            stamp,
            ..own
        };
        (vars.iter().zip(0..)).for_each(|(&x, k)| _ = m.send(&mut r, x, n - 1 - k));
        let text = m.read_at(&r, v, ty, self.cx.depth).ok()?;
        // A variable that the reading has dropped is no part. The others go in the order of the text, which equal values share.
        let (mut todo, mut seen, mut used) = (vec![(text, 0)], Set::default(), Vec::new());
        let mut place = vec![u32::MAX; vars.len()];
        let mut meet = |x: u32| {
            if place[x as usize] == u32::MAX {
                place[x as usize] = used.len() as u32;
                used.push(x);
            }
        };
        while let Some((t, d)) = todo.pop() {
            if m.terms.loose(t) > d && seen.insert((t, d)) {
                m.terms.var(t).into_iter().for_each(|x| meet(x - d));
                todo.extend(m.terms.kids(t).map(|(it, k)| (it, d + k)));
            }
        }
        m.terms.all_free(text).into_iter().for_each(meet);
        let text = m.substitute(text, &|m, x| m.out().var(place[x as usize]));
        let vars = Vec::from_iter(used.iter().map(|&x| vars[x as usize]));
        self.toil(seen.len() as u64);
        Some((self.tc.unnamed(text), vars))
    }
}

/// The value as a term of the context, if it has one there.
pub fn quoted(m: &mut Machine, cx: Cx, v: Val, ty: Val) -> Option<Tm> {
    let t = m.read_at(&Ren::own(cx), v, ty, cx.depth).ok()?;
    let t = m.as_computed(t);
    Some(m.zonk(cx, t))
}
