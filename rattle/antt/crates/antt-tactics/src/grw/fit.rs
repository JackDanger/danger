// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An entry at a place or a statement: what its arguments are, held to their types before anything is computed with them.

use super::laws::{Kind, Law, Link, Relations, stages, written_binder};
use crate::matcher::{Binds, HeldBack, LooksUp};
use crate::tc::Tc;
use crate::written::{How, Written};
use antt_values::{At, Binder, Cx, Level, Map, Name, Set, Tm, Val, View};

/// How many choices of levels that stand under binders are tried.
const GUESSES: usize = 4;

/// What lasts for a call.
pub struct Call<'l> {
    pub laws: &'l [Law],
    relations: &'l Relations,
    written: Written,
    typed: Map<Val, Val>,
    /// its `wanted` is raised if a fit at the recursive call that a fired clause has left was refused
    pub fired: HeldBack,
    /// an instance was looked up in vain
    pub missed: bool,
}

/// An instance of a listed law: its head with levels chosen, and a value for each argument.
pub struct Instance {
    pub law: usize,
    pub head: Tm,
    ty: Val,
    pub values: Vec<Val>,
    pub types: Vec<Val>,
    pub end: Val,
    /// The premises that are to be proved. Each has for its value a variable of `inner`, which `end` may name where that computes away.
    pub open: Vec<usize>,
    inner: Cx,
    /// the instances that were looked up
    looked_up: Vec<usize>,
}

/// Why an entry that fits in shape does not apply.
pub enum Unfit {
    NotShown(usize),
    OfAnotherType(usize),
    /// a level is not found, or it states something else than is wanted
    Untold,
}

/// A premise that is to be proved by rewriting one of its sides, under the binders that have been entered.
pub struct Wanted<'w> {
    pub of: &'w Instance,
    pub premise: usize,
    /// the argument that is its other side
    pub far: usize,
    pub bound: &'w [Val],
    pub names: &'w [Name],
    /// the premise with the old side at both ends
    pub statement: Val,
}

/// A part of a goal that a rule or congruence may rewrite.
pub struct Site<'w> {
    pub cx: Cx,
    pub old: Val,
    pub ty: Val,
    /// it is the right side of what is wanted
    pub back: bool,
    pub wanted: Wanted<'w>,
}

/// A rewriting of one part: the new part, and the proof that relates it to the old one.
#[derive(Clone, Copy)]
pub struct Step {
    pub new: Val,
    pub proof: Tm,
    pub states: Val,
}

/// An entry with terms for its arguments.
pub type Applied = (Instance, Vec<Tm>);

/// Whether what is open in the value stands bare, applied, or under constructors and records. For any other value the call waits.
fn is_open_in_sight(tc: &mut Tc, v: Val) -> bool {
    let (mut todo, mut seen) = (vec![v], Set::default());
    while let Some(v) = todo.pop() {
        if !v.meta() || !seen.insert(v) {
            continue;
        }
        let v = tc.m.force(v);
        match tc.m.view(v) {
            View::Con(_, parts) | View::Rec(_, parts) => todo.extend(parts.iter()),
            View::Blank(..) => {}
            View::App(f, _) if matches!(tc.m.view(f), View::Blank(..)) => {}
            _ if tc.m.first_open(v).is_some() => return false,
            _ => {}
        }
    }
    true
}

/// Whether `v` has the type, and what is open in it is in sight. For what a step has built; what a match proposes goes through `holds`.
pub fn is_of(tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> bool {
    is_open_in_sight(tc, v) && tc.is_of(cx, v, ty)
}

fn abstracted(tc: &mut Tc, names: &[Name], body: Tm) -> Tm {
    (names.iter().rev()).fold(body, |t, &x| tc.m.out().lam(x, Binder::Term, t))
}

/// What a function type ends in at these arguments.
fn beneath(tc: &mut Tc, ty: Val, bound: &[Val]) -> Option<Val> {
    let next = |ty, &x| tc.term_pi(ty).map(|it| tc.m.pi_cod(it.1, x));
    bound.iter().try_fold(ty, next)
}

impl Instance {
    fn of(law: usize, head: Tm, ty: Val, cx: Cx) -> Instance {
        Instance {
            law,
            head,
            ty,
            values: Vec::new(),
            types: Vec::new(),
            end: ty,
            open: Vec::new(),
            inner: cx,
            looked_up: Vec::new(),
        }
    }

    fn leaves(&mut self, tc: &mut Tc, k: usize, dom: Val) -> Val {
        let (inner, proof) = tc.m.assume(self.inner, dom);
        self.open.push(k);
        self.inner = inner;
        proof
    }

    fn takes(&mut self, tc: &mut Tc, (dom, pi): (Val, Val), v: Val) {
        self.values.push(v);
        self.types.push(dom);
        self.end = tc.m.pi_cod(pi, v);
    }

    /// With each value written as it stands.
    pub fn applied(self, tc: &mut Tc, cx: Cx) -> Applied {
        let both = self.values.iter().zip(&self.types);
        let args = both.map(|(&v, &ty)| tc.m.quote_at(cx, v, ty)).collect();
        (self, args)
    }
}

/// What is known of an entry's arguments and levels while they are sought.
#[derive(Clone)]
pub struct Notes<'l> {
    law: &'l Law,
    b: Binds,
    /// how many notes have had their types read
    read: usize,
    guesses: Vec<(u32, Level)>,
}

impl<'l> Notes<'l> {
    pub fn of(law: &'l Law) -> Self {
        Notes {
            law,
            b: Binds::default(),
            read: 0,
            guesses: Vec::new(),
        }
    }

    pub fn value(&self, k: usize) -> Option<Val> {
        self.b.of(self.law.vars[k].key)
    }

    pub fn forget(&mut self, k: usize) {
        let had = self.b.terms.len();
        self.b.terms.retain(|it| it.0 != self.law.vars[k].key);
        self.read -= had - self.b.terms.len();
    }

    pub fn note(&mut self, k: usize, v: Val) {
        self.b.terms.push((self.law.vars[k].key, v));
    }

    /// The links of which just one end is noted, each with whether that is the right one. Until a part is rewritten, its other end is the same.
    pub fn parts(&mut self) -> Vec<(Link, bool)> {
        let part = |&link: &Link| {
            let [left, right] = link.ends.map(|k| self.value(k).is_some());
            (left != right).then_some((link, right))
        };
        let parts = Vec::from_iter(self.law.links.iter().filter_map(part));
        for (link, back) in &parts {
            let [near, far] = link.ends_from(*back);
            if let (Some(v), None) = (self.value(near), self.value(far)) {
                self.note(far, v);
            }
        }
        parts
    }

    /// Whether an argument has no note that is neither among these nor an instance.
    pub fn lack_more_than(&self, these: &[usize]) -> bool {
        let aside = |k| these.contains(&k) || self.law.is_an_instance(k);
        (0..self.law.vars.len()).any(|k| !aside(k) && self.value(k).is_none())
    }

    /// Each argument and level is found, but for premises that are to be proved and the ends of links.
    fn is_whole(&self) -> bool {
        let linked = |k| self.law.links.iter().any(|it| it.ends.contains(&k));
        let found = |k| self.law.is_proved(k) || linked(k) || self.value(k).is_some();
        (0..self.law.vars.len()).all(found) && self.b.has_each_of(&self.law.function.levels)
    }

    /// What pairs tell, if all of them fit; then those of them that have binders unread.
    fn reads(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        mut pairs: Vec<(Val, Val)>,
        types: bool,
    ) -> Option<Vec<(Val, Val)>> {
        let (mut more, mut fit) = (self.b.clone(), true);
        more.in_a_type = types;
        pairs.retain(|&pair| {
            more.unread = false;
            fit = fit && tc.instance(cx, self.law.pattern(), pair, &mut more);
            more.unread
        });
        (more.in_a_type, more.unread) = (false, self.b.unread);
        fit.then(|| self.b = more).map(|()| pairs)
    }

    /// The type of the next note against its argument's, if the value tells one. None: all have been read.
    fn next_type_fits(&mut self, tc: &mut Tc, cx: Cx) -> Option<bool> {
        let &(key, v) = self.b.terms.get(self.read)?;
        self.read += 1;
        let var = self.law.vars.iter().find(|it| it.key == key)?;
        let its = tc.type_in(cx, v);
        Some(its.is_none_or(|its| self.reads(tc, cx, vec![(var.ty, its)], true).is_some()))
    }

    fn by_types(&mut self, tc: &mut Tc, cx: Cx) {
        while !self.is_whole() && self.next_type_fits(tc, cx).is_some() {}
    }

    /// What stands before the sides, at each unfolding at which both apply one relation; then what shows under binders there, of which the
    /// levels are guesses. None if it differs.
    fn by_what_is_wanted(&mut self, tc: &mut Tc, cx: Cx, wanted: Val) -> Option<()> {
        let (own, mut unread) = (stages(tc, self.law.end.whole), Vec::new());
        for there in stages(tc, wanted) {
            for here in own.iter().filter(|it| it.is_like(&there)) {
                if self.is_whole() {
                    return Some(());
                }
                let pairs = here.beside(tc, &there);
                match self.reads(tc, cx, pairs, false) {
                    Some(more) => unread.extend(more),
                    None => (here.head != there.head).then_some(())?,
                }
                self.by_types(tc, cx);
            }
        }
        for pair in unread {
            if self.is_whole() {
                break;
            }
            let (terms, levels, misfit) = tc.beneath(cx, self.law.pattern(), pair, &self.b);
            if !misfit {
                self.b.terms.extend(terms);
                self.guesses.extend(levels);
                self.by_types(tc, cx);
            }
        }
        Some(())
    }

    /// The levels that are noted, or that joins show; and whether these are all.
    pub fn levels(&self, tc: &mut Tc, cx: Cx) -> (Vec<(u32, Level)>, bool) {
        let function = &self.law.function;
        let known = match self.b.has_each_of(&function.levels) {
            true => self.b.levels.clone(),
            false => (self.b).levels_at_last(tc, cx, function.ty, &function.levels, &[]),
        };
        let all = (function.levels.iter()).all(|p| known.iter().any(|it| it.0 == *p));
        (known, all)
    }

    /// The choices for the levels that are open, the first guesses first.
    fn choices(&self, known: &[(u32, Level)]) -> Vec<Vec<(u32, Level)>> {
        let mut all = vec![known.to_vec()];
        let open = |p: &&u32| known.iter().all(|it| it.0 != **p);
        for &p in self.law.function.levels.iter().filter(open) {
            let mut once = Vec::new();
            for &it in self.guesses.iter().filter(|it| it.0 == p) {
                once.extend((!once.contains(&it)).then_some(it));
            }
            let with =
                |had: &Vec<_>| Vec::from_iter(once.iter().map(|&it| [had, &[it][..]].concat()));
            all = all.iter().flat_map(with).take(GUESSES).collect();
        }
        all
    }
}

impl<'l> Call<'l> {
    pub fn new(laws: &'l [Law], relations: &'l Relations) -> Self {
        Call {
            laws,
            relations,
            written: Written::default(),
            typed: Map::default(),
            fired: HeldBack::default(),
            missed: false,
        }
    }

    /// In normal form, with calls folded.
    pub fn write(&mut self, tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> Tm {
        self.written.of(tc, cx, (v, ty), How::Folded)
    }

    /// As [`is_of`], for what a match proposes: the parts of a value that has been held need no second check.
    fn holds(&mut self, tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> bool {
        is_open_in_sight(tc, v) && tc.held_in_turn(cx, (v, ty), &mut self.typed, true)
    }

    /// The first reading of pairs of a pattern and a value, and of the types of what it finds.
    fn fits(&self, tc: &mut Tc, cx: Cx, law: &'l Law, pairs: &[(Val, Val)]) -> Option<Notes<'l>> {
        let (mut notes, fired) = (Notes::of(law), Some(&self.fired));
        let looks = LooksUp {
            fired,
            ..LooksUp::default()
        };
        for &pair in pairs {
            (looks.instance(tc, cx, law.pattern(), pair, &mut notes.b)).then_some(())?;
        }
        while let Some(fits) = notes.next_type_fits(tc, cx) {
            fits.then_some(())?;
        }
        Some(notes)
    }

    /// A side of a rule or congruence at a place.
    pub fn fits_at(&self, tc: &mut Tc, law: &'l Law, right: bool, at: &Site) -> Option<Notes<'l>> {
        let side = law.end.sides[usize::from(right)];
        self.fits(tc, at.cx, law, &[(side, at.old)])
    }

    /// A transitivity or reflexivity at a statement. A law that is stated of a field of its instance may fit side by side.
    pub fn fits_all_of(&self, tc: &mut Tc, cx: Cx, law: &'l Law, goal: Val) -> Option<Notes<'l>> {
        let whole = self.fits(tc, cx, law, &[(law.end.whole, goal)]);
        if whole.is_some() || !law.is_of_its_instance() {
            return whole;
        }
        let ([a, b], [x, y]) = (law.end.sides, self.relations.read(tc, goal)?.sides);
        self.fits(tc, cx, law, &[(a, x), (b, y)])
    }

    /// Goes on to what the side at the place has not shown at first. None: the entry states something else than is wanted there. `read` is
    /// raised if the answer turns on that.
    pub fn seek(
        &self,
        tc: &mut Tc,
        (notes, right): (&mut Notes, bool),
        at: &Site,
        read: &mut bool,
    ) -> Option<()> {
        let (cx, law) = (at.cx, notes.law);
        notes.by_types(tc, cx);
        if !notes.is_whole() {
            *read = true;
            notes.by_what_is_wanted(tc, cx, at.wanted.statement)?;
        }
        let side = (law.end.sides[usize::from(right)], at.old);
        if !notes.is_whole() && tc.read_on_late(cx, law.pattern(), side, &mut notes.b) {
            notes.by_types(tc, cx);
        }
        Some(())
    }

    /// The entry at what the notes hold. `at`: the place, and whether the entry's right side stands there. A guessed level has to make the
    /// entry state what is wanted there; with no place, no guess serves.
    pub fn settled(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (law, mut notes): (usize, Notes),
        at: Option<(&Site, bool)>,
    ) -> Result<Instance, Unfit> {
        notes.by_types(tc, cx);
        let values = Vec::from_iter((0..notes.law.vars.len()).map(|k| notes.value(k)));
        let (levels, all) = notes.levels(tc, cx);
        if all {
            return self.held(tc, cx, law, &levels, &values);
        }
        let serves = |levels: Vec<_>| {
            let instance = self.held(tc, cx, law, &levels, &values).ok()?;
            self.states_what_is_wanted(tc, &instance, at?)
                .map(|()| instance)
        };
        let mut choices = notes.choices(&levels).into_iter();
        choices.find_map(serves).ok_or(Unfit::Untold)
    }

    /// In their order, each value is held to its type, and each instance that is not found is looked up.
    fn held(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        law: usize,
        levels: &[(u32, Level)],
        found: &[Option<Val>],
    ) -> Result<Instance, Unfit> {
        let it = &self.laws[law];
        let level = |p: &u32| levels.iter().find(|it| it.0 == *p).expect("a level").1;
        let own = Vec::from_iter(it.function.levels.iter().map(level));
        let head = tc.lemma_term(&it.lemma, cx.depth, &own);
        let ty = match own.is_empty() {
            true => it.function.ty,
            false => tc.type_of_lemma(cx, head).ok_or(Unfit::Untold)?,
        };
        let mut instance = Instance::of(law, head, ty, cx);
        for (k, &found) in found.iter().enumerate() {
            let (dom, pi) = self.next(tc, cx, &instance).ok_or(Unfit::Untold)?;
            let value = match found {
                Some(v) if self.holds(tc, cx, v, dom) => v,
                Some(_) => return Err(Unfit::OfAnotherType(k)),
                None if it.is_proved(k) => instance.leaves(tc, k, dom),
                None if it.is_an_instance(k) => {
                    instance.looked_up.push(k);
                    self.look_up(tc, cx, dom).ok_or(Unfit::NotShown(k))?
                }
                None => return Err(Unfit::NotShown(k)),
            };
            instance.takes(tc, (dom, pi), value);
        }
        Ok(instance)
    }

    fn look_up(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
        let found = tc.look_up(cx, ty);
        self.missed |= found.is_none();
        found
    }

    /// The type of the next argument, and the function type.
    fn next(&mut self, tc: &mut Tc, cx: Cx, instance: &Instance) -> Option<(Val, Val)> {
        let (dom, pi) = tc.term_pi(instance.end)?;
        Some((self.freed(tc, cx, instance, (dom, Val::NONE))?, pi))
    }

    /// The value, or one that converts with it, that names no premise which is to be proved.
    fn freed(&mut self, tc: &mut Tc, cx: Cx, instance: &Instance, it: (Val, Val)) -> Option<Val> {
        if !(self.laws[instance.law].names_a_premise && self.written.may_name(tc, it.0, cx.depth)) {
            return Some(it.0);
        }
        let (tm, inner) = (
            self.written.of(tc, instance.inner, it, How::From(0)),
            instance.inner,
        );
        let t = tc.m.strengthen(At { tm, cx: inner }, cx.depth)?;
        Some(tc.m.eval_in(cx.env, t))
    }

    /// A side as the conclusion writes it.
    pub fn side(&self, tc: &mut Tc, instance: &Instance, right: bool) -> Option<Val> {
        Some(self.relations.read(tc, instance.end)?.sides[usize::from(right)])
    }

    /// Whether the value is what stands at the place.
    pub fn stands_at(&mut self, tc: &mut Tc, v: Val, at: &Site) -> bool {
        self.holds(tc, at.cx, v, at.ty) && tc.m.conv(at.cx.depth as usize, at.ty, v, at.old)
    }

    /// Whether this side stands at the place, the other has the place's type, and the relation says of the wanted sides what is wanted.
    fn states_what_is_wanted(
        &mut self,
        tc: &mut Tc,
        instance: &Instance,
        (at, right): (&Site, bool),
    ) -> Option<()> {
        let (cx, depth) = (at.cx, at.cx.depth as usize);
        let end = self.relations.read(tc, instance.end)?;
        let wanted = self.relations.read(tc, at.wanted.statement)?;
        let mut freed = |tc: &mut Tc, v| self.freed(tc, cx, instance, (v, Val::NONE));
        let [near, far] = [right, !right].map(|it| freed(tc, end.sides[usize::from(it)]));
        let relation = end.relation(tc, cx).and_then(|it| freed(tc, it))?;
        let [of, its] = [relation, wanted.relation(tc, cx)?].map(|it| tc.type_in(cx, it));
        let typed = self.stands_at(tc, near?, at)
            && self.holds(tc, cx, far?, at.ty)
            && tc.m.conv_ty(depth, of?, its?);
        let states = typed.then(|| tc.m.apps(relation, wanted.sides))?;
        tc.m.conv_ty(depth, states, wanted.whole).then_some(())
    }

    /// The entry in `cx`, once a part of it has taken this step. The premise `left` stays to be proved, and a reflexivity proves each other one.
    pub fn completed(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        (part, step): (&Site, Step),
        left: Option<usize>,
    ) -> Option<Applied> {
        let (inner, by, was, names) = (part.cx, &part.wanted, part.wanted.of, part.wanted.names);
        let (mut instance, mut args) = (Instance::of(was.law, was.head, was.ty, cx), Vec::new());
        for (k, &had) in was.values.iter().enumerate() {
            let (dom, pi) = self.next(tc, cx, &instance)?;
            let (term, value) = if k == by.far {
                let ty = beneath(tc, dom, by.bound)?;
                (ty == part.ty || is_of(tc, inner, step.new, ty)).then_some(())?;
                let body = tc.m.quote_at(inner, step.new, ty);
                let term = abstracted(tc, names, body);
                match names.is_empty() {
                    true => (term, step.new),
                    false => (term, tc.m.eval_in(cx.env, term)),
                }
            } else if k == by.premise {
                let ty = beneath(tc, dom, by.bound)?;
                (tc.m.conv_ty(inner.depth as usize, ty, step.states)).then_some(())?;
                (
                    abstracted(tc, names, step.proof),
                    instance.leaves(tc, k, dom),
                )
            } else if left == Some(k) {
                (Tm::default(), instance.leaves(tc, k, dom))
            } else if was.open.contains(&k) {
                (self.reflexivity(tc, cx, dom)?, instance.leaves(tc, k, dom))
            } else {
                let value = match dom == was.types[k] {
                    true => had,
                    false if was.looked_up.contains(&k) => self.look_up(tc, cx, dom)?,
                    false => Some(had).filter(|&v| self.holds(tc, cx, v, dom))?,
                };
                (tc.m.quote_at(cx, value, dom), value)
            };
            args.push(term);
            instance.takes(tc, (dom, pi), value);
        }
        if self.laws[instance.law].names_a_premise {
            for &k in instance.open.iter().filter(|&&k| left != Some(k)) {
                instance.values[k] = tc.m.later_in(cx.env, args[k]);
            }
            instance.end = beneath(tc, instance.ty, &instance.values)?;
        }
        Some((instance, args))
    }

    /// A proof by the first listed reflexivity that serves, under the binders of the type.
    pub fn reflexivity(&mut self, tc: &mut Tc, mut cx: Cx, mut ty: Val) -> Option<Tm> {
        let mut names = Vec::new();
        while let Some((name, dom, pi)) = written_binder(tc, ty) {
            let (inner, x) = tc.m.assume(cx, dom);
            (cx, ty) = (inner, tc.m.pi_cod(pi, x));
            names.push(name);
        }
        let laws = self.laws.iter().enumerate();
        let instance =
            (laws.filter(|it| it.1.kind == Kind::Reflexivity)).find_map(|(k, law)| {
                let notes = self.fits_all_of(tc, cx, law, ty)?;
                (!notes.lack_more_than(&[])).then_some(())?;
                let instance = self.settled(tc, cx, (k, notes), None).ok()?;
                (tc.m.conv_ty(cx.depth as usize, instance.end, ty)).then_some(instance)
            })?;
        let (instance, args) = instance.applied(tc, cx);
        let proof = tc.app(instance.head, &args);
        Some(abstracted(tc, &names, proof))
    }
}
