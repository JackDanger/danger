// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which calls a normal form leaves folded: those in a proof, a value of a type that is a proposition by its shape.
//! The answer only chooses between two prints of one value.

use super::read::{Frame, Reader, Whnf};
use antt_terms::syntax::{DataId, DefId};
use antt_text::readback::SHOWN_STEPS;
use antt_values::globals::{Con, Field};
use antt_values::{FIELDS, Machine, Node, Scope, Tag, Val, View};
use std::cell::{Cell, RefCell};

/// A proof is not computed: a call in it stays. So does the call of a lemma that a stuck eliminator takes apart.
pub(crate) struct Proofs<'a> {
    may_stay: &'a dyn Fn(DefId) -> bool,
    /// data in which no proof lies is read to its end, whatever the room
    pub(crate) all_of_data: bool,
    stayed: Cell<bool>,
    inside: Cell<bool>,
    /// the count of steps at which the question in hand is given up
    until: Cell<u64>,
    /// the steps taken in [`Self::looking`]
    steps: Cell<u64>,
    /// by a type former with its parameters, and whether a set is asked for
    answers: RefCell<crate::hash::Map<(Vec<Val>, bool), bool>>,
}

impl<'a> Proofs<'a> {
    /// For one reading. `may_stay`: whether a call of this definition may stay.
    pub(crate) fn new(may_stay: &'a dyn Fn(DefId) -> bool) -> Proofs<'a> {
        Proofs {
            may_stay,
            all_of_data: false,
            stayed: false.into(),
            inside: false.into(),
            until: 0.into(),
            steps: 0.into(),
            answers: Default::default(),
        }
    }

    pub(crate) fn a_call_has_stayed(&self) -> bool {
        self.stayed.get()
    }

    /// Of a reading that met a limit: whether that was in a proof or in looking for one, or the looking had taken over a twentieth of `max_steps`.
    pub(crate) fn broke_off_at_a_proof(&self, max_steps: u64) -> bool {
        self.inside.get() || self.steps.get() > max_steps / 20
    }

    /// Whether `v` is a proof or a point of one.
    pub(crate) fn is_one(
        &self,
        r: &mut Reader<'_, '_>,
        free: u32,
        (ty, v): (Option<Val>, Val),
    ) -> bool {
        self.begins_at(r, free, |_| ty) || self.begins_at(r, free, |r| Proofs::type_of_a_call(r, v))
    }

    pub(super) fn is_inside(&self) -> bool {
        self.inside.get()
    }

    pub(super) fn inside<T>(&self, read: impl FnOnce() -> T) -> T {
        let before = self.inside.replace(true);
        let it = read();
        self.inside.set(before);
        it
    }

    /// [`Self::inside`], for a look at what is a proof, or at which call stays.
    fn looking<'r, 'h, T>(
        &self,
        r: &mut Reader<'r, 'h>,
        look: impl FnOnce(&mut Reader<'r, 'h>) -> T,
    ) -> T {
        let before = r.steps();
        let it = self.inside(|| look(r));
        self.steps.update(|n| n + r.steps().saturating_sub(before));
        it
    }

    /// Whether a proof begins at a value of the type `ty`. `free`: the first level that no variable has.
    pub(super) fn begins_at<'r, 'h>(
        &self,
        r: &mut Reader<'r, 'h>,
        free: u32,
        ty: impl FnOnce(&mut Reader<'r, 'h>) -> Option<Val>,
    ) -> bool {
        // (the one value of a record type with no field is shorter than a call)
        let begins = |r: &mut Reader<'r, 'h>, ty| {
            let ty = r.m.force(ty);
            r.m.record_fields(ty).is_none_or(|it| !it.1.is_empty())
                && self.is_a_proposition(r, free, ty)
        };
        !self.inside.get() && self.looking(r, |r| ty(r).is_some_and(|ty| begins(r, ty)))
    }

    fn is_a_proposition(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val) -> bool {
        self.until.set(r.steps().saturating_add(SHOWN_STEPS));
        self.holds(r, free, ty, false)
    }

    /// The type of `v`, if it is a call; of a point inside a path, the path's.
    pub(super) fn type_of_a_call(r: &mut Reader<'_, '_>, v: Val) -> Option<Val> {
        let w = Some(r.force(v)).filter(|w| w.glued)?;
        let s = r.spine(w.v);
        let inside = |it: &Frame| matches!(it, &Frame::ExtApp(at) if r.m.parts(at).from(1).iter().all(|i| i.atom().is_some()));
        let last = s.frames.iter().rposition(|it| !inside(it));
        r.stuck_type_under(w.v, &s, last.map_or(0, |k| k + 1))
    }

    /// `v`, its calls opened up to one that stays. Outside a proof that is a lemma's call on which an eliminator waits, given with the number of its arguments.
    pub(super) fn opened(
        &self,
        r: &mut Reader<'_, '_>,
        free: u32,
        v: Val,
    ) -> (Whnf, Option<usize>) {
        let (inside, mut w) = (self.inside.get(), r.force(v));
        // outside a proof: the eliminators that wait once all is computed
        let mut stuck = Vec::new();
        if !inside && w.glued {
            let all = r.force_full(v);
            let s = r.spine(all.v);
            let frames = s.frames.iter().enumerate();
            stuck.extend(frames.filter_map(|(k, it)| {
                if let Frame::Elim(it) = it {
                    Some((k, *it))
                } else {
                    None
                }
            }));
            let takes_a_proof_apart = self.looking(r, |r| {
                stuck.iter().any(|&(k, _)| {
                    (r.stuck_type_under(all.v, &s, k))
                        .is_some_and(|ty| self.is_a_proposition(r, free, ty))
                })
            });
            if !takes_a_proof_apart {
                return (all, None);
            }
        }
        self.looking(r, |r| {
            while w.glued {
                let s = r.spine(w.v);
                let arguments = s.arguments();
                let waits = matches!(s.frames.get(arguments),
                    Some(&Frame::Elim(it)) if stuck.iter().any(|other| r.same_eliminator(it, other.1)));
                let proves = |r: &mut Reader<'_, '_>| {
                    let s = r.spine(w.v);
                    (r.stuck_type_under(w.v, &s, arguments)).is_some_and(|ty| self.is_a_proposition(r, free, ty))
                };
                if (inside || waits && proves(r))
                    && r.reference(s.head).is_some_and(|it| (self.may_stay)(it.0))
                {
                    self.stayed.set(true);
                    return (w, (!inside).then_some(arguments));
                }
                r.step();
                w = r.unfolding(w);
            }
            (w, None)
        })
    }

    /// Whether the closed type `ty` is made of data types, records and functions into these, none of them a proposition. No, if that takes long to tell.
    #[expect(clippy::disallowed_methods, reason = "the type holds it")]
    pub(super) fn data_holds_none(&self, r: &mut Reader<'_, '_>, ty: Val) -> bool {
        let (mut todo, mut seen) = (vec![(ty, 0, false)], crate::hash::Set::new());
        let until = r.steps().saturating_add(16 * SHOWN_STEPS);
        while let Some((ty, free, bound)) = todo.pop() {
            r.step();
            let ty = r.m.force(ty);
            let teles = match r.m.view(ty) {
                _ if ty.stuck() || r.steps() > until => return false,
                View::Data(d, sort, ..) => {
                    let natives = r.g.native_bindings();
                    let its = natives.ext_of_data(DataId(r.m.outer_id(d.0).1));
                    let cons = r.m.data(d).cons.iter().zip(0..);
                    let all = Vec::from_iter(cons.filter(|it| it.0.sort == sort).map(|it| it.1));
                    // (literals, or under no binder nothing)
                    if its.is_some_and(|it| natives.scalar(it).is_some())
                        || all.is_empty() && !bound
                    {
                        continue;
                    }
                    all
                }
                View::RecTy(..) | View::Record(..) => vec![FIELDS],
                View::Pi(..) => Vec::new(),
                _ => return false,
            };
            if former(r, ty).is_some_and(|it| !seen.insert((it, bound))) {
                continue;
            }
            if self.begins_at(r, free, |_| Some(ty)) {
                return false;
            }
            if let View::Pi(..) = r.m.view(ty) {
                let dom = r.m.pi_dom(ty);
                let dom = r.force(dom).v;
                let x = r.m.variable(free, dom).1;
                if x.tag() != Tag::Var {
                    return false;
                }
                todo.push((r.m.pi_cod(ty, x), free + 1, true));
            }
            for which in teles {
                let fields = fields_of(r, free, ty, which);
                let after = free + fields.len() as u32;
                todo.extend(fields.into_iter().map(|it| (it, after, bound)));
            }
        }
        true
    }

    /// Whether `ty` is a proposition by its shape or, with `set`, a set: a function type into one, a record type of such fields, a path with both ends
    /// given in a set, or a data type by [`Self::holds_of_data`].
    fn holds(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val, set: bool) -> bool {
        let whole = r.steps().saturating_add(SHOWN_STEPS) == self.until.get();
        r.step();
        if r.steps() > self.until.get() {
            return false;
        }
        let ty = r.m.force(ty);
        let asked = former(r, ty).map(|it| (it, set));
        if let Some(answer) = asked
            .as_ref()
            .and_then(|it| self.answers.borrow().get(it).copied())
        {
            return answer;
        }
        let answer = match r.m.view(ty) {
            View::Data(..) => self.holds_of_data(r, free, ty, set).is_some(),
            View::Pi(..) => {
                let dom = r.m.pi_dom(ty);
                let opened = r.force(dom).v;
                let x = r.m.variable(free, opened).1;
                x.tag() == Tag::Var && {
                    let cod = r.m.pi_cod(ty, x);
                    self.holds(r, free + 1, cod, set)
                }
            }
            View::Ext(n, ..) => {
                let mut told = |end| {
                    let ends = r.m.run_of(&vec![end; n as usize]);
                    r.m.on_a_face(ty, ends).is_some()
                };
                let set = set || told(Val::ZERO) && told(Val::ONE);
                let dims = r.m.run_of(&Vec::from_iter((free..free + n).map(Val::dim)));
                let family = r.m.family(ty, dims);
                self.holds(r, free + n, family, set)
            }
            View::Sub(a, ..) => self.holds(r, free, a, set),
            View::RecTy(..) | View::Record(..) => {
                let types = fields_of(r, free, ty, FIELDS);
                let after = free + types.len() as u32;
                (types.into_iter()).all(|field| self.holds(r, after, field, set))
            }
            _ => false,
        };
        // (once the steps have run out, only the no to the whole question is kept)
        if whole || r.steps() <= self.until.get() {
            self.answers
                .borrow_mut()
                .extend(asked.map(|it| (it, answer)));
        }
        answer
    }

    /// A data type with a path between any two of its values is a proposition. One with a spoke from one point to each point of every loop is a set.
    /// Else its declaration must have no paths, and its indices must lie in sets. It is then a set if
    /// the fields that are not recursive lie in sets. It is a proposition if the indices tell the constructors apart, and each such field is a proof or is determined by the
    /// indices (the criterion of Gilbert, Cockx, Sozeau and Tabareau, "Definitional proof-irrelevance without K").
    fn holds_of_data(&self, r: &mut Reader<'_, '_>, free: u32, ty: Val, set: bool) -> Option<()> {
        let View::Data(d, sort, lv, _) = r.m.view(ty) else {
            return None;
        };
        let (decl, terms) = (r.m.data(d), r.m.terms);
        let unindexed = |s: u32| decl.sorts[s as usize].indices.is_empty();
        let joins_any_two = |con: &Con| {
            let own = |it: &Field| matches!(it, Field::Rec { doms, sort: s, .. } if *s == sort && doms.is_empty());
            let end = |&[face, t]: &[_; 2]| match (terms.node(face), terms.var(t)) {
                (Node::Eq(a, b), Some(field @ (1 | 2))) => {
                    Some((terms.tag(a) + terms.tag(b), field))
                }
                _ => None,
            };
            (con.sort, con.dims) == (sort, 1)
                && unindexed(sort)
                && matches!(&con.fields[..], [x, y] if own(x) && own(y))
                && matches!(Vec::from_iter(con.boundary.iter().map(end))[..], [Some(a), Some(b)] if a.0 != b.0 && a.1 != b.1)
        };
        if decl.cons.iter().any(joins_any_two) {
            return Some(());
        }
        let given = r.m.push_all(Scope::empty(lv), r.m.params(ty).iter());
        let is_a_spoke = |r: &mut Reader<'_, '_>, con: &Con| {
            let (p, at, doms, s) = match &con.fields[..] {
                [Field::Ext(at), Field::Rec { doms, sort, .. }] => (2, *at, doms, *sort),
                [Field::Rec { doms, sort, .. }, Field::Ext(at)] => (1, *at, doms, *sort),
                _ => return false,
            };
            let point = |t| matches!(terms.node(t), Node::App(f, &[x]) if [f, x].map(|t| terms.var(t)) == [Some(3 - p), Some(p)]);
            let spoke = |a, b| point(a) && !terms.mentions(b, p, p + 1);
            let bare = |it: &Con| (it.fields.len(), it.dims, it.boundary.len());
            let circle = |r: &mut Reader<'_, '_>| {
                let at = r.m.eval_with(given, &[], at);
                let at = r.m.force(at);
                matches!(r.m.view(at), View::Data(it, ..) if matches!(&r.m.data(it).sorts[..], [one] if one.indices.is_empty()) && r.m.data(it).cons.iter().map(bare).eq([(0, 0, 0), (0, 1, 2)]))
            };
            (con.sort, s, con.dims) == (sort, sort, 1)
                && unindexed(sort)
                && doms[..] == [at]
                && terms.loose(at) == 0
                && matches!(con.boundary[..], [[_, a], [_, b]] if spoke(a, b) || spoke(b, a))
                && circle(r)
        };
        if set && decl.cons.iter().any(|con| is_a_spoke(r, con)) {
            return Some(());
        }
        let several = |s: u32| unindexed(s) && decl.cons.iter().filter(|c| c.sort == s).count() > 1;
        let several = (0..decl.sorts.len() as u32).any(several);
        (decl.cons.iter().all(|con| con.dims == 0) && (set || !several)).then_some(())?;
        // (the types of a telescope under the parameters, and its variables)
        let opened = |r: &mut Reader<'_, '_>, tele: &[antt_values::Tm]| {
            let (mut types, mut vars) = (Vec::new(), Vec::new());
            for (&t, level) in tele.iter().zip(free..) {
                types.push(r.m.eval_with(given, &vars, t));
                vars.push(r.m.var(level as usize, types[vars.len()]));
            }
            (types, vars)
        };
        for s in &decl.sorts {
            let mut types = opened(r, &s.indices).0.into_iter().zip(free..);
            types
                .all(|(ty, free)| self.holds(r, free, ty, true))
                .then_some(())?;
        }
        let mut targets: Vec<(u32, Vec<Val>)> = Vec::new();
        for (con, info) in decl.cons.iter().zip(&decl.info().cons) {
            let (types, vars) = opened(r, &info.fields);
            let target =
                Vec::from_iter(info.target.iter().map(|&t| r.m.eval_with(given, &vars, t)));
            let mut told = Vec::new();
            if !set {
                let mut others = targets.iter().filter(|(s, _)| *s == con.sort);
                let apart = |other: &(_, Vec<Val>)| {
                    r.steps() <= self.until.get()
                        && (target.iter().zip(&other.1)).any(|(a, b)| apart(r, *a, *b))
                };
                others.all(apart).then_some(())?;
                told = variables_told(r, target.clone());
            }
            let after = free + types.len() as u32;
            for (k, ty) in types
                .into_iter()
                .enumerate()
                .filter(|it| info.recs[it.0].is_none())
            {
                (told.contains(&vars[k]) || self.holds(r, after, ty, set)).then_some(())?;
            }
            targets.push((con.sort, target));
        }
        Some(())
    }
}

/// A declared type former with its parameters.
fn former(r: &mut Reader<'_, '_>, ty: Val) -> Option<Vec<Val>> {
    let (id, sort, params) = match r.m.view(ty) {
        View::Data(d, sort, ..) => (d.0, sort, r.m.params(ty)),
        View::Record(id, _, params) => (id.0, 0, params),
        _ => return None,
    };
    let former = [id, sort].map(|n| Val::nat(n.into()));
    let params = params.iter().map(|it| r.m.open(it));
    Some(Vec::from_iter(former.into_iter().chain(params)))
}

/// The types of the fields of a record, or of the constructor of that number, each over variables for those before it.
fn fields_of(r: &mut Reader<'_, '_>, free: u32, ty: Val, which: u32) -> Vec<Val> {
    let (all, mut earlier) = (r.m.tele(ty, which).len(), Vec::new());
    Vec::from_iter((0..all).map(|k| {
        let field = r.m.entry_type(ty, which, k, |_, j| earlier[j]);
        earlier.push(r.m.var(free as usize + k, field));
        field
    }))
}

/// Whether the constructors of the declaration are injective and disjoint on sight: none has a dimension.
fn has_no_paths(r: &mut Reader<'_, '_>, con: antt_values::ConId) -> bool {
    r.m.con_of(con).1.cons.iter().all(|it| it.dims == 0)
}

/// The variables that stand in `todo` under constructors alone. No call is opened, here or in [`apart`].
fn variables_told(r: &mut Reader<'_, '_>, mut todo: Vec<Val>) -> Vec<Val> {
    let mut told = Vec::new();
    while let Some(v) = todo.pop() {
        r.step();
        let v = r.force(v).v;
        match r.m.view(v) {
            View::Var(_) => told.push(v),
            View::Con(c, fields) if has_no_paths(r, c) => todo.extend(fields.iter()),
            _ => {}
        }
    }
    told
}

/// Whether `a` and `b` have two constructors, or two literals, at one place.
fn apart(r: &mut Reader<'_, '_>, a: Val, b: Val) -> bool {
    let mut todo = vec![(a, b)];
    while let Some((a, b)) = todo.pop() {
        r.step();
        let [a, b] = [a, b].map(|it| r.force(it).v);
        let con = |it: Val| Machine::is_literal(it) || matches!(it.tag(), Tag::Con | Tag::Con0);
        if Machine::is_literal(a) && Machine::is_literal(b) {
            if !r.m.same_literal(a, b) {
                return true;
            }
        } else if con(a) && con(b) {
            let (Some(x), Some(y)) = (r.m.as_con(a), r.m.as_con(b)) else {
                continue;
            };
            if has_no_paths(r, x.0) {
                if x.0 != y.0 {
                    return true;
                }
                todo.extend(x.1.iter().zip(y.1.iter()));
            }
        }
    }
    false
}
