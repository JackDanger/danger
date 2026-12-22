// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of `unfold ḡ in e` (spec §4.15), shown as the forms for which they stand.

use super::{Cx, Elab, InARecord, Reach, termmap};
use crate::elab::shows::kcx::*;
pub(crate) use crate::elab::unfold::*;
use crate::hash::Map;
use antt_terms::syntax::{DefId, Ix, LevelArgs, Name, Terms, Tm as K, TmId};
use antt_text::names::Made;

/// What a declaration's task keeps of its `unfold … in` forms. A task that has none of this refuses the form.
#[derive(Debug)]
pub(crate) struct Lifts {
    pub plans: Vec<Plan>,
}

impl Lifts {
    /// The forms that the core has put for the group.
    pub(crate) fn as_put(mut plans: Vec<Plan>) -> Lifts {
        plans.sort_by_key(|it| it.entry.0);
        Lifts { plans }
    }

    /// (`plans` is sorted by `entry`.)
    pub(crate) fn plan(&self, entry: DefId) -> Option<&Plan> {
        let at = self.plans.binary_search_by_key(&entry.0, |p| p.entry.0);
        Some(&self.plans[at.ok()?])
    }

    /// Whether a term that `roots` reach names one of the entries.
    pub(crate) fn named_in(&self, ts: &antt_terms::syntax::Terms, roots: &[TmId]) -> bool {
        let mut named = false;
        if !self.plans.is_empty() {
            ts.for_each_reachable(roots, |_, node| {
                named |= matches!(node, K::Def(d, _) if self.plan(d).is_some());
            });
        }
        named
    }
}

/// How a print at some place writes the constants of forms. One of this task's is written by a `let` that holds it: `w` under `let w = unfold … in e`, `w.0` under
/// `let w = (unfold … in e, n)`, `w k` under `let w = λ k. unfold … in e`. Any other is written as its `e`, if it computes at the place.
pub(crate) struct HeldByLets {
    held: Vec<Held>,
    branch: Theory,
    /// what [`Self::put_each_e`] has found, kept for all the terms of the place
    known: std::cell::RefCell<Known>,
}

/// Of a constant that computes and a number of nodes: `λ Δ. e`, if it has at most that many nodes and no such constant is left in it.
type Known = Map<(DefId, usize), Option<TmId>>;

/// A `let`'s level, and the steps from its variable to a part of its value: a field, or an argument.
type Way = (u32, Vec<Option<Name>>);

struct Held {
    constant: DefId,
    levels: LevelArgs,
    /// what the constant is applied to in the `let`'s value
    arguments: Vec<Argument>,
    by: Way,
    /// the `let`'s name
    name: Name,
    /// it does not compute at the place
    stuck: bool,
    /// the `let` has it from a blank that was solved with it
    by_a_blank: bool,
}

#[derive(Clone, Copy)]
enum Argument {
    Proof,
    /// the variable at this level: of the context, or from the `let`'s level on of a λ in its value
    Variable(u32),
}

impl HeldByLets {
    pub(crate) fn at(cx: &Cx, el: &Elab<'_>) -> HeldByLets {
        HeldByLets::within(el, &cx.reach(), cx.lvl().0, cx.k.theory())
    }

    /// For a term in which no `let` is to be written.
    pub(crate) fn none(at: &Theory) -> HeldByLets {
        HeldByLets {
            held: Vec::new(),
            branch: at.clone(),
            known: Default::default(),
        }
    }

    /// At a place that was kept: what the text there can name, how many variables it has, and its branch.
    pub(crate) fn within(el: &Elab<'_>, reach: &Reach, depth: u32, at: &Theory) -> HeldByLets {
        HeldByLets::among(
            el,
            reach,
            &|| reach.writable_in(el.terms(), depth).into(),
            at,
        )
    }

    /// [`Self::within`], told [`Reach::writable_in`].
    pub(super) fn among(
        el: &Elab<'_>,
        reach: &Reach,
        writable: &dyn Fn() -> std::rc::Rc<[super::meta::Writable]>,
        at: &Theory,
    ) -> HeldByLets {
        let Some(lifts) = el.unfolds.as_ref().filter(|it| !it.plans.is_empty()) else {
            return HeldByLets::none(at);
        };
        let ts = el.terms();
        let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
        let writable = writable();
        let entries = reach.definitions_and_wholes(writable.len() as u32);
        // (a `let` that takes a tuple apart binds fields of an earlier one: the component is meant, if that one's value has it written out)
        let component = |value: TmId, l: u32| {
            let (mut of, mut labels, mut at) = (value, Vec::new(), l);
            loop {
                of = match ts.get(of) {
                    K::The(_, it) => it,
                    K::Proj(it, label) => {
                        labels.push(label);
                        it
                    }
                    K::Var(i) if !labels.is_empty() => {
                        at -= 1 + i.0;
                        entries[at as usize]?
                    }
                    K::Rec(all) if let Some(label) = labels.pop() => (0..all.len())
                        .map(|k| ts.field(all, k))
                        .find_map(|(it, field)| (it == label).then_some(field))?,
                    _ => {
                        return (labels.is_empty() && at < l)
                            .then(|| crate::elab::termmap::shifted(ts, of, 0, l - at));
                    }
                };
            }
        };
        let lets = (0..).zip(&entries).zip(writable.iter());
        let mut todo: Vec<(TmId, u32, Way, (Name, bool))> = lets
            .filter(|((l, _), _)| !reach.display.matched.has(Lvl(*l)))
            .filter_map(|((l, entry), name)| {
                let (value, name) = ((*entry)?, (*name)?.0);
                Some((
                    component(value, l).unwrap_or(value),
                    l,
                    (l, Vec::new()),
                    (name, false),
                ))
            })
            .collect();
        let mut held = Vec::new();
        while let Some((mut part, depth, by, name)) = todo.pop() {
            let on = |step| (by.0, [&by.1[..], &[step]].concat());
            match ts.get(part) {
                K::The(_, of) => todo.push((of, depth, by, name)),
                K::Lam(_, body) => {
                    let past = termmap::past_the_annotation(ts, uncounted, body);
                    todo.push((past.unwrap_or(body), depth + 1, on(None), name));
                }
                K::Rec(fields) => todo.extend(
                    ((0..fields.len()).map(|k| ts.field(fields, k)))
                        .map(|(label, value)| (value, depth, on(Some(label)), name)),
                ),
                _ => {
                    let (whole, mut arguments) = (part, Vec::new());
                    while let K::App(f, u) = ts.get(part) {
                        arguments.push(match ts.get(u) {
                            K::Var(i) => Some(Argument::Variable(depth - 1 - i.0)),
                            K::Prf => Some(Argument::Proof),
                            _ => None,
                        });
                        part = f;
                    }
                    if matches!(ts.get(part), K::Meta(m) if !name.1 && el.metas.is_solved(m)) {
                        let filled = el.metas.zonk_to_show_what_the_kernel_shows(ts, whole);
                        todo.push((filled, depth, by, (name.0, true)));
                        continue;
                    }
                    let given = |l| {
                        (arguments.iter())
                            .any(|a| matches!(a, Some(Argument::Variable(m)) if *m == l))
                    };
                    if let K::Def(constant, levels) = ts.get(part)
                        && (by.0..depth).all(given)
                        && let Some(plan) = lifts.plan(constant)
                        && plan.body.is_none()
                        && let Some(arguments) = arguments.iter().rev().copied().collect()
                    {
                        held.push(Held {
                            constant,
                            levels,
                            arguments,
                            by,
                            name: name.0,
                            stuck: computes_to(ts, plan.ty, at).is_none(),
                            by_a_blank: name.1,
                        });
                    }
                }
            }
        }
        held.sort_by_key(|it| (it.constant.0, it.by_a_blank));
        HeldByLets {
            held,
            ..HeldByLets::none(at)
        }
    }

    /// Without the `let`s whose constants compute at the place: for terms that go to a later task, which does not know those `let`s' values.
    pub(crate) fn that_are_stuck(mut self) -> HeldByLets {
        self.held.retain(|it| it.stuck);
        self
    }

    /// The place's branch.
    pub(crate) fn branch(&self) -> &Theory {
        &self.branch
    }

    fn of(&self, constant: DefId) -> impl Iterator<Item = &Held> {
        let from = self.held.partition_point(|it| it.constant.0 < constant.0);
        (self.held[from..].iter()).take_while(move |it| it.constant == constant)
    }

    /// Whether the `let` at `level` holds one.
    pub(crate) fn one_is_by(&self, level: u32) -> bool {
        self.held.iter().any(|it| it.by.0 == level)
    }

    /// A `let` that `t`, a term over `over` variables, names, and a constant that it holds and that does not compute at the place.
    pub(crate) fn one_named_in(&self, ts: &Terms, (over, t): (u32, TmId)) -> Option<(Name, DefId)> {
        let mut found = None;
        if !self.held.is_empty() {
            super::derived::free_levels(ts, t, over, &mut |l| {
                found = found.or_else(|| self.one_by(&|_, level| level == l));
            });
        }
        found
    }

    /// A `let` of whose name and level `is` says yes, and such a constant.
    pub(crate) fn one_by(&self, is: &dyn Fn(Name, u32) -> bool) -> Option<(Name, DefId)> {
        let found = (self.held.iter()).find(|it| it.stuck && is(it.name, it.by.0));
        found.map(|it| (it.name, it.constant))
    }

    /// `t`, a term over `over` variables, with each constant written by a `let` or as its `e`. `cap`: the most bytes of its print.
    pub(crate) fn put(
        &self,
        el: &Elab<'_>,
        (over, t): (u32, TmId),
        is: InARecord,
        cap: usize,
    ) -> TmId {
        let t = self.put_lets(el, (over, t), is);
        // (A written `let`'s value stands at the `let`'s own depth. The source text shows it, and an `e` in it holds those of the earlier `let`s that it names: at a goal's size a chain
        // of them would print the square of its length.)
        let each = match is {
            InARecord::ValueOf(level) if level == over => crate::report::PRINT_CAP,
            _ => cap,
        };
        let most = [each, cap].map(|bytes| bytes / BYTES_A_NODE);
        self.computed(el, t, most).unwrap_or(t)
    }

    /// `t` with its `e` for each constant that computes at the place, if `e` has at most `each` nodes. `None`: there is none; or the term would have more than `most` nodes; or it
    /// would become too large for the tasks that compute a goal, which read it back with its `let`s written out.
    fn computed(&self, el: &Elab<'_>, t: TmId, [each, most]: [usize; 2]) -> Option<TmId> {
        let (ts, mut one) = (el.terms(), false);
        if self.branch.holds_a_symbol() {
            ts.for_each_reachable(&[t], |_, node| {
                one = one || matches!(node, K::Def(d, _) if self.equals(el, d).is_some());
            });
        }
        let known = &mut self.known.borrow_mut();
        let put = |s: &mut termmap::Bounded| self.put_each_e((el, each), s, known, t).0;
        let put =
            one.then(|| termmap::visiting_at_most(el.seen.stack(), super::SHOWN_STEPS, put))??;
        let is_read = |t| termmap::written_out_at_most(ts, t, super::SHOWN_STEPS as usize);
        termmap::size_at_most(ts, put, most)?;
        (is_read(put) || !is_read(t)).then_some(put)
    }

    /// What `d` equals, if it is a form's constant that computes at the place.
    fn equals(&self, el: &Elab<'_>, d: DefId) -> Option<TmId> {
        computes_to(el.terms(), el.a_forms_type(d)?.1, &self.branch)
    }

    /// The work of [`Self::computed`], and whether no constant that computes is left.
    fn put_each_e(
        &self,
        (el, most): (&Elab<'_>, usize),
        s: &mut termmap::Bounded,
        known: &mut Known,
        t: TmId,
    ) -> (TmId, bool) {
        let (ts, mut all) = (el.terms(), true);
        // (copied: two definitions share a node or not by how they came into the session, and a print must not depend on that)
        let small = |t: TmId| {
            termmap::size_at_most(ts, t, most)?;
            Some(crate::evacuate::copied_in(ts, 0, &[t], &mut Map::default())[0])
        };
        termmap::Steps::probe(s);
        let put = termmap::map_nodes_of_a_graph(ts, s, t, true, &mut |s, _, node| {
            let K::Def(d, levels) = ts.get(node) else {
                return None;
            };
            if !known.contains_key(&(d, most)) {
                let equals = self.equals(el, d)?;
                let mut e = || {
                    // (`plainly` drops the `let`s of the form's context, with which `equals` begins and none of which it names)
                    let (equals, mut fits) = (super::meta::plainly(ts, s, small(equals)?), true);
                    let e = termmap::map_nodes_of_a_graph(ts, s, equals, true, &mut |_, _, it| {
                        let body = el.what_follows_in(it)?.and_then(small);
                        fits &= body.is_some();
                        body
                    });
                    let (e, all) = self.put_each_e((el, most), s, known, fits.then_some(e)?);
                    termmap::size_at_most(ts, e, most).and(all.then_some(e))
                };
                let e = e();
                known.insert((d, most), e);
            }
            all &= known[&(d, most)].is_some();
            let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
            Some(termmap::at_levels(ts, s, known[&(d, most)]?, &levels))
        });
        (put, all)
    }

    /// `t` with each constant written through a `let` that holds it; in a `let`'s own value, through an earlier one.
    fn put_lets(&self, el: &Elab<'_>, (over, t): (u32, TmId), is: InARecord) -> TmId {
        let end = match is {
            InARecord::ValueOf(level) => level.min(over),
            _ => over,
        };
        let mut holds_one = false;
        if !self.held.is_empty() {
            el.terms().for_each_reachable(&[t], |_, node| {
                holds_one |= matches!(node, K::Def(d, _) if self.of(d).any(|it| it.by.0 < end));
            });
        }
        if !holds_one {
            return t;
        }
        let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
        self.put_under(el.terms(), uncounted, (over, t), end, 0)
    }

    fn put_under(
        &self,
        ts: &Terms,
        s: &mut termmap::Uncounted,
        (over, t): (u32, TmId),
        end: u32,
        under: u32,
    ) -> TmId {
        termmap::Steps::probe(s);
        let most = self.held.iter().map(|it| it.arguments.len()).max();
        termmap::map_nodes_of_a_graph_under(ts, s, t, under, &mut |s, under, mut head| {
            let mut given = Vec::new();
            while let K::App(f, u) = ts.get(head)
                && given.len() < most?
            {
                given.push(u);
                head = f;
            }
            given.reverse();
            let K::Def(d, levels) = ts.get(head) else {
                return None;
            };
            let variable = |l: u32| K::Var(Ix(over + under - 1 - l));
            let fits = |it: &&Held| {
                it.by.0 < end
                    && it.arguments.len() == given.len()
                    && (0..levels.len())
                        .all(|k| ts.level_arg(levels, k) == ts.level_arg(it.levels, k))
                    && (it.arguments.iter().zip(&given)).all(|(a, u)| match *a {
                        Argument::Variable(l) if l < it.by.0 => ts.get(*u) == variable(l),
                        _ => true,
                    })
            };
            let it = self.of(d).find(fits)?;
            let (mut written, mut next) = (ts.add(variable(it.by.0)), it.by.0);
            for step in &it.by.1 {
                written = ts.add(match step {
                    Some(label) => K::Proj(written, *label),
                    None => {
                        let bound = |a: &Argument| matches!(a, Argument::Variable(l) if *l == next);
                        let u = given[it.arguments.iter().position(bound)?];
                        next += 1;
                        K::App(written, self.put_under(ts, s, (over, u), end, under))
                    }
                });
            }
            Some(written)
        })
    }

    /// Makes `lets` (each a value over the levels below it, and its level) fit for a task that no longer sees this task's constants. Those that compute at the place are written out. A `let` whose
    /// value then names only constants that `let`s hold is taken out, and comes back as a term over `over` variables in which its own name is a variable, `w ≔ (w.0, n)`.
    /// To be called on what [`Self::that_are_stuck`] gives.
    pub(crate) fn take_from(
        &self,
        el: &Elab<'_>,
        lets: &mut Vec<(TmId, u32)>,
        over: u32,
    ) -> Vec<(TmId, u32)> {
        let (ts, mut taken) = (el.terms(), Vec::new());
        let Some(lifts) = el.unfolds.as_ref() else {
            return taken;
        };
        for (value, _) in lets.iter_mut() {
            let most = crate::report::GOAL_PRINT_CAP;
            *value = self.computed(el, *value, [most; 2]).unwrap_or(*value);
        }
        lets.retain(|&(value, l)| {
            if !self.one_is_by(l) {
                return true;
            }
            let value = el.metas.zonk_to_show_what_the_kernel_shows(ts, value);
            let moved = (over, crate::elab::termmap::shifted(ts, value, 0, over - l));
            let named = self.put_lets(el, moved, InARecord::ValueOf(l + 1));
            let stays = lifts.named_in(ts, &[named]);
            taken.extend((!stays).then_some((named, l)));
            stays
        });
        taken
    }
}

/// A print of `n` bytes is taken to have room for `n / 8` nodes, so that a term which fits is seldom cut. A larger one keeps the constant's short name.
const BYTES_A_NODE: usize = 8;

/// What a form's constant of type `ty` equals in the branch `at`, if it computes there.
fn computes_to(ts: &Terms, ty: TmId, at: &Theory) -> Option<TmId> {
    let K::SubTy(_, psi, equals) = ts.get(ty) else {
        return None;
    };
    let mut symbols = super::symbols_of(ts, psi)?.into_iter();
    (symbols.all(|s| at.holds(s))).then_some(equals)
}

impl<'a> Elab<'a> {
    /// If `d` is the constant that an `unfold … in` stands for, of this declaration or of another: its whole name and its type.
    pub(super) fn a_forms_type(&self, d: DefId) -> Option<(String, TmId)> {
        match self.unfolds.as_ref().and_then(|lifts| lifts.plan(d)) {
            Some(plan) => (plan.body.is_none()).then(|| (plan.name.clone(), plan.ty)),
            None => (self.seen.form_read(d)).map(|it| (it.name.to_string(), it.ty)),
        }
    }

    /// If `t` names the definition that holds what follows the `in` of a form: its body, if this check has it.
    fn what_follows_in(&self, t: TmId) -> Option<Option<TmId>> {
        let K::Def(d, _) = self.terms().get(t) else {
            return None;
        };
        match self.unfolds.as_ref().and_then(|lifts| lifts.plan(d)) {
            Some(plan) => plan.body.map(Some),
            None => (Made::Unfolding.above(self.def_read(d)?.name))
                .is_some_and(antt_text::names::names_a_form)
                .then(|| self.def_body_read(d)?.term()),
        }
    }
}
