// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on the look-up that fills an omitted `⦃x⦄` (spec §4.11a): which candidates fit, and what to write.

use super::error::ElabError;
use super::meta::SpineAt;
use super::termmap::same_node;
use super::{Cx, Elab, KernelRef, View, view, view_unless_defined};
use crate::ast::{Head, ImplicitBinder, InScope, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::implicit_required::{Finding, NotFilled};
use crate::matter::{NamedItem, ShownTerm};
use crate::span::Span;
use antt_terms::syntax::{DefId, Ix, RecordId, SortRef, Terms, Tm as K, TmId};
use antt_text::copy::{Found, Referent};
use antt_text::names::Made;

/// What a type ends in, where nothing that is unfolded, solved or assumed further can change that.
#[derive(Clone, Copy, PartialEq)]
enum Former {
    Record(RecordId),
    Data(SortRef),
    Path,
}

/// How many parts of a type are read: by an [`Outline`] and `has_values_apart`.
const PARTS_READ: u32 = 32;

/// How an [`Outline`] is read.
struct Reading {
    /// how many more parts
    left: u32,
}

impl Reading {
    fn new() -> Self {
        let left = PARTS_READ;
        Reading { left }
    }
}

/// A type or its argument, as far as its heads show: definitions are read through, and nothing is evaluated.
enum Outline {
    /// with its arguments; a path type with its family; a tuple type with its fields
    Former(Former, Vec<Outline>),
    /// alone, applied, projected or eliminated; and whether the whole is seen to be a type
    Stuck(Rigid, bool),
    /// a function type, by its codomain. One that may be over a dimension or a face is `Unknown`.
    Function(Box<Outline>),
    Unknown,
}

/// A head that does not compute.
#[derive(Clone, Copy, PartialEq)]
enum Rigid {
    Variable(Lvl),
}

impl Outline {
    /// It stands where a type does.
    fn a_type(self) -> Outline {
        match self {
            Outline::Stuck(head, _) => Outline::Stuck(head, true),
            other => other,
        }
    }

    /// True if the two differ. False says nothing.
    fn is_apart_from(&self, other: &Outline) -> bool {
        match (self, other) {
            (Outline::Unknown, _) | (_, Outline::Unknown) => false,
            (Outline::Function(_), Outline::Function(_)) => false,
            // (η can make two values with different heads equal, but no two types)
            (Outline::Stuck(x, a_type), Outline::Stuck(y, another)) => {
                x != y && (*a_type || *another)
            }
            (Outline::Former(f, xs), Outline::Former(g, ys)) => {
                f != g || xs.iter().zip(ys).any(|(x, y)| x.is_apart_from(y))
            }
            _ => true,
        }
    }

    /// Whether a candidate of the type `other`, at any arguments, has another type than this one.
    fn is_apart_from_the_end_of(&self, other: &Outline) -> bool {
        match other {
            Outline::Function(codomain) => self.is_apart_from_the_end_of(codomain),
            _ => self.is_apart_from(other),
        }
    }

    /// Whether this is a record or data type that none of `all` ends in, but for the one at the place `own`.
    fn is_alone_among(&self, all: &[Outline], own: Option<usize>) -> bool {
        matches!(
            self,
            Outline::Former(Former::Record(_) | Former::Data(_), _)
        ) && (all.iter().enumerate())
            .all(|(k, other)| Some(k) == own || self.is_apart_from_the_end_of(other))
    }
}

/// An omitted `⦃binder⦄` of `head`, at `at`, that was filled with an application: [`Applied::of`].
struct Filled {
    by: (Applied, u32),
    at: Span,
    in_the_signature: bool,
    head: String,
    binder: ImplicitBinder,
}

#[derive(PartialEq)]
enum Applied {
    Definition(DefId),
    Variable(Lvl),
}

impl Applied {
    /// What `t`, a term under `depth` variables, applies, through `in_s` and `out_s`, and to how many arguments. Each λ in front takes one off.
    fn of(ts: &Terms, mut t: TmId, depth: u32) -> Option<(Applied, u32)> {
        let (mut lambdas, mut arguments) = (0, 0u32);
        while let K::Lam(_, body) = ts.get(t) {
            (t, lambdas) = (body, lambdas + 1);
        }
        loop {
            match ts.get(t) {
                K::App(f, _) => (t, arguments) = (f, arguments + 1),
                K::InS(it) | K::OutS(it) => t = it,
                _ => break,
            }
        }
        let head = match ts.get(t) {
            K::Def(d, _) => Applied::Definition(d),
            K::Var(Ix(i)) => Applied::Variable(Lvl(depth + lambdas - 1 - i)),
            _ => return None,
        };
        Some((head, arguments.checked_sub(lambdas)?))
    }
}

/// Whether the two terms are made alike at the root, so that their parts stand for each other.
fn go_alike(ts: &Terms, [mut a, mut b]: [TmId; 2]) -> bool {
    while let (K::App(f, _), K::App(g, _)) = (ts.get(a), ts.get(b)) {
        (a, b) = (f, g);
    }
    same_node(ts, a, b)
}

impl<'a> Elab<'a> {
    pub(super) fn what_a_look_up_reads(&self) -> crate::records::Read {
        self.instances_here().map_or_else(
            || crate::incr::instances_read(self.block_in_hand.map(|it| it.1), std::iter::empty()),
            |it| it.read.clone(),
        )
    }

    fn reads_the_instances(&self) {
        let here = self.instances_here();
        self.seen.instances_are_read(self.what_a_look_up_reads());
        // (one that comes to be admitted may fit)
        for name in here.iter().flat_map(|it| &it.not_admitted) {
            self.head_name(*name);
        }
    }

    /// `show`, which prints the goal of a hole in `cx`. It leaves out just those instance variables and parents that the look-up finds again there.
    pub(super) fn showing_what_is_not_found_again<T>(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        show: impl FnOnce(&mut Self, &mut Reader<'_, '_>) -> T,
    ) -> T {
        let Some((found, calls)) = self.look_ups.found_here.take() else {
            return show(self, st);
        };
        self.look_ups.found_again = Some((cx.identity().0, found, calls));
        let shown = show(self, st);
        self.look_ups.found_again = None;
        shown
    }

    #[cold]
    pub(super) fn instance_is_not_filled(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (binder, head): (NamedItem, NamedItem),
        (goal, forced_to): (Val, Option<Val>),
        (why, asked): (NotFilled, Vec<super::error::Related>),
        at: Span,
    ) -> ElabError {
        let (wanted, unnamed, mut printed) = self.shown_val(cx, st, &goal, true);
        (self.look_ups.unnamed.borrow_mut()).extend(unnamed.iter().cloned());
        // (what `IsSet A` or `Discrete A` unfolds to tells nothing)
        let a_function = matches!(view(st, goal), View::Pi { .. });
        (printed.iter_mut()).for_each(|it| it.told_computed = !a_function);
        let finding = Finding::InstanceIsNotFilled {
            binder,
            head: Box::new(head),
            wanted: ShownTerm::of(&wanted),
            level: is_a_level(cx, st, goal),
            for_a_host: cx.display.guest.is_some(),
            why: Box::new(why),
            forced: forced_to.is_some(),
            forced_to: (forced_to.map(|it| self.shown_val(cx, st, &it, false)))
                .filter(|(_, not_in_scope, _)| not_in_scope.is_empty())
                .and_then(|(shown, ..)| ShownTerm::try_of(&shown).map(Box::new)),
        };
        let mut refusal = ElabError::of(at, finding).with_related(asked);
        let mut unnamed = self.look_ups.unnamed.borrow().clone();
        unnamed.retain(|it| it.level < cx.lvl().0);
        let instances = self.instance_variables(cx);
        (unnamed.iter_mut()).for_each(|it| it.instance = instances.contains(&Lvl(it.level)));
        self.say_what_the_text_cannot_name(cx, &unnamed, &mut refusal);
        self.say_what_a_form_waits_for(cx, &mut refusal);
        self.compute_long_terms_later(cx, st, printed.as_slice(), &refusal);
        refusal
    }

    pub(super) fn is_seen_outside(&self) -> bool {
        let unfolds = self.of_an_abbrev || self.of_an_unfoldable;
        (self.signature_state.is_none() || unfolds)
            && self.ast.instances().is_some_and(|it| it.public)
    }

    /// The private instances that do not unfold everywhere, if other modules read the text in hand: the signature of what is `pub`, or the body of such an `abbrev` or `unfoldable` definition.
    pub(super) fn barred_instances(&self) -> Vec<(DefId, &'a str)> {
        if !self.is_seen_outside() {
            return Vec::new();
        }
        let private = |name: &TmRef| match self.ast.get(*name) {
            Tm::Head(Head::Global(g, _)) => Some(self.seen.row(*g))
                .filter(|row| row.private || Made::Generated.above(row.name).is_some()),
            _ => None,
        };
        let names = self.instances_here().into_iter().flat_map(|it| &it.names);
        (names.filter_map(private))
            .filter_map(|row| match row.kernel {
                KernelRef::Sealed(d) => Some((d, row.name.as_str())),
                KernelRef::Def(d) if row.axiom => Some((d, row.name.as_str())),
                _ => None,
            })
            .collect()
    }

    /// `refusal`, of two `types` that differ. If they differ only in instances, as they are written, one of which was looked up before that place, it gets the advice to leave that argument to the types.
    pub(super) fn with_what_was_looked_up(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        types: [Val; 2],
        mut refusal: ElabError,
    ) -> ElabError {
        // (a blank in the signature is not decided by the body)
        let before = |it: &&Filled| {
            it.at.start <= refusal.span.start
                && it.in_the_signature == self.signature_state.is_none()
        };
        let filled: Vec<&Filled> = self.look_ups.filled.iter().rev().filter(before).collect();
        if filled.is_empty() {
            return refusal;
        }
        let (ts, mut seen) = (self.terms(), crate::hash::Set::new());
        let graph = |ty| {
            let t = cx.k.quote(st, ty);
            self.metas.zonk_to_show(ts, st, t)
        };
        let (mut todo, mut first) = (vec![(types.map(graph), cx.lvl().0, None)], None);
        while let Some((sides, depth, inside)) = todo.pop() {
            st.step();
            let by = sides.map(|t| Applied::of(ts, t, depth));
            let found = |it: &&&Filled| by.iter().any(|by| by.as_ref() == Some(&it.by));
            let (inside, alike) = (inside.or(filled.iter().find(found)), go_alike(ts, sides));
            if alike {
                let [one, other] = sides.map(|t| ts.children_under(t));
                let parts = (one.into_iter().zip(other)).map(|(a, b)| ([a.0, b.0], depth + a.1));
                let parts = parts.filter(|it| seen.insert((*it, inside.is_some())));
                todo.extend(parts.map(|(sides, depth)| (sides, depth, inside)));
            } else if inside.is_some() {
                first = first.or(inside);
            } else {
                return refusal;
            }
        }
        if let Some(it) = first {
            let added = crate::matter::Added::AnInstanceWasLookedUp {
                binder: self.named_implicit(&it.binder),
                head: self.named_bare(&it.head, None),
            };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
        refusal
    }

    /// `found`, a term of `cx`, was put for the omitted `binder` of `head`.
    pub(super) fn was_looked_up(
        &mut self,
        cx: &Cx,
        (found, at): (TmId, Span),
        (head, binder): (String, ImplicitBinder),
    ) {
        let in_the_signature = self.signature_state.is_none();
        let by = Applied::of(self.terms(), found, cx.lvl().0);
        let filled = by.map(|by| Filled {
            by,
            at,
            in_the_signature,
            head,
            binder,
        });
        self.look_ups.filled.extend(filled);
    }

    pub(super) fn shown_whole(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: Val) -> ShownTerm {
        let (shown, unnamed, _) = self.shown_val(cx, st, &v, false);
        (self.look_ups.unnamed.borrow_mut()).extend(unnamed.iter().cloned());
        ShownTerm::of(&shown)
    }

    pub(super) fn names_in_scope(&self) -> Vec<TmRef> {
        let key = (self.ast.tree(), self.block_in_hand.map(|it| it.0));
        if let Some((_, names)) =
            (self.look_ups.in_scope.borrow().as_ref()).filter(|it| it.0 == key)
        {
            return names.clone();
        }
        let all = self.instances_here().map_or(&[][..], |it| &it.names);
        let names: Vec<_> = (all.iter().copied().filter(|it| self.is_in_scope(*it))).collect();
        if !(all.iter()).any(|it| matches!(self.ast.get(*it), Tm::Head(Head::Where(_)))) {
            self.look_ups.in_scope.replace(Some((key, names.clone())));
        }
        names
    }

    pub(super) fn has_met_an_instance_binder(&self) -> bool {
        self.look_ups.a_binder_was_inserted
            // (a `pattern abbrev` may stand for a constructor with such a field)
            || !self.patterns.is_empty()
            || (self.ast.instances()).is_some_and(|it| !it.binders.is_empty())
    }

    /// Whether a `⦃ ⦄` binder has been met or a marked definition is in scope.
    pub(super) fn has_met_an_instance(&self) -> bool {
        self.has_met_an_instance_binder()
            || (self.instances_here()).is_some_and(|it| !it.names.is_empty())
    }

    /// The instance variables, each with whether a print leaves it out if no text can name it; and the candidates that the look-up is known to find again. At a hole the look-up has told both of
    /// the variables. Else a variable is left out unless the type of another is written alike (of two function types, the first domains are compared), or, outside a tactic's entry, that of a marked
    /// definition, where η does not make the two equal; and a candidate is in the second list if no other may end in its type. At a hole that list has the calls of parents too. It is empty in a host's term that is not read under its instances.
    pub(super) fn left_out_of_prints(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> LeftOut {
        let (place, ups) = (cx.identity(), &self.look_ups);
        let how = [
            ups.found_again.is_some(),
            ups.for_an_entry.get(),
            self.signature_state.is_some(),
        ];
        let how = (how, super::solutions(self));
        let key = (
            place.0,
            std::rc::Rc::as_ptr(&cx.display).addr(),
            self.ast.tree(),
            how,
        );
        let known = ups
            .left_out
            .take()
            .filter(|it| it.0 == key && it.2.lists_as(self.seen));
        let anew = || {
            let (mut variables, mut found) = self.left_out_here(cx, st);
            let matched = |l: usize| cx.display.matched.has(Lvl(l as u32));
            variables.retain(|it| !matched(it.0.0 as usize));
            found.retain(|it| !matches!(it.1, Referent::Variable(l) if matched(l)));
            (variables, found)
        };
        let found = known.map_or_else(anew, |it| it.3);
        let held = (place.1, cx.display.clone());
        ups.left_out
            .set(Some((key, held, self.seen, found.clone())));
        found
    }

    fn left_out_here(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> LeftOut {
        let told = (self.look_ups.found_again.as_ref()).filter(|it| it.0 == cx.identity().0);
        let asked = told.map(|it| &it.1);
        let all = self.instances_that_count(cx);
        let (ts, depth) = (self.terms(), cx.lvl().0);
        let typed = |l: &Lvl| {
            let mut ty = cx.k.lookup(st, depth - 1 - l.0).expect("in scope").ty;
            while let (w, Form::Sub(beneath, ..)) = (st.force(ty), st.m.view(st.peek(ty))) {
                ty = if w.glued { break } else { beneath };
            }
            (ty, cx.k.quote(st, ty))
        };
        let types = Vec::from_iter(all.iter().map(typed));
        let (numbered, named) = (&super::unify::ByNumber, &crate::fillings::tree::unrenamed);
        let mut trees = crate::fillings::tree::Walk::over(ts, numbered, named);
        let mut written = |t| match ts.get(t) {
            K::Pi(_, domain, _) => (true, trees.term(domain)),
            _ => (false, trees.term(t)),
        };
        let as_written = Vec::from_iter(types.iter().map(|it| written(it.1)));
        let mut times: crate::hash::Map<_, u32> = Default::default();
        (as_written.iter()).for_each(|it| *times.entry(*it).or_default() += 1);
        let alone = |(k, l): (usize, &Lvl)| match asked {
            Some(found) => (*l, found.contains(l)),
            None => (*l, times[&as_written[k]] == 1),
        };
        let mut alone: Vec<(Lvl, bool)> = all.iter().enumerate().map(alone).collect();
        let names = self.instances_here().map_or(&[][..], |it| &it.names);
        if self.look_ups.for_an_entry.get() || all.is_empty() && names.is_empty() {
            return (alone, Vec::new());
        }
        self.reads_the_instances();
        let bound = |it: &TmRef| {
            matches!(self.ast.get(*it), Tm::Head(Head::Where(_))) && self.is_in_scope(*it)
        };
        let bound = names.iter().copied().filter(bound).collect();
        let scope = Some((self.ast.tree(), self.block_in_hand.map(|it| it.0), bound));
        let mut kept = self.look_ups.outlined.borrow_mut();
        if kept.0 != scope {
            kept.1 = self.outlines_of(st, &self.names_in_scope());
            kept.0 = scope;
        }
        let outlined = |it: &(Val, _)| self.outline(st, (it.0, depth), &mut Reading::new());
        let variables: Vec<Outline> = types.iter().map(outlined).collect();
        let marked = kept
            .1
            .iter()
            .filter_map(|it| it.2)
            .filter(|_| asked.is_none());
        let marked = Vec::from_iter(marked.map(|it| (written(it), it)));
        for ((_, alone), its) in alone.iter_mut().zip(&as_written) {
            *alone &= !(marked.iter()).any(|it| it.0 == *its && self.has_values_apart(it.1));
        }
        if (cx.display.guest.as_ref()).is_some_and(|it| it.instances_aside) {
            return (alone, Vec::new());
        }
        let variable = |(k, its): (usize, &Outline)| {
            let apart = || {
                its.is_alone_among(&variables, Some(k))
                    && (kept.1.iter()).all(|it| its.is_apart_from_the_end_of(&it.1))
            };
            (asked.map_or_else(apart, |it| it.contains(&all[k])))
                .then_some(Referent::Variable(all[k].0 as usize))
        };
        let barred = self.barred_instances();
        let definition = |(d, its, _): &(Option<DefId>, Outline, _)| {
            d.filter(|d| {
                its.is_alone_among(&variables, None) && !barred.iter().any(|it| it.0 == *d)
            })
            .map(Referent::Def)
        };
        let found = (variables.iter().enumerate().filter_map(variable))
            .chain(kept.1.iter().filter_map(definition));
        let calls = told.into_iter().flat_map(|it| it.2.iter().cloned());
        (
            alone,
            found.map(|it| (Vec::new(), it)).chain(calls).collect(),
        )
    }

    /// Whether the type of a candidate may name a dimension or a cofibration of `cx`, so that the look-up may find another under a face. `variables`: the instance variables.
    pub(super) fn faces_bear_on_instances(&self, cx: &Cx, variables: &[(Lvl, bool)]) -> bool {
        let Some(first) = cx.k.first_of_the_cube() else {
            return false;
        };
        let takes_one = |name: TmRef| match self.ast.get(name) {
            Tm::Head(Head::Where(it)) => self.where_fns.get(*it).is_some_and(|it| {
                let later = |at: &SpineAt| matches!(at, SpineAt::Var(l) if *l >= first);
                it.lifted.spine.entries().iter().any(later)
            }),
            Tm::Head(Head::Global(g, passes)) => {
                passes.gives_terms()
                    || (self.module_prefix_of(&self.seen.row(*g))).is_some_and(|it| it.1 > first)
            }
            _ => unreachable!("the session writes these two"),
        };
        let in_blocks = !self.modules.blocks.is_empty() || !self.where_names.is_empty();
        let matched = |l: &Lvl| l.0 > first && cx.display.matched.has(*l);
        variables.iter().any(|it| it.0.0 > first)
            || self.instances_that_count(cx).iter().any(matched)
            || in_blocks && self.names_in_scope().into_iter().any(takes_one)
    }

    /// Of each of `names`, the outline of its type; its definition, if that has no level parameter and is alone among the others; and its type, if it has no level parameter.
    fn outlines_of(
        &self,
        st: &mut Reader<'_, '_>,
        names: &[TmRef],
    ) -> Vec<(Option<DefId>, Outline, Option<TmId>)> {
        let outlined = |name: &TmRef| match self.declaration_of(*name) {
            Some((d, ty, levels)) => ((levels == 0).then_some(d), self.outline_of_closed(st, ty)),
            None => (None, Outline::Unknown),
        };
        let (definitions, outlines): (Vec<_>, Vec<_>) = names.iter().map(outlined).unzip();
        let alone = |(k, d): (usize, Option<DefId>)| {
            d.filter(|_| outlines[k].is_alone_among(&outlines, Some(k)))
        };
        let definitions: Vec<_> = definitions.into_iter().enumerate().map(alone).collect();
        let ty = |name: &TmRef| Some(self.declaration_of(*name).filter(|it| it.2 == 0)?.1);
        (definitions.into_iter().zip(outlines).zip(names))
            .map(|((d, its), name)| (d, its, ty(name)))
            .collect()
    }

    /// Whether the closed type `ty` is seen to have values that η does not make equal: through records, functions, paths and definitions it comes to a data type or a universe.
    fn has_values_apart(&self, ty: TmId) -> bool {
        let ts = self.terms();
        // (each term has the number of its scope: what its variables stand for, the innermost last, where that is an argument)
        let (mut todo, mut scopes) = (vec![(ty, 0)], vec![Vec::new()]);
        for _ in 0..PARTS_READ {
            let Some((mut head, scope)) = todo.pop() else {
                return false;
            };
            let mut given = Vec::new();
            while let K::App(f, x) = ts.get(head) {
                given.insert(0, Some((x, scope)));
                head = f;
            }
            let mut around = scopes[scope].clone();
            let mut beneath = |t: TmId, within: &[Option<(TmId, usize)>]| {
                scopes.push(within.to_vec());
                todo.push((t, scopes.len() - 1));
            };
            let (fields, mut within) = match ts.get(head) {
                K::DataTy(..) | K::Type(_) => return true,
                K::RecTy(fields) => (fields, around),
                K::RecordTy(id, _) => (self.record_read(id).expect("admitted").fields, given),
                K::Pi(_, _, rest) | K::Ext(_, rest) => {
                    around.push(None);
                    beneath(rest, &around);
                    continue;
                }
                K::ExtBody(family, _) => {
                    beneath(family, &around);
                    continue;
                }
                K::Def(d, _) => {
                    let body = self.body_beneath(d, given.len() as u32);
                    body.into_iter().for_each(|it| beneath(it, &given));
                    continue;
                }
                K::Var(Ix(i)) if given.is_empty() => {
                    todo.extend(around.into_iter().nth_back(i as usize).flatten());
                    continue;
                }
                _ => continue,
            };
            for k in 0..fields.len() {
                beneath(ts.field(fields, k).1, &within);
                within.push(None);
            }
        }
        false
    }

    /// `show` prints what may be an entry of a tactic's list. At an entry's end a `⦃x⦄` that is left out is not looked up, so it writes what it can.
    pub(super) fn as_an_entry<T>(&self, show: impl FnOnce() -> T) -> T {
        struct Ends<'a>(&'a std::cell::Cell<bool>);
        impl Drop for Ends<'_> {
            fn drop(&mut self) {
                self.0.set(false);
            }
        }
        self.look_ups.for_an_entry.set(true);
        let _ends = Ends(&self.look_ups.for_an_entry);
        show()
    }

    /// The definition that `name` names, its type beneath its seal and cubical subtypes, and how many level parameters it has. `None` of a name that passes terms, whose type is another.
    fn declaration_of(&self, name: TmRef) -> Option<(DefId, TmId, u32)> {
        let Tm::Head(Head::Global(g, passes)) = self.ast.get(name) else {
            return None;
        };
        (!passes.gives_terms()).then_some(())?;
        let (KernelRef::Def(d) | KernelRef::Sealed(d)) = self.seen.kernel_of(*g) else {
            return None;
        };
        let declared = self.seen.def_read(d)?;
        let mut ty = declared.ty;
        while let K::SubTy(beneath, ..) = self.terms().get(ty) {
            ty = beneath;
        }
        Some((d, ty, declared.level_params))
    }

    fn outline_of_closed(&self, st: &mut Reader<'_, '_>, ty: TmId) -> Outline {
        let around = (Around::Values(&[], 0), 0);
        self.outline_under(st, ty, around, &mut Reading::new())
    }

    /// The outline of `ty`, a term under `bound` binders.
    fn outline_under(
        &self,
        st: &mut Reader<'_, '_>,
        ty: TmId,
        (around, bound): (Around<'_>, u32),
        how: &mut Reading,
    ) -> Outline {
        if how.left == 0 {
            return Outline::Unknown;
        }
        how.left -= 1;
        let (ts, mut head, mut arguments) = (self.terms(), ty, Vec::new());
        while let K::App(f, x) = ts.get(head) {
            arguments.push(x);
            head = f;
        }
        let former = match ts.get(head) {
            K::DataTy(sort, _) => Former::Data(sort),
            K::RecordTy(id, _) => Former::Record(id),
            K::Ext(..) => {
                let family = ts.ext_parts(head).map(|(dimensions, family, _)| {
                    let bound = bound + dimensions.len() as u32;
                    (self.outline_under(st, family, (around, bound), how)).a_type()
                });
                return Outline::Former(Former::Path, family.into_iter().collect());
            }
            K::SubTy(beneath, ..) => return self.outline_under(st, beneath, (around, bound), how),
            K::Pi(_, a, rest) if !matches!(ts.get(a), K::IType | K::CofType | K::PrfType(_)) => {
                let rest = self.outline_under(st, rest, (around, bound + 1), how);
                return Outline::Function(Box::new(rest.a_type()));
            }
            K::Var(Ix(i)) if i >= bound && arguments.is_empty() => {
                return match around {
                    Around::Values(all, depth) => {
                        self.outline(st, (all[all.len() - 1 - (i - bound) as usize], depth), how)
                    }
                    Around::Terms(all, outside) => {
                        self.outline_under(st, all[(i - bound) as usize], *outside, how)
                    }
                };
            }
            K::Def(d, _) => {
                let outside = (around, bound);
                let given = (arguments.len() as u32, Around::Terms(&arguments, &outside));
                return self.outline_of_a_call(st, d, given, how);
            }
            _ => return Outline::Unknown,
        };
        let argument = |x: &TmId| self.outline_under(st, *x, (around, bound), how);
        Outline::Former(former, arguments.iter().rev().map(argument).collect())
    }

    /// The outline of a call of `d` with `given` arguments, from the body of `d`.
    fn outline_of_a_call(
        &self,
        st: &mut Reader<'_, '_>,
        d: DefId,
        (given, arguments): (u32, Around<'_>),
        how: &mut Reading,
    ) -> Outline {
        match self.body_beneath(d, given) {
            Some(it) => self.outline_under(st, it, (arguments, 0), how),
            None => Outline::Unknown,
        }
    }

    /// The body of `d` beneath its first `given` λs.
    fn body_beneath(&self, d: DefId, given: u32) -> Option<TmId> {
        let beneath = |body, _| match self.terms().get(body) {
            K::Lam(_, body) => Some(body),
            _ => None,
        };
        (0..given).try_fold(self.seen.def_body_read(d)?.term()?, beneath)
    }

    /// The variables among the candidates.
    pub(super) fn instance_variables(&self, cx: &Cx) -> Vec<Lvl> {
        let mut levels = self.instance_variables_hidden_or_not(cx);
        levels.retain(|l| !cx.display.hidden.has(*l));
        levels
    }

    pub(super) fn instance_variables_hidden_or_not(&self, cx: &Cx) -> Vec<Lvl> {
        let mut levels = self.instance_binders(cx);
        levels.retain(|l| !cx.display.matched.has(*l));
        levels
    }

    /// [`Self::instance_variables`] with the subjects of the `elim`s around, which a look-up tries and does not take.
    pub(super) fn instances_that_count(&self, cx: &Cx) -> Vec<Lvl> {
        let mut levels = self.instance_binders(cx);
        levels.retain(|l| !cx.display.hidden.has(*l) || cx.display.matched.has(*l));
        levels
    }

    fn instance_binders(&self, cx: &Cx) -> Vec<Lvl> {
        let instances = self.ast.instances();
        let mut levels: Vec<Lvl> = (cx.surface.innermost_first_by_id().into_iter())
            .filter(|(id, _)| {
                id.is_inserted() || instances.is_some_and(|it| it.binders.contains(id))
            })
            .filter_map(|(_, slot)| Some(slot?.0))
            .filter(|l| l.0 < cx.lvl().0 && !cx.leaves_behind(*l))
            .collect();
        levels.sort_by_key(|l| std::cmp::Reverse(l.0));
        levels.dedup();
        levels
    }

    pub(super) fn instances_here(&self) -> Option<&'a InScope> {
        let instances = self.ast.instances()?;
        match self.block_in_hand {
            Some((k, _)) => instances.above_blocks.get(k),
            None => Some(&instances.here),
        }
    }

    /// Whether `name`, one of [`InScope::names`], is a candidate here: a `where`-bound function is in its clause, and a definition of a `module _` block with an explicit
    /// parameter in that block.
    pub(super) fn is_in_scope(&self, name: TmRef) -> bool {
        match self.ast.get(name) {
            Tm::Head(Head::Where(it)) => self.where_fns.get(*it).is_some(),
            Tm::Head(Head::Global(g, passes)) => {
                let row = self.seen.row(*g);
                let shared = self.parameters_passed(&row, passes);
                let of_blocks = row.telescope.iter().take(row.module.parameters() as usize);
                of_blocks.skip(shared as usize).all(Option::is_some)
            }
            _ => unreachable!("the session writes these two"),
        }
    }
}

/// What the variables of a term stand for, the innermost last.
#[derive(Clone, Copy)]
enum Around<'s> {
    /// values, whose own variables lie below that level
    Values(&'s [Val], u32),
    Terms(&'s [TmId], &'s (Around<'s>, u32)),
}

type LeftOut = (Vec<(Lvl, bool)>, Vec<Found>);

#[derive(Default)]
pub(crate) struct Kept<'a> {
    /// the last answer of [`Elab::left_out_of_prints`], behind its key, what keeps the key's addresses, and where its reads are listed
    #[allow(clippy::type_complexity)]
    left_out: std::cell::Cell<
        Option<(
            (usize, usize, u32, ([bool; 3], u64)),
            (super::Held, std::rc::Rc<super::Display>),
            super::seen::Seen<'a>,
            LeftOut,
        )>,
    >,
    /// the names in scope, with their key: the arena and the block in hand
    #[allow(clippy::type_complexity)]
    in_scope: std::cell::RefCell<Option<((u32, Option<usize>), Vec<TmRef>)>>,
    /// the variables that a refusal shows and the text cannot name
    unnamed: std::cell::RefCell<Vec<super::NotInScope>>,
    filled: Vec<Filled>,
    /// a `⦃x⦄` that the text does not write is bound somewhere
    pub(super) a_binder_was_inserted: bool,
    /// for the goal that is being shown: its place, the variables that the look-up finds again there, and the calls of parents that it finds again
    found_again: Option<(usize, Vec<Lvl>, Vec<Found>)>,
    /// the same of the hole whose goal is shown next, as the core has told it
    pub(super) found_here: Option<(Vec<Lvl>, Vec<Found>)>,
    /// the last answer of [`Elab::outlines_of`], with its key: the arena, the block in hand and the `where`-bound names in scope
    #[allow(clippy::type_complexity)]
    outlined: std::cell::RefCell<(
        Option<(u32, Option<usize>, Vec<TmRef>)>,
        Vec<(Option<DefId>, Outline, Option<TmId>)>,
    )>,
    for_an_entry: std::cell::Cell<bool>,
    /// the terms that a message prints next are types, to be read back for their instances
    pub(super) reads_types_back: std::cell::Cell<bool>,
    pub(super) all_were_read: std::cell::Cell<bool>,
    /// a text that is read in several cases was refused in one
    pub(super) stopped_in_a_copy: bool,
}

impl Elab<'_> {
    /// Of a value whose variables lie below `depth`.
    fn outline(
        &self,
        st: &mut Reader<'_, '_>,
        (ty, depth): (Val, u32),
        how: &mut Reading,
    ) -> Outline {
        if how.left == 0 {
            return Outline::Unknown;
        }
        how.left -= 1;
        let w = st.force(ty);
        match st.m.view(w.v) {
            Form::Call(d, _, args) => {
                let (d, args) = (st.def(d), args.to_vec());
                self.outline_of_a_call(
                    st,
                    d,
                    (args.len() as u32, Around::Values(&args, depth)),
                    how,
                )
            }
            Form::Var(l) if l < depth && st.m.part(w.v, 0).as_universe().is_some() => {
                Outline::Stuck(Rigid::Variable(Lvl(l)), true)
            }
            _ if w.v.neutral() => Outline::Unknown,
            _ => {
                let (former, args) = match view(st, w.v) {
                    View::Data { sort, app } => (Former::Data(sort), app.args),
                    View::Record { id, app } => (Former::Record(id), app.args),
                    View::SubTy([beneath, ..]) => return self.outline(st, (beneath, depth), how),
                    View::Ext(it) => {
                        let far = (0..st.m.binds(it) as u32).map(|k| Val::dim(FAR + how.left + k));
                        let family = st.dims(it, &Vec::from_iter(far));
                        let family = self.outline(st, (family, depth), how).a_type();
                        return Outline::Former(Former::Path, vec![family]);
                    }
                    View::Pi { dom, cod, .. } => {
                        let binder =
                            |it| matches!(it, View::IType | View::CofType | View::PrfType(_));
                        if binder(view_unless_defined(st, dom)) {
                            return Outline::Unknown;
                        }
                        let x = st.m.var((FAR + how.left) as usize, dom);
                        let rest = st.inst(cod, x);
                        let rest = self.outline(st, (rest, depth), how);
                        return Outline::Function(Box::new(rest.a_type()));
                    }
                    _ => return Outline::Unknown,
                };
                let argument = |x| self.outline(st, (x, depth), how);
                Outline::Former(former, args.into_iter().map(argument).collect())
            }
        }
    }
}

/// Above the levels of any context.
const FAR: u32 = 1 << 23;

/// `ty`, under binders of terms and dimensions, says that a type is a proposition or a set.
fn is_a_level(cx: &Cx, st: &mut Reader<'_, '_>, mut ty: Val) -> bool {
    let mut k = cx.k.clone();
    while level_of(&k, st, ty).is_none() {
        let View::Pi { name, dom, cod } = view(st, ty) else {
            return false;
        };
        // (what stands behind a face has a value only where the face holds)
        if matches!(view_unless_defined(st, dom), View::PrfType(_)) {
            return false;
        }
        k = k.bind(st, name, dom);
        let x = k.value(st, 0);
        ty = st.inst(cod, x);
    }
    true
}

/// Of `(x y : A) → x ≡ y`, and of `(x y : A) → (p q : x ≡ y) → p ≡ q`: `A`, and how many such pairs there are.
fn level_of(k: &KCxt, st: &mut Reader<'_, '_>, goal: Val) -> Option<(Val, u32)> {
    st.probe_stack();
    let (mut k, mut rest, mut bound) = (k.clone(), goal, Vec::new());
    for _ in 0..2 {
        let View::Pi { name, dom, cod } = view(st, rest) else {
            return None;
        };
        if let View::IType | View::CofType | View::PrfType(_) = view_unless_defined(st, dom) {
            return None;
        }
        k = k.bind(st, name, dom);
        let x = k.value(st, 0);
        rest = st.inst(cod, x);
        bound.push((x, dom));
    }
    let [(x, ty), (y, again)] = bound[..] else {
        return None;
    };
    let (path, level) = match view(st, rest) {
        View::Ext(_) => (rest, 1),
        _ => (level_of(&k, st, rest).filter(|it| it.1 == 1)?.0, 2),
    };
    let View::Ext(path) = view(st, path) else {
        return None;
    };
    (st.m.binds(path) == 1).then_some(())?;
    let at = st.dims(path, &[Val::dim(k.lvl().0)]);
    let [a, b] = [Val::ZERO, Val::ONE].map(|end| {
        let end = st.m.run_of(&[end]);
        st.m.on_a_face(path, end)
    });
    (k.conv_tp(st, ty, again)
        && k.conv_tp(st, ty, at)
        && k.conv_at(st, ty, a?, x)
        && k.conv_at(st, ty, b?, y))
    .then_some((ty, level))
}
