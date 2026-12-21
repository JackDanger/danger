// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An open metavariable that a goal shows at two places or more, or that an `elim` eliminates, is bound ONCE by a typed `let` (spec §7.2, "A blank is
//! bound once").
//!
//! antt prints an open metavariable as `?N x̄` and reads that text as `_`. So one blank that is shown at two places
//! is read as two blanks, which nothing holds together, and `elim (?N x̄) as …` is refused as `elim _ as …` is. Bound by a `let`, the
//! blank stands once, at a place where its type is written: `let b : T = ?N x̄ in G[b]`. That adds nothing to what antt reads.
//!
//! THE RULE ([`MetaCxt::blanks_bound_once`]).
//! - A BLANK is an open metavariable with its whole spine of arguments, path applications and projections, since that is what antt's reader takes for one `_`:
//!   `?0 k n` and `?0 k (suc n)` are two blanks, and so are `(?0 k).0` and `(?0 k).1`. What a blank is applied to is not looked into.
//! - It is bound if it stands at two places or more, or is what an `elim` eliminates. A projection from a blank that also stands by itself counts as a place
//!   of that one, and is written `b.0`. The places are the term's, also those in a part that the print leaves out.
//! - The `let` stands at the outermost place where all that the blank is applied to is in scope, but above a hypothesis `[ φ ] →` only outside the binders of all its variables: at the term's root,
//!   under the binder of a function type or a `let`, under the last λ of a run of λs, or at a field's type in a record type or a `×`. Two places are places of one blank if they are
//!   one tree there. Where a blank ends in different variables of the term's own binders, the blank without them has a place there too: if it has two, it is bound, as a
//!   function, and they are written `b x`. So `?0 k x` in two fields after `x` is one blank.
//! - `T` is what the metavariable's closed type ends in, along the spine. The blanks that `T` holds are bound first, each at its own outermost place, and `T` names
//!   their variables. `T` is left to antt, `_`, if one of them stands nowhere else or cannot be bound, or if `T` names a variable that no text can write there or does not read
//!   bare; but not for a variable that is projected from or eliminated, which needs its type.
//! - A blank that cannot be bound is printed as it is, `?N x̄`, at each of its places. That is so where `T` cannot be had (it is too large; beyond the
//!   metavariable's context it does not unfold to a function type, an extension type, a subtype or a record type), has a face, or is needed and cannot be written; and where no
//!   place lies between the blank and a binder that it names otherwise (a cubical form's).
//! - What the printer makes of a term is not seen here: it leaves an implicit argument out, marks an item that cannot be named, knows an `elim` by its
//!   shape. It leaves out each `let` whose variable it does not show, and writes `_` for a `T` that holds a mark and is not needed (`antt_text::show`). The term without the `let`s is kept beside the one with them, and where
//!   they are printed the text with the `let`s is taken only if it is no worse to paste than the other ([`super::Bound`]).
//!
//! FOR PRINT ALONE, as [`MetaCxt::zonk_to_show`] is: it is applied when the task ends, to the terms of a goal's record that are printed again (the goal, each line's type and value,
//! each face's value). No term that is put to the kernel, no verdict and no hash moves.
//!
//! WHAT IT COSTS. A term is a graph whose tree can be far larger, and what is large in it may be printed short. A term whose tree has at most
//! [`super::SHOWN_STEPS`] nodes is gone through whole. Of a larger one each walk may enter that many nodes, and a walk that would enter more binds nothing. What is asked of
//! a node alone is asked once ([`Kept`]). The first walk enters only parts in which an open metavariable stands, and counts no step. The types of the `let`s may
//! have together, as trees, what the term's tree leaves of the bound, or what the first walk leaves if the tree is past it. Of a term past the bound, all that goes into a type
//! is measured before the type is built. Only a term in which something is bound is walked again and built anew, at a step for each node that is visited. A part that holds no
//! open metavariable is gone over as a graph, each node once for each number of binders that it is met under, and is not entered at all if it names nothing from outside the
//! `let`s. A part that holds one is gone over as a tree if it has a place for a `let`, and else twice at most. All that the rule spends in one task on terms past the bound comes out of one grant ([`Kept::granted`]).

use super::meta::MetaCxt;
use super::termmap::{self, Steps};
use super::unify::ByNumber;
use crate::elab::shows::kcx::*;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::Map;
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Ix, MetaId, SortRef, Terms, Tm, TmId};

/// The rule's bound: how many nodes a tree may have that is gone through whole, and how many each walk may enter of a larger one ([`Binding::left`]).
fn most_entered() -> u64 {
    #[cfg(test)]
    if let Some(most) = MOST_ENTERED.get() {
        return most;
    }
    super::SHOWN_STEPS
}

/// What this module has worked out of single nodes. It holds good from one shown term to the next while nothing is solved, so one serves for all the
/// records of a task's goals.
pub(crate) struct Kept<'t> {
    /// [`MetaCxt::zonked_size`]'s
    pub(crate) sizes: Map<TmId, (u64, bool)>,
    facts: Map<TmId, Facts>,
    trees: Walk<'t>,
    /// What the rule may still spend, in this task, on the terms whose trees are past its bound: steps, and the nodes that a walk without steps enters. Once it is spent
    /// such a term is left as it is, at no cost. So what those terms can add to a declaration's steps is bounded, however many its goals are.
    granted: u64,
}

impl<'t> Kept<'t> {
    pub(crate) fn over(ts: &'t Terms) -> Kept<'t> {
        Kept {
            sizes: Map::default(),
            facts: Map::default(),
            trees: Walk::over(ts, &ByNumber, &unrenamed),
            granted: 4 * most_entered(),
        }
    }
}

/// What is asked of a node alone, wherever it stands.
#[derive(Clone, Copy, Default)]
struct Facts {
    /// an open metavariable stands in it
    open: bool,
    /// Something stands in it that the rule does not treat: a metavariable that is solved, so the term was not filled in, or the mark of a part that a
    /// read-back left out.
    unfit: bool,
    /// It is plainly a type with a face: a proof's type, a cubical subtype, a function type with one of them on either side, or a `let` around one.
    with_a_face: bool,
    /// it is an open metavariable under applications, path applications, projections and `out_s` alone: which, and under how many applications
    spine: Option<(MetaId, u32)>,
    /// a place where a `let` may stand lies in it
    has_a_place: bool,
    /// one more than its greatest free index; 0: it has no free variable
    free: u32,
}

/// What the rule is told of the context that a shown term stands over.
#[derive(Clone, Copy)]
pub(crate) struct Context<'a> {
    /// Whether a term whose tree is past the rule's bound is gone into, at the cost of the task's grant ([`Kept::granted`]). Not a line's value: one value is a line of every goal
    /// beneath it, and would spend at each what the goals' own types need.
    pub(crate) past_the_bound: bool,
    /// how many variables it has
    pub(crate) depth: u32,
    /// whether no text can write the variable at a level (`antt_text::copy::Variables::cannot_be_written`)
    pub(crate) cannot_be_written: &'a dyn Fn(u32) -> bool,
    /// whether a term, scoped at the depth that is handed over, printed bare reads as the display would show it (`Elab::reads_bare`)
    pub(crate) reads_bare: &'a dyn Fn(TmId, u32) -> bool,
    /// of a definition that unfolds everywhere or a declared record, which is listed as read, if it binds so many arguments: its body under them, or its fields as a record type
    pub(crate) under_its_binders: &'a dyn Fn(TmId, usize) -> Option<TmId>,
    /// how many arguments a data type's eliminator takes before what it eliminates
    pub(crate) eliminated_after: &'a dyn Fn(SortRef) -> Option<usize>,
}

/// A place of the shown term where a `let` may stand.
struct Place {
    /// how many binders of the term stand around it
    under: u32,
    /// the nearest such place around it
    around: Option<usize>,
    /// it is the `A` of `[ φ ] → A`: `φ`
    assumes: Option<TmId>,
    /// the blanks that are bound here, in the order of their `let`s
    lets: Vec<usize>,
}

struct Blank {
    m: MetaId,
    /// the place where its `let` would stand
    home: usize,
    /// the blank as a term of that place
    there: TmId,
    /// at how many places of the shown term it stands; a longer blank that is this one at variables of the term's own binders counts as one
    places: u32,
    /// it is eliminated at one of them
    eliminated: bool,
    /// a longer blank is a projection from it
    projected: bool,
    /// a longer blank is this one at such variables
    applied: bool,
    /// the shorter blanks that may be bound in its place ([`Binding::shorter`])
    from: Vec<usize>,
    /// whether it can be bound, once that has been looked into. (While it is looked into: no, so a type that comes back to its own blank cannot.)
    can_be_bound: Option<bool>,
    /// its type as a term of that place, with a mark for each blank in it ([`MARK`])
    ty: Option<TmId>,
    /// the blanks that its type holds
    needs: Vec<usize>,
    /// its `let` is entered at its place
    entered: bool,
    /// while the term is built anew inside its `let`: which entry of [`Binding::laid`], and which of that entry's `let`s
    laid: Option<(usize, u32)>,
}

impl Blank {
    /// Whether its variable stands only at places that tell its type.
    fn is_told(&self) -> bool {
        !(self.eliminated || self.projected || self.applied)
    }
}

/// In a blank's type, the variable of index `MARK + b` stands for the blank `b`, under however many binders: no term has so many variables.
const MARK: u32 = u32::MAX / 2;

/// The `let`s that stand at one place around the part that is being built.
struct Laid {
    /// [`Place::under`]
    under: u32,
    /// how many have been written so far
    count: u32,
}

/// One application of the rule to one shown term. The term is walked twice by the same functions, so that its places get the same numbers: first to find
/// the blanks, then, if some are bound, to build it anew (`building`).
struct Binding<'a, 'k, 't> {
    metas: &'a MetaCxt,
    ts: &'t Terms,
    kept: &'k mut Kept<'t>,
    over: &'a Context<'a>,
    places: Vec<Place>,
    blanks: Vec<Blank>,
    /// a blank by its place and its tree there
    found: Map<(usize, TreeDigest), usize>,
    /// the shown term's tree has more nodes than the bound
    past_the_bound: bool,
    /// for such a term, after the first walk: the task's count of steps at which its grant is spent ([`Kept::granted`])
    until: Option<u64>,
    /// how many nodes the walk in hand may still enter
    left: u64,
    /// A walk would have entered more than it may. From then on it enters nothing, what it gives is not used, and nothing is bound.
    gave_out: bool,
    /// How many nodes the types of the `let`s may still have. At first: what the term's tree leaves of the bound, or for a term whose tree is past it, what the first
    /// walk has left.
    room: u64,
    building: bool,
    /// how many places this walk has met
    met: usize,
    /// the places around the part in hand, outermost first, each with [`Place::under`]
    path: Vec<(usize, u32)>,
    /// of those, the ones with `let`s
    laid: Vec<Laid>,
    /// of those, the ones that assume a cofibration, by their positions in `path`
    assuming: Vec<usize>,
    /// the levels of the term's own `let`s around the part in hand
    defined: Vec<u32>,
    /// Of a node with no place in it, by the binders and the place around it: how often the first walk has entered it, and what the second has made of it.
    again: Map<(TmId, u32, usize), (u8, Option<TmId>)>,
}

impl MetaCxt {
    /// [`Facts`] of `t`. Each node of its graph is looked at once, in stack that does not grow with the term, and no step is counted.
    fn facts(&self, ts: &Terms, known: &mut Map<TmId, Facts>, t: TmId) -> Facts {
        let mut work = vec![(t, false)];
        while let Some((node, parts_done)) = work.pop() {
            if known.contains_key(&node) {
                continue;
            }
            let parts = ts.children_under(node);
            if !parts_done {
                work.push((node, true));
                work.extend(parts.into_iter().map(|(part, _)| (part, false)));
                continue;
            }
            let of = |part: TmId| known.get(&part).copied().unwrap_or_default();
            let mut all = Facts::default();
            for (part, binds) in parts {
                all.open |= of(part).open;
                all.unfit |= of(part).unfit;
                all.has_a_place |= of(part).has_a_place && of(part).open;
                all.free = all.free.max(of(part).free.saturating_sub(binds));
            }
            match ts.get(node) {
                Tm::Var(i) => all.free = i.0.saturating_add(1),
                Tm::Meta(m) if self.stays_in_a_zonk(m) => {
                    (all.open, all.spine) = (true, Some((m, 0)))
                }
                Tm::Meta(_) => all.unfit = true,
                Tm::App(head, _) => all.spine = of(head).spine.map(|(m, n)| (m, n + 1)),
                Tm::ExtApp(args) => all.spine = of(ts.arg(args, 0)).spine,
                Tm::Proj(whole, _) | Tm::OutS(whole) => all.spine = of(whole).spine,
                Tm::PrfType(_) | Tm::SubTy(..) => all.with_a_face = true,
                Tm::Pi(_, domain, codomain) => {
                    all.with_a_face = of(domain).with_a_face || of(codomain).with_a_face
                }
                Tm::Let(_, _, _, body) => all.with_a_face = of(body).with_a_face,
                _ => {}
            }
            all.has_a_place |= matches!(
                ts.get(node),
                Tm::Pi(..) | Tm::Let(..) | Tm::Lam(..) | Tm::ILam(..) | Tm::RecTy(_)
            );
            crate::hash::room_in_map(known);
            known.insert(node, all);
        }
        known[&t]
    }

    /// Whether a zonk leaves `m` as it is.
    fn stays_in_a_zonk(&self, m: MetaId) -> bool {
        m != LEFT_OUT && !self.is_solved(m)
    }

    /// The metavariable of `t`, if `t` is a blank: an open metavariable applied to its own context at least.
    fn blank(&self, ts: &Terms, kept: &mut Kept<'_>, t: TmId) -> Option<MetaId> {
        let (m, applied) = self.facts(ts, &mut kept.facts, t).spine?;
        (self.entry(m).arity <= applied).then_some(m)
    }

    /// The module's rule, applied to `t`, a term of a goal's record over the context `over`, with what is solved filled in.
    /// `None`: nothing is bound, and `t` is printed as it is.
    pub(crate) fn blanks_bound_once<'t>(
        &self,
        ts: &'t Terms,
        st: &mut Reader<'_, '_>,
        kept: &mut Kept<'t>,
        t: TmId,
        over: &Context<'_>,
    ) -> Option<TmId> {
        let facts = self.facts(ts, &mut kept.facts, t);
        if !facts.open || facts.unfit {
            return None;
        }
        // A term whose tree is within the bound is gone through whatever the walks enter: they look at a blank's own nodes more than once.
        let (most, size) = (most_entered(), self.zonked_size(ts, &mut kept.sizes, t));
        let past_the_bound = size > most;
        let (granted, before) = (kept.granted, st.steps());
        if past_the_bound && (granted == 0 || !over.past_the_bound) {
            return None;
        }
        let may_enter = if past_the_bound {
            most.min(granted)
        } else {
            u64::MAX
        };
        let mut on = Binding {
            metas: self,
            ts,
            kept: &mut *kept,
            over,
            places: Vec::new(),
            blanks: Vec::new(),
            found: Map::default(),
            past_the_bound,
            until: None,
            left: may_enter,
            gave_out: false,
            room: 0,
            building: false,
            met: 0,
            path: Vec::new(),
            laid: Vec::new(),
            assuming: Vec::new(),
            defined: Vec::new(),
            again: Map::default(),
        };
        // (bounded by the tree's size, if that is within the bound, and else by `left`)
        on.place(&mut termmap::Uncounted::in_a_task(self.stack), t, 0, None);
        let entered = may_enter - on.left;
        on.room = most.checked_sub(size).unwrap_or(on.left);
        on.until = past_the_bound.then(|| before + (granted - entered));
        let bound = on.bound(st, t, most);
        if past_the_bound {
            kept.granted = granted.saturating_sub(entered + (st.steps() - before));
        }
        bound
    }

    /// The type of the blank `blank`, a term on the open `m`: what the closed type of `m` ends in below its telescope, or below as much of it as the blank has arguments for, filled in, with the blank's
    /// first arguments for the telescope's variables; then, for each argument beyond them, the codomain at it, for a path application the family at its dimensions, for a
    /// projection the field's type, and for an `out_s` the base. `None`: it may have more than `room` nodes, or it is not written so, nor unfolds to that. The first is looked at before each pass
    /// that builds something. For what lies beyond the first arguments that is so only if `past_the_bound`, that is, if the shown term's tree is past the rule's bound.
    fn type_of_a_blank(
        &self,
        ts: &Terms,
        st: &mut Reader<'_, '_>,
        sizes: &mut Map<TmId, (u64, bool)>,
        m: MetaId,
        blank: TmId,
        room: u64,
        (past_the_bound, over): (bool, &Context<'_>),
    ) -> Option<TmId> {
        let entry = self.entry(m);
        // (the nodes of its spine, the last first)
        let mut spine: Vec<TmId> = std::iter::successors(Some(blank), |at| head(ts, *at)).collect();
        spine.pop();
        let beyond = spine.len().saturating_sub(entry.arity as usize);
        let mut ends_in = entry.ty_tm();
        for _ in beyond..spine.len() {
            let Tm::Pi(_, _, under) = ts.get(ends_in) else {
                return None;
            };
            ends_in = under;
        }
        let argument = |node| match ts.get(node) {
            Tm::App(_, argument) => Some(argument),
            _ => None,
        };
        let own: Vec<TmId> = (spine.drain(beyond..).rev().map(argument)).collect::<Option<_>>()?;
        // (the type may repeat an argument at each of its nodes)
        let widest = (own.iter().map(|a| self.zonked_size(ts, sizes, *a))).max();
        let most = (self.zonked_size(ts, sizes, ends_in)).saturating_mul(widest.unwrap_or(1));
        if most > room {
            return None;
        }
        let ends_in = self.zonk_to_show(ts, st, ends_in);
        let mut ty = termmap::instantiate(ts, st, ends_in, &own);
        for node in spine.into_iter().rev() {
            // (This pass goes by the tree too. Within the bound it is not measured: the guard on the shown term's tree, of which what is put in is a part, is all that limits it.)
            if past_the_bound {
                let mut most = self.zonked_size(ts, sizes, ty);
                for (part, _) in ts.children_under(node) {
                    most = most.saturating_mul(self.zonked_size(ts, sizes, part));
                }
                if most > room {
                    return None;
                }
            }
            while self.zonked_size(ts, sizes, ty) <= room
                && let Some(meant) = opened(ts, st, ty, over)
            {
                ty = meant;
            }
            // (the type under binders, and what is put in for them, the outermost first)
            let (mut under, put_in) = match (ts.get(node), ts.get(ty)) {
                (Tm::App(_, argument), Tm::Pi(_, _, codomain)) => (codomain, vec![argument]),
                (Tm::ExtApp(run), Tm::Ext(..)) => {
                    let (mut family, dimensions) = (ty, ts.ext_app_parts(run).1);
                    for _ in &dimensions {
                        let Tm::Ext(_, under) = ts.get(family) else {
                            return None;
                        };
                        family = under;
                    }
                    let Tm::ExtBody(family, _) = ts.get(family) else {
                        return None;
                    };
                    (family, dimensions)
                }
                (Tm::OutS(_), Tm::SubTy(base, ..)) => (base, Vec::new()),
                (Tm::Proj(whole, label), Tm::RecTy(fields)) => {
                    let at = (0..fields.len()).find(|k| ts.field(fields, *k).0 == label)?;
                    let earlier = (0..at).map(|k| ts.add(Tm::Proj(whole, ts.field(fields, k).0)));
                    (ts.field(fields, at).1, earlier.collect())
                }
                _ => return None,
            };
            // (the last is the innermost binder's; what is put in stands under the binders that are left)
            for (left, part) in put_in.into_iter().enumerate().rev() {
                let part = termmap::shift(ts, st, part, left as u32);
                under = termmap::subst0(ts, st, under, part);
            }
            ty = under;
        }
        Some(ty)
    }
}

/// What `t` applies, projects from or takes out of a subtype, if it is such a form.
fn head(ts: &Terms, t: TmId) -> Option<TmId> {
    match ts.get(t) {
        Tm::App(head, _) | Tm::Proj(head, _) | Tm::OutS(head) => Some(head),
        Tm::ExtApp(run) => Some(ts.arg(run, 0)),
        _ => None,
    }
}

/// Whether `f` is an eliminator that is applied up to what it eliminates.
fn eliminates_next(ts: &Terms, mut f: TmId, over: &Context<'_>) -> bool {
    let mut given = 0;
    while let Tm::App(head, _) = ts.get(f) {
        (f, given) = (head, given + 1);
    }
    matches!(ts.get(f), Tm::Elim(sort, _) if (over.eliminated_after)(sort) == Some(given))
}

/// What `ty` stands for, if it is a definition that unfolds everywhere or a declared record, at its arguments: the body, or the record type with no name that has the fields.
fn opened(ts: &Terms, st: &mut Reader<'_, '_>, ty: TmId, over: &Context<'_>) -> Option<TmId> {
    let (mut at, mut given) = (ty, Vec::new());
    while let Tm::App(head, argument) = ts.get(at) {
        given.insert(0, argument);
        at = head;
    }
    let (Tm::Def(_, levels) | Tm::RecordTy(_, levels)) = ts.get(at) else {
        return None;
    };
    let under = (over.under_its_binders)(at, given.len())?;
    let levels: Vec<_> = (0..levels.len()).map(|k| ts.level_arg(levels, k)).collect();
    let under = termmap::at_levels(ts, st, under, &levels);
    Some(termmap::instantiate(ts, st, under, &given))
}

impl Binding<'_, '_, '_> {
    /// The rule's work on `t` after the first walk.
    fn bound(&mut self, st: &mut Reader<'_, '_>, t: TmId, most: u64) -> Option<TmId> {
        for b in 0..self.blanks.len() {
            // (a projection from a blank that is bound is written as one from its variable)
            let from = self.blanks[b].from.clone();
            if !from.into_iter().any(|whole| self.is_bound(st, whole)) && self.is_bound(st, b) {
                self.enter(st, b);
            }
        }
        // (a term that does not read bare keeps its first text, which showed what its stand-ins stand for)
        if self.is_spent(st)
            || self.places.iter().all(|place| place.lets.is_empty())
            || !(self.over.reads_bare)(t, self.over.depth)
        {
            return None;
        }
        let may_enter = if self.past_the_bound { most } else { u64::MAX };
        (self.building, self.met, self.left) = (true, 0, may_enter);
        let built = self.place(st, t, 0, None);
        (!self.gave_out).then_some(built)
    }

    /// Whether the rule asks for `b` to be bound, and it can be.
    fn is_bound(&mut self, st: &mut Reader<'_, '_>, b: usize) -> bool {
        let it = &self.blanks[b];
        let asked = it.eliminated || it.places + u32::from(it.projected) >= 2;
        asked && !self.gave_out && self.can_be_bound(st, b)
    }

    /// Whether a walk has given out, or the task's grant for terms past the bound is spent ([`Kept::granted`]), which counts as that.
    fn is_spent(&mut self, st: &Reader<'_, '_>) -> bool {
        self.gave_out |= self.until.is_some_and(|until| st.steps() >= until);
        self.gave_out
    }

    fn facts(&mut self, t: TmId) -> Facts {
        self.metas.facts(self.ts, &mut self.kept.facts, t)
    }

    /// Whether the walk in hand may enter `nodes` more ([`Self::left`]), which then count as entered.
    fn enters(&mut self, nodes: u64) -> bool {
        match self.left.checked_sub(nodes) {
            Some(left) => self.left = left,
            None => self.gave_out = true,
        }
        !self.gave_out
    }

    /// `t`, which stands under `by` binders that it does not name, as a term of the place outside them. A part without a free variable is not entered, and a
    /// node of the graph is entered once for each number of binders that it is met under.
    fn lowered<S: Steps>(&mut self, s: &mut S, t: TmId, by: u32) -> TmId {
        if by == 0 {
            return t;
        }
        let ts = self.ts;
        termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |_, under, node| {
            if self.facts(node).free <= under || !self.enters(1) {
                return Some(node);
            }
            let Tm::Var(i) = ts.get(node) else {
                return None;
            };
            Some(ts.add(Tm::Var(Ix(i.0 - by))))
        })
    }

    /// How many of the `under` binders that stand around `t`, counted from the outermost, must stand around it: up to the innermost that it names. Each node
    /// of the graph of `t` is looked at once for each number of binders that it is met under, and counts as entered.
    fn binders_named(&mut self, t: TmId, under: u32) -> u32 {
        if under == 0 || self.facts(t).free == 0 {
            return 0;
        }
        let (mut named, mut seen) = (0, Default::default());
        super::derived::free_levels_once_shown(
            self.ts,
            &mut seen,
            t,
            under,
            &|_| false,
            &mut |l| named = named.max(l + 1),
        );
        self.enters(seen.len() as u64);
        named
    }

    fn is_a_blank(&mut self, t: TmId) -> bool {
        self.metas.blank(self.ts, self.kept, t).is_some()
    }

    /// `t`, which stands under `under` binders of the shown term where a `let` may stand: the term's root, a function type's codomain, a λ's or a `let`'s body, a field's type.
    /// `assumes`: [`Place::assumes`].
    fn place<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32, assumes: Option<TmId>) -> TmId {
        s.step();
        if !self.facts(t).open {
            return self.renumbered(s, t, under);
        }
        let here = self.met;
        self.met += 1;
        if !self.building {
            self.places.push(Place {
                under,
                around: self.path.last().map(|(place, _)| *place),
                assumes,
                lets: Vec::new(),
            });
        }
        self.assuming.extend(assumes.map(|_| self.path.len()));
        self.path.push((here, under));
        let lets = std::mem::take(&mut self.places[here].lets);
        let built = match lets.is_empty() {
            true => self.part(s, t, under),
            false => self.under_lets(s, t, under, &lets),
        };
        self.path.pop();
        self.assuming.pop_if(|at| *at == self.path.len());
        built
    }

    /// `t` at a place where `lets` are bound: the `let`s, and `t` under them.
    fn under_lets<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32, lets: &[usize]) -> TmId {
        let entry = self.laid.len();
        self.laid.push(Laid { under, count: 0 });
        let mut written = Vec::with_capacity(lets.len());
        for (k, &b) in lets.iter().enumerate() {
            let ty = self.blanks[b].ty.expect("what is entered has a type");
            let value = self.blanks[b].there;
            written.push((
                self.renumbered(s, ty, under),
                self.renumbered(s, value, under),
            ));
            self.blanks[b].laid = Some((entry, k as u32));
            self.laid[entry].count += 1;
        }
        let mut built = self.part(s, t, under);
        self.laid.pop();
        let name = self.ts.name("b");
        for (ty, value) in written.into_iter().rev() {
            built = self.ts.add(Tm::Let(name, ty, value, built));
        }
        built
    }

    /// `t`, a part of the shown term under `under` of its binders.
    fn part<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32) -> TmId {
        s.step();
        let ts = self.ts;
        termmap::map_nodes(ts, s, t, under, false, &mut |s, under, node| {
            self.node(s, node, under)
        })
    }

    /// What [`Self::part`] makes of `node`; `None`: it goes on into its parts.
    fn node<S: Steps>(&mut self, s: &mut S, node: TmId, under: u32) -> Option<TmId> {
        let ts = self.ts;
        if !self.facts(node).open {
            return Some(self.renumbered(s, node, under));
        }
        let key = (node, under, self.path.last().map_or(0, |it| it.0));
        let plain = !self.facts(node).has_a_place;
        match self.again.get(&key) {
            Some((2.., _)) if !self.building => return Some(node),
            Some(&(_, made @ Some(_))) => return made,
            _ => {}
        }
        if !self.enters(1) {
            return Some(node);
        }
        if self.is_a_blank(node) {
            return Some(self.met_a_blank(s, node, under, false));
        }
        if plain {
            let made = match ts.get(node) {
                Tm::App(f, u) if self.is_a_blank(u) && eliminates_next(ts, f, self.over) => {
                    vec![self.part(s, f, under), self.met_a_blank(s, u, under, true)]
                }
                _ => (ts.children_under(node).into_iter())
                    .map(|(part, more)| self.part(s, part, under + more))
                    .collect(),
            };
            let same = (ts.children_under(node).iter().map(|it| it.0)).eq(made.iter().copied());
            let made = if same { node } else { ts.rebuild(node, &made) };
            let (building, known) = (self.building, self.again.entry(key).or_default());
            *known = (known.0 + 1, building.then_some(made));
            return Some(made);
        }
        let built = match ts.get(node) {
            // (antt asks what is eliminated for its type)
            Tm::App(f, u) if self.is_a_blank(u) && eliminates_next(ts, f, self.over) => {
                Tm::App(self.part(s, f, under), self.met_a_blank(s, u, under, true))
            }
            Tm::Pi(x, domain, codomain) => {
                let assumes = match ts.get(domain) {
                    Tm::PrfType(face) => Some(face),
                    _ => None,
                };
                let domain = self.part(s, domain, under);
                Tm::Pi(x, domain, self.place(s, codomain, under + 1, assumes))
            }
            Tm::Let(x, ty, value, body) => {
                let (ty, value) = (self.part(s, ty, under), self.part(s, value, under));
                self.defined.push(under);
                let body = self.place(s, body, under + 1, None);
                self.defined.pop();
                Tm::Let(x, ty, value, body)
            }
            Tm::Lam(x, body) => Tm::Lam(x, self.under_a_lambda(s, body, under + 1)),
            Tm::ILam(x, body) => Tm::ILam(x, self.under_a_lambda(s, body, under + 1)),
            // (each field's type stands under the fields before it)
            Tm::RecTy(fields) => {
                let types: Vec<_> = (0..fields.len())
                    .map(|k| {
                        let (field, ty) = ts.field(fields, k);
                        (field, self.place(s, ty, under + k as u32, None))
                    })
                    .collect();
                match (0..fields.len()).all(|k| ts.field(fields, k) == types[k]) {
                    true => return Some(node),
                    false => Tm::RecTy(ts.fields(&types)),
                }
            }
            _ => return None,
        };
        Some(match built == ts.get(node) {
            true => node,
            false => ts.add(built),
        })
    }

    /// `body`, the body of a λ. It is a place for a `let` unless it is a λ again: the printer knows the case of an `elim` by the run of λs that binds
    /// its fields and hypotheses, and with a `let` inside the run it writes the eliminator in the kernel's form, which antt does not read.
    fn under_a_lambda<S: Steps>(&mut self, s: &mut S, body: TmId, under: u32) -> TmId {
        match self.ts.get(body) {
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => {
                self.part(s, body, under)
            }
            _ => self.place(s, body, under, None),
        }
    }

    /// The shorter blanks that may be bound in the place of `blank`, which stands under `under` binders of the shown term, the longest first: what it projects from; and it, or one of
    /// those, without its last arguments, if these are different variables of the term's own binders, but for `let`s'. With each: whether a projection was taken off, and one more
    /// than the greatest index of the variables that were taken off since.
    fn shorter(&self, blank: TmId, under: u32) -> Vec<(TmId, bool, u32)> {
        let (mut found, mut at) = (Vec::new(), blank);
        let (mut projected, mut variables) = (false, Some(Vec::new()));
        while let Some(next) = head(self.ts, at) {
            let argument = match self.ts.get(at) {
                Tm::App(_, argument) => Some(self.ts.get(argument)),
                _ => None,
            };
            variables = match (self.ts.get(at), argument, variables) {
                (Tm::Proj(..), ..) => {
                    projected = true;
                    Some(Vec::new())
                }
                (_, Some(Tm::Var(Ix(i))), Some(mut taken))
                    if i < under
                        && !taken.contains(&i)
                        && !self.defined.contains(&(under - 1 - i)) =>
                {
                    taken.push(i);
                    Some(taken)
                }
                _ => None,
            };
            let reach = |taken: &Vec<u32>| taken.iter().max().map_or(0, |i| i + 1);
            found.extend(
                variables
                    .as_ref()
                    .map(|taken| (next, projected, reach(taken))),
            );
            at = next;
        }
        found
    }

    /// A place of the blank `blank`, under `under` binders of the shown term. The first walk counts it, also for the shorter blanks. The second gives the variable
    /// of its `let`, if it has one, or the rest of its spine on the variable of a shorter one's.
    fn met_a_blank<S: Steps>(
        &mut self,
        s: &mut S,
        blank: TmId,
        under: u32,
        eliminated: bool,
    ) -> TmId {
        let ts = self.ts;
        let own = self.found(s, blank, under);
        if let Some(b) = own.filter(|b| self.building && self.blanks[*b].laid.is_some()) {
            return self.variable_of(b, under);
        }
        let first = own.is_none_or(|b| self.blanks[b].places == 0);
        for (whole, projected, reach) in self.shorter(blank, under) {
            // (it is bound outside the binders of the variables that were taken off)
            let from = (self.found(s, whole, under))
                .filter(|from| reach <= under - self.places[self.blanks[*from].home].under);
            let Some(from) = from else {
                continue;
            };
            if !self.building {
                let it = &mut self.blanks[from];
                it.projected |= projected;
                it.applied |= !projected;
                it.places += u32::from(first && !projected);
                it.eliminated |= eliminated && !projected && own.is_none();
                (own.filter(|_| first).into_iter()).for_each(|b| self.blanks[b].from.push(from));
            } else if self.blanks[from].laid.is_some() {
                let variable = self.variable_of(from, under);
                return termmap::map_nodes(ts, s, blank, under, false, &mut |s, under, node| {
                    match node == whole {
                        true => Some(variable),
                        false if self.is_a_blank(node) => None,
                        false => Some(self.renumbered(s, node, under)),
                    }
                });
            }
        }
        if let Some(b) = own.filter(|_| !self.building) {
            self.blanks[b].places += 1;
            self.blanks[b].eliminated |= eliminated;
        }
        self.renumbered(s, blank, under)
    }

    /// The blank that `blank` is, under `under` binders of the shown term, at the outermost place around it where it is in scope. `None`: there is no such place.
    fn found<S: Steps>(&mut self, s: &mut S, blank: TmId, under: u32) -> Option<usize> {
        let named = self.binders_named(blank, under);
        let outermost = self.path.partition_point(|(_, under)| *under < named);
        let inside =
            (self.assuming.iter().filter(|at| **at > outermost)).map(|at| self.path[*at].0);
        let home = self.home(self.path.get(outermost)?.0, inside, blank);
        let there = self.lowered(s, blank, under - self.places[home].under);
        Some(self.found_at(home, there))
    }

    /// Where the `let` of `blank` stands: at `outermost`, or beneath a hypothesis `[ φ ] →` among the places `inside` it, the outermost first. It stands above one only outside the
    /// binders of all the variables of `φ`: what holds on a face alone decides no blank that may mention them. Nor if it holds a proof, or `φ` a symbol under which definitions unfold.
    fn home(&self, outermost: usize, inside: impl Iterator<Item = usize>, blank: TmId) -> usize {
        use antt_text::print::{free_indices, holds};
        let ts = self.ts;
        inside.fold(outermost, |home, place| {
            let between = self.places[place].under - self.places[home].under;
            let held = self.places[place].assumes.is_some_and(|face| {
                (free_indices(ts, face).0.last()).is_some_and(|i| i + 1 >= between)
                    || holds(ts, blank, &|tm| tm == Tm::Prf)
                    || holds(ts, face, &|tm| matches!(tm, Tm::CofSym(_)))
            });
            if held { place } else { home }
        })
    }

    /// The blank that `there` is, a term of the place `home`.
    fn found_at(&mut self, home: usize, there: TmId) -> usize {
        let key = (home, self.kept.trees.term(there));
        if let Some(&b) = self.found.get(&key) {
            return b;
        }
        let (m, _) = (self.facts(there).spine).expect("a spine stays one when it is lowered");
        self.blanks.push(Blank {
            m,
            home,
            there,
            places: 0,
            eliminated: false,
            projected: false,
            applied: false,
            from: Vec::new(),
            can_be_bound: None,
            ty: None,
            needs: Vec::new(),
            entered: false,
            laid: None,
        });
        self.found.insert(key, self.blanks.len() - 1);
        self.blanks.len() - 1
    }

    /// Whether `b` can be bound: it has a type that can be written at its place, and so has each blank in that type.
    fn can_be_bound(&mut self, st: &mut Reader<'_, '_>, b: usize) -> bool {
        st.probe_stack();
        if let Some(known) = self.blanks[b].can_be_bound {
            return known;
        }
        self.blanks[b].can_be_bound = Some(false);
        let can = self.typed(st, b).is_some();
        self.blanks[b].can_be_bound = Some(can);
        can
    }

    /// Works out [`Blank::ty`] and [`Blank::needs`] of `b`. `None`: it cannot be bound.
    fn typed(&mut self, st: &mut Reader<'_, '_>, b: usize) -> Option<()> {
        if self.is_spent(st) {
            return None;
        }
        let ts = self.ts;
        let (m, there) = (self.blanks[b].m, self.blanks[b].there);
        let (room, how) = (self.room, (self.past_the_bound, self.over));
        let sizes = &mut self.kept.sizes;
        let ty = (self.metas).type_of_a_blank(ts, st, sizes, m, there, room, how)?;
        let (facts, size) = (
            self.facts(ty),
            self.metas.zonked_size(ts, &mut self.kept.sizes, ty),
        );
        let a_sort = matches!(ts.get(ty), Tm::IType | Tm::CofType);
        if a_sort || facts.with_a_face || facts.unfit || size > self.room {
            return None;
        }
        // (taken now, since the blanks of the type take theirs below; given back if this one cannot be bound after all)
        self.room -= size;
        let marked = self.marked(st, b, ty);
        if marked.is_none() {
            self.room += size;
        }
        // (Where the variable stands only at places that tell its type, the type can be left to antt: `_`.)
        let told = self.blanks[b].is_told();
        let blank = || (Some(ts.add(Tm::Meta(LEFT_OUT))), Vec::new());
        (self.blanks[b].ty, self.blanks[b].needs) = marked.or_else(|| told.then(blank))?;
        Some(())
    }

    /// `ty`, the type of `b`, with a mark for each blank in it, and those blanks. `None`: it cannot be written at the place of `b`, or one of them cannot be
    /// bound.
    fn marked(
        &mut self,
        st: &mut Reader<'_, '_>,
        b: usize,
        ty: TmId,
    ) -> Option<(Option<TmId>, Vec<usize>)> {
        let ts = self.ts;
        let home = self.blanks[b].home;
        let under = self.places[home].under;
        // each blank of the type gives way to its mark
        let (mut needs, mut fits) = (Vec::new(), true);
        let ty = termmap::map_nodes(ts, st, ty, 0, false, &mut |st, within, node| {
            if !self.facts(node).open {
                return Some(node);
            }
            if !self.is_a_blank(node) {
                // (a metavariable that is applied to less than its context is no blank)
                fits &= !matches!(ts.get(node), Tm::Meta(_));
                return None;
            }
            if self.binders_named(node, within) > 0 {
                fits = false;
                return Some(node);
            }
            // its own place: the outermost one around this blank's where it is in scope
            let here = self.lowered(st, node, within);
            let named = self.binders_named(here, under);
            let mut around: Vec<usize> =
                std::iter::successors(Some(home), |place| self.places[*place].around)
                    .take_while(|place| *place == home || self.places[*place].under >= named)
                    .collect();
            let outermost = around.pop().expect("its own place is among them");
            let place = self.home(outermost, around.into_iter().rev(), here);
            let by = under - self.places[place].under;
            let there = self.lowered(st, here, by);
            let needed = self.found_at(place, there);
            needs.push(needed);
            Some(ts.add(Tm::Var(Ix(MARK + needed as u32))))
        });
        let depth = self.over.depth;
        super::derived::free_levels(ts, ty, depth + under, &mut |level| {
            fits &= !(level < depth && (self.over.cannot_be_written)(level))
        });
        if !fits || self.gave_out || !(self.over.reads_bare)(ty, depth + under) {
            return None;
        }
        // (a blank that stands in the type alone may be decided by nothing)
        let told = self.blanks[b].is_told();
        if told && needs.iter().any(|needed| self.blanks[*needed].places == 0) {
            return None;
        }
        let all = needs.iter().all(|needed| self.can_be_bound(st, *needed));
        all.then_some((Some(ty), needs))
    }

    /// Enters the `let` of `b`, which can be bound, at its place, after those of the blanks that its type holds.
    fn enter(&mut self, st: &mut Reader<'_, '_>, b: usize) {
        st.probe_stack();
        if std::mem::replace(&mut self.blanks[b].entered, true) {
            return;
        }
        for needed in std::mem::take(&mut self.blanks[b].needs) {
            self.enter(st, needed);
        }
        let home = self.blanks[b].home;
        self.places[home].lets.push(b);
    }

    /// `t`, a term of the shown term's own numbering under `under` of its binders, as it stands among the `let`s that are laid around it. In a type, each
    /// mark gives way to its blank's variable. A part that names nothing from outside the innermost of those `let`s is not entered, and a node of the graph
    /// is entered once for each number of binders that it is met under: what is built is as shared as `t`.
    fn renumbered<S: Steps>(&mut self, s: &mut S, t: TmId, under: u32) -> TmId {
        let written = self.laid.iter().rev().find(|laid| laid.count > 0);
        let Some(innermost) = written.map(|laid| laid.under) else {
            return t;
        };
        let ts = self.ts;
        termmap::map_nodes_of_a_graph(ts, s, t, false, &mut |_, within, node| {
            let under = under + within;
            if self.facts(node).free <= under - innermost || !self.enters(1) {
                return Some(node);
            }
            let Tm::Var(i) = ts.get(node) else {
                return None;
            };
            if i.0 >= MARK {
                return Some(self.variable_of((i.0 - MARK) as usize, under));
            }
            // (the `let`s that stand inside the variable's own binder)
            let inside = (self.laid.iter().rev()).take_while(|laid| laid.under + i.0 >= under);
            let more: u32 = inside.map(|laid| laid.count).sum();
            Some(ts.add(Tm::Var(Ix(i.0 + more))))
        })
    }

    /// The variable of the `let` of `b`, under `under` binders of the shown term.
    fn variable_of(&self, b: usize, under: u32) -> TmId {
        let (entry, k) = self.blanks[b]
            .laid
            .expect("its let stands around this place");
        let later: u32 = self.laid[entry + 1..].iter().map(|laid| laid.count).sum();
        let own = &self.laid[entry];
        (self.ts).add(Tm::Var(Ix(under - own.under + (own.count - 1 - k) + later)))
    }
}

#[cfg(test)]
thread_local! {
    /// Test hook: the most nodes that a walk enters.
    pub(crate) static MOST_ENTERED: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}
