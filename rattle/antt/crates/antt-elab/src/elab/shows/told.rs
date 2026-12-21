// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core has found, in words: its contexts, blanks and terms are made again here, and shown.

mod hovers;
mod matches;
mod said;
pub(crate) mod tactics;
mod words;

pub(crate) use words::plainly;

use super::cubical::Branches;
use super::determined::How;
use super::error::{ElabError, ElabErrorKind as EK};
use super::meta::{self, BlockReason, Origin};
use super::unify::{self, UnifyError};
use super::{Cx, Elab, FaceIs, PFace, termmap};
use crate::ast::{Ast, GlobalId, ImplicitBinder, TmRef};
use crate::elab::shows::kcx::*;
use crate::hash::Map;
use crate::matter::NamedItem;
use crate::report::{Note, NoteKind};
use crate::scope::ScopedKind;
use crate::span::Span;
use crate::token::TokIx;
use crate::trees::lower::Back;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{DefId, Ix, MetaId, Name, Tm, TmId};
use antt_text::copy::Referent;
use antt_text::door::FIRST_BLANK;
use antt_text::refusal::Refusal;
use antt_tree::finding::parts::{SidesThatWaited, Solvers, Sortless};
use antt_tree::finding::{
    Blank, BlankOrigin, BlankTold, Blocked, Context, Finding, Held, Holds, KernelRejected,
    LevelOrigin, Mark, Matter, Meta, Shown, ShownLevel, Step, Sym, Thing, Why, of_match,
};
use antt_tree::made::{Dead, Hole, HoleIs, Made};
use antt_tree::syntax::{DeclId, DeclKind, Var};
use antt_tree::{Place, Tree};
use std::rc::Rc;

/// A context of the core's as one of ours, which may have more entries.
#[derive(Clone)]
struct Here {
    cx: Cx,
    /// the level here of each of them
    levels: crate::pvec::PVec<u32>,
    /// the levels here of those that are no `let`s
    variables: crate::pvec::PVec<u32>,
    helpers: super::lift::WhereFns,
    functions: Vec<super::OpaqueFn>,
    /// those of the `unfolding` line, in a body
    symbols: super::LineSymbols,
    in_a_form: bool,
    /// in the header of the block of this number
    header: Option<usize>,
    /// The level here of a cofibration variable that is assumed, for which the core's terms have ⊤; and whether ⊤ may stand for something else too.
    holds: (Option<u32>, bool),
    /// the levels here of the `let`s that are a blank under λs, each with that blank
    functions_of_blanks: crate::pvec::PVec<(u32, Rc<OpenAt>)>,
}

/// A metavariable at the variables of these levels.
type OpenAt = (MetaId, Vec<u32>);

impl Here {
    /// The core's level of one of ours.
    fn theirs(&self, ours: u32) -> Option<u32> {
        let (mut from, mut to) = (0, self.levels.len());
        while from < to {
            let half = (from + to) / 2;
            match self.levels[half] < ours {
                true => from = half + 1,
                false => to = half,
            }
        }
        (self.levels.get(from) == Some(&ours)).then_some(from as u32)
    }
}

/// A blank's metavariable; for each of its arguments the core's level (none for a proof), and what stands for it where the core
/// has nothing; and the depth of the blank's context in the core.
type Remade = (MetaId, Rc<[(Option<u32>, TmId)]>, u32);

pub(crate) struct Teller<'t, 'a, 'g, 'v> {
    pub el: &'t mut Elab<'a>,
    pub st: &'t mut Reader<'g, 'v>,
    pub made: &'t Made,
    pub tree: &'t Tree,
    pub back: &'t Back<'a>,
    said: &'t [Refusal],
    root: Here,
    under_the_line: Option<(Cx, super::LineSymbols)>,
    /// by block: [`crate::scope::OpenedHere::above`]
    above: Map<usize, Option<std::sync::Arc<[crate::scope::OpenedHere]>>>,
    nodes: Vec<Option<TmId>>,
    /// by the last step, and the number of the list of levels below it that are not read
    contexts: Map<(u32, u32), Here>,
    /// such lists, each by its front and its last; the empty one is 0
    unread: Map<(u32, u32), u32>,
    /// of each step: how many entries there are after it, and the leaf in which it stands
    depths: Vec<(u32, Context)>,
    served_at: crate::hash::Set<(u32, u32)>,
    /// the calls that are still to be noted where these levels are not read
    to_serve: Vec<([Shown; 2], Rc<[u32]>)>,
    holes: Map<u32, &'t Hole>,
    metas: Map<u32, Remade>,
    /// the blanks whose contexts are being made
    under_way: Vec<u32>,
    /// how many origins are being looked up, and the solutions that wait for that to end
    origins: u32,
    to_solve: Vec<(Here, Blank, Shown)>,
    names: Map<u32, &'t str>,
    placed: Map<(u32, u32), usize>,
    /// the applications by the places of their beginnings; the written motives; the level blank of each blank's universe
    beginnings: Map<Place, antt_tree::syntax::TmId>,
    motives: crate::hash::Set<antt_tree::syntax::TmId>,
    universes: Map<Blank, u32>,
    put: termmap::NodeMemo,
    /// the steps that bind a name of a pattern to what a match has made of it
    decided: crate::hash::Set<u32>,
    /// the metavariable for each definition that is a `where` function
    helpers: Map<u32, MetaId>,
    instead: Map<u32, TmId>,
    /// a context under so many more binders; each comparison binds variables of its own, so its sides are part of the key
    beneath: Map<(Context, u32, Option<[Shown; 3]>), Here>,
    sides: Map<Shown, [Shown; 3]>,
    /// the text whose rule made the refusal in hand: several nodes can have one place
    in_hand: Option<antt_tree::syntax::TmId>,
    /// the context at each hole, and at a refusal
    at_holes: Vec<(Span, Cx)>,
    /// the entries of the contexts of the goals so far
    lines_of_goals: usize,
    /// a term named something that is not at hand, so what was made of it is not to be shown
    pub lacks: bool,
}

/// Past this many entries in the goals' contexts, a hole that has a goal is not shown again.
const MOST_LINES: usize = 1 << 16;

/// How many terms are computed after the task for the words of several refusals.
const MOST_JOBS: usize = 64;

/// What runs from or to a host's ticket is told where it begins.
pub(crate) fn span(Place { start, end }: Place) -> Span {
    let a_ticket = matches!(
        Span::at(end as usize).placed(),
        crate::span::Placed::Ticket(_)
    );
    let a_range = start <= end && !a_ticket;
    Span {
        start,
        end: if a_range { end } else { start },
    }
}

/// Fills `el` with the goals, notes and hovers of `made`; gives its refusal, or what it left open.
pub(crate) fn tell<'a>(
    el: &mut Elab<'a>,
    root: &Cx,
    st: &mut Reader<'_, '_>,
    globals: &antt_terms::Globals,
    (made, tree, back, said): (&Made, &Tree, &Back<'a>, &[Refusal]),
) -> Result<Vec<meta::Unsolved>, ElabError> {
    let mut t = Teller::new(el, root, st, globals, (made, tree, back, said));
    // (a look-up brings what no text names)
    if let Some(named) = t.el.named_bare.as_mut().map(std::sync::Arc::make_mut) {
        let all = Vec::from_iter(t.nodes.iter().copied().flatten());
        globals.terms().for_each_reachable(&all, |_, it| {
            named.2.extend(if let Tm::Def(d, _) = it {
                Some(d)
            } else {
                None
            })
        });
        named.2.sort_unstable();
        named.2.dedup();
    }
    let inserted = |step: &Step<u32>| match *step {
        Step::Bind { var, inserted, .. } => {
            inserted || var.is_some_and(|x| tree[x].origin == antt_tree::syntax::Origin::Inserted)
        }
        _ => false,
    };
    t.el.look_ups.a_binder_was_inserted = made.told.steps.iter().any(|it| inserted(&it.1));
    let refused = (made.stop.iter()).flat_map(|first| std::iter::once(first).chain(&first.also));
    t.el.look_ups.stopped_in_a_copy = (refused.flat_map(|it| &it.asides))
        .any(|it| matches!(it, antt_tree::finding::Aside::InACopy(_)));
    (made.told.waiting.iter()).for_each(|it| t.one_comparison(&it.sides));
    t.what_the_text_mentions();
    t.clauses_and_cases();
    for (k, (_, step)) in (0..).zip(&made.told.steps) {
        if let Step::Mark(Mark::Helper { .. }) = step {
            t.here(Some(k));
        }
    }
    made.told.served.iter().for_each(|it| t.served(*it, &[]));
    // (what the text leaves out goes by its place, parts last; holes and terms that wait come as they were met)
    let owed = Vec::from_iter((0..).zip(&made.told.blanks).filter(|it| it.1.owed));
    let rank = |it: &BlankTold| match it.origin {
        BlankOrigin::Hole | BlankOrigin::StandIn | BlankOrigin::Called { .. } => None,
        BlankOrigin::Component { .. } | BlankOrigin::Refined { .. } => Some((true, it.at.start)),
        _ => Some((false, it.at.start)),
    };
    let mut left_out = Vec::from_iter(owed.iter().filter_map(|it| Some((rank(it.1)?, it.0))));
    left_out.sort_unstable_by(|a, b| b.cmp(a));
    for (b, it) in owed {
        t.meta(Blank(
            rank(it).and_then(|_| left_out.pop()).map_or(b, |it| it.1),
        ));
    }
    for (e, ahead) in &made.told.ahead {
        let (arena, node) = back.nodes[e.ix()];
        let around = t.el.in_arena(t.arena(arena));
        let ahead = ahead.iter().map(|it| it.map(|it| t.binder(it))).collect();
        t.el.ahead_of_an_elim.insert(t.el.node_key(node), ahead);
        t.el.back_to(around);
    }
    for &(k, from) in &made.told.refined_levels {
        let (p, from) = (t.level_meta(k), t.meta(from));
        let what = t.el.describes(&t.el.metas.entry(from).origin);
        t.el.metas.level_is_of_a_refined(p, from, &what);
    }
    for &(b, on_behalf) in &made.told.narrowed {
        let both = (t.meta(b), on_behalf.map(|it| t.meta(it)));
        t.el.narrowed_as_told.push(both);
    }
    t.unreachable_holes();
    t.notes();
    t.solved_late();
    for it in &made.own_work {
        let whose = it.whose.as_ref().map(|(at, origin, binder)| {
            t.names
                .extend(binder.iter().map(|(x, name)| (x.0, &**name)));
            t.origin(*at, *origin)
                .reported_under(&Default::default(), None)
        });
        t.el.worked_for.push(whose);
    }
    t.large_solutions();
    if let (None, n @ 1..) = (&made.stop, made.carried.1) {
        let said = format!(
            "antt skipped a check of its own work on {n} clause(s) or case(s) here: it could not read the right side a second time, and compared each with what it first read. The kernel still checks the term"
        );
        t.el.notes.push(Note::new(
            span(tree[tree.root()].name.at),
            NoteKind::CasesNotChecked,
            said,
        ));
    }
    t.cases_of_calls();
    t.hovers();
    t.fillings();
    let mut unlisted = crate::hash::Set::new();
    for it in &made.told.waiting {
        let reason = if it.chosen {
            BlockReason::Chosen
        } else {
            t.block_reason(it.why)
        };
        let problem = t.problem(&it.sides);
        // (of the holes that it waits for, those in its own text)
        let inside = |on: &Meta| match *on {
            Meta::Blank(b) => {
                (t.holes.get(&b.0)).is_some_and(|h| span(it.at).covers(span(h.place)))
            }
            Meta::Level(_) => false,
        };
        let a_hole = |on: &Meta| matches!(on, Meta::Blank(b) if t.holes.contains_key(&b.0));
        let some = it.on.iter().any(inside);
        // (and one at a hole's very place waits for no term beside it)
        let here = |on: &Meta| matches!(on, Meta::Blank(b) if t.holes.get(&b.0).is_some_and(|h| h.place == it.at));
        let alone = it.on.iter().any(here);
        let stands = |on: &Meta| matches!(on, Meta::Blank(b) if made.told.blanks[b.0 as usize].origin == BlankOrigin::StandIn);
        // (a blank that meets a hole waits with it)
        let met = it.why == Blocked::Hole && it.on.iter().any(a_hole);
        let mut on = it.on.clone();
        // (the head, which is listed behind its arguments, is what is to be written)
        if it.why == Blocked::NotAPattern && !on.is_empty() {
            on.rotate_right(1);
        }
        on.retain(|on| (!some || inside(on) || !a_hole(on)) && !(alone && stands(on)));
        on.retain(|on| !met || a_hole(on) || stands(on));
        let kind = if it.of_a_boundary {
            EK::BoundaryMismatch
        } else {
            EK::TypeMismatch
        };
        let id = t.post(problem, it.at, (kind, None), (&on, reason));
        t.binds_its_own(id, &it.sides);
        for on in &it.demanded {
            if let Meta::Blank(b) = *on {
                let m = t.meta(b);
                t.el.metas.constraints[id.0 as usize].demanded.push(m);
            }
        }
        let waits_inside = |on: &Meta| match *on {
            Meta::Blank(b) => {
                let its = &made.told.blanks[b.0 as usize];
                its.origin == BlankOrigin::StandIn && span(it.at).covers(span(its.at))
            }
            Meta::Level(_) => false,
        };
        let some = some || it.on.iter().any(waits_inside);
        let by =
            (it.by).filter(|by| some && it.guards.is_none() && *by != it.at && t.has_faces(*by));
        if let Some(by) = by {
            let (cx, ty) = (t.root(), t.any_type());
            let origin = t.stand_in(span(by));
            let (m, nothing) = t.el.metas.fresh(&cx, t.st, ty, origin);
            t.el.metas.is_guarded_by(m, id, nothing);
            unlisted.insert(t.el.metas.shown(m));
        }
        if let Some(stand_in) = it.guards {
            let behind = made.told.blanks[stand_in.0 as usize].behind;
            let nothing = t.el.terms().add(Tm::Prf);
            let (stand_in, behind) = (t.meta(stand_in), behind.map_or(nothing, |it| t.tm(it)));
            // (a type that the term states holds its neighbors' values at its faces)
            let ts = t.el.terms();
            let mut bare = |_: &mut Reader<'_, '_>, _, it| match ts.get(it) {
                Tm::The(_, term) => Some(term),
                _ => None,
            };
            let behind = termmap::map_nodes_of_a_graph(ts, t.st, behind, false, &mut bare);
            t.el.metas.is_guarded_by(stand_in, id, behind);
        }
    }
    let listed: crate::hash::Set<_> = made.unsolved.iter().map(|it| it.open).collect();
    // (a hover makes levels of its own)
    let of_hovers = |k: &u32| !made.hovers.is_empty() && !listed.contains(&Meta::Level(*k));
    unlisted.extend(
        (0..made.told.level_blanks.len() as u32)
            .filter(of_hovers)
            .map(|k| format!("?ℓ{k}")),
    );
    let guarded: crate::hash::Set<_> = made
        .told
        .waiting
        .iter()
        .filter_map(|it| it.guards)
        .collect();
    for (b, it) in (0..)
        .map(Blank)
        .zip(&made.told.blanks)
        .filter(|it| it.1.owed)
    {
        if let (BlankOrigin::StandIn | BlankOrigin::Called { .. }, Some(ty)) = (it.origin, it.ty) {
            let listed = listed.contains(&Meta::Blank(b));
            let stand_in = t.meta(b);
            unlisted.extend((!listed).then(|| t.el.metas.shown(stand_in)));
            if let (false, Some(on)) = (guarded.contains(&b), it.waits_for) {
                t.a_check_waits(stand_in, (ty, it.at), on);
            }
            if it.failed {
                t.el.metas.has_failed(stand_in);
            }
        }
    }
    let all = (made.stop.iter()).flat_map(|first| std::iter::once(first).chain(&first.also));
    let several = made.stop.as_ref().is_some_and(|it| !it.also.is_empty());
    let (mut told, mut jobs, mut waited) = (Vec::new(), Vec::new(), Vec::new());
    for it in all {
        let Some(no) = t.refusal(it) else {
            waited.extend(it.is_late().then_some(it));
            continue;
        };
        if several && jobs.len() < MOST_JOBS {
            let mut its = t.el.jobs_for_the_words_of(&no);
            if !told.is_empty() {
                super::NfSide::are_of_later_refusals(&mut its, &jobs);
            }
            jobs.extend(its);
        }
        told.push(no);
    }
    if let Some(first) = told.first_mut() {
        t.one_of_these_fails(first);
    }
    told.iter().for_each(|it| t.left_as_expected(it));
    let mut shown = None;
    made.stop.each(&mut |it| {
        if let Held::Shown(it) = it
            && (it.0 as usize) < made.told.shown.len()
        {
            shown.get_or_insert(it);
        }
    });
    if let Some((no, shown)) = told.first().zip(shown) {
        let cx = t.cx(shown);
        t.at_holes.push((no.span, cx));
    }
    t.elims_at_terms(told.first());
    let mut end = t.root.clone();
    end.symbols = (t.under_the_line.clone()).map_or(end.symbols, |it| it.1);
    t.stands_in(&end);
    t.el.amb.opaque_fns.clear();
    let mut theirs = meta::OfHoles::default();
    for &(it, hole) in &made.told.of_holes {
        let hole = span(made.told.blanks[hole.0 as usize].at);
        match it {
            Meta::Blank(b) => theirs.metas.insert(t.meta(b), hole),
            Meta::Level(k) => theirs.levels.insert(k as usize, hole),
        };
    }
    t.el.of_holes_as_told = theirs;
    if t.el.metas.tells_what_fits && !made.told.fits.is_empty() {
        let guessed = t.guessed();
        return t.el.tell_at_the_horizon(root, t.st, guessed);
    }
    let late = !t.el.woken_failures.is_empty();
    // (a comparison of the body has waited under the `unfolding` line)
    let in_the_body = |cx: &Cx| {
        let mut failed = t.el.woken_failures.iter();
        failed.any(|it| t.el.metas.constraint(it.0).cx.assumes_as(&cx.k))
    };
    let end = (t.under_the_line.clone())
        .map(|it| it.0)
        .filter(in_the_body);
    let open = match told.is_empty() || late {
        true => {
            t.el.tell_at_the_horizon(end.as_ref().unwrap_or(root), t.st, Vec::new())
        }
        false => Ok(Vec::new()),
    };
    let leads = (made.stop.as_ref()).is_some_and(Finding::is_late);
    if several {
        match leads {
            true => super::NfSide::are_of_later_refusals(&mut jobs, &t.el.side_jobs),
            false => t.el.side_jobs.clear(),
        }
        t.el.side_jobs.extend(jobs);
    }
    match open {
        Ok(mut open) if told.is_empty() => {
            open.retain(|it| !unlisted.contains(&it.id));
            return Ok(open);
        }
        Ok(_) => {
            let at = if leads { 0 } else { told.len() };
            told.splice(
                at..at,
                waited
                    .into_iter()
                    .map(|it| plainly(it, "; its terms cannot be shown")),
            );
        }
        Err(late) => {
            for (k, failure) in late.with_the_others().into_iter().enumerate() {
                let before = told.iter().rposition(|e| e.span.end <= failure.span.start);
                let at = before.map_or(usize::from(!leads || k > 0), |it| it + 1);
                told.insert(
                    if leads && k == 0 {
                        0
                    } else {
                        at.min(told.len())
                    },
                    failure,
                );
            }
        }
    }
    t.advise(&mut told);
    let first = told.remove(0);
    Err(first.and_also(told))
}

impl<'t, 'a, 'g, 'v> Teller<'t, 'a, 'g, 'v> {
    fn new(
        el: &'t mut Elab<'a>,
        root: &Cx,
        st: &'t mut Reader<'g, 'v>,
        globals: &antt_terms::Globals,
        (made, tree, back, said): (&'t Made, &'t Tree, &'t Back<'a>, &'t [Refusal]),
    ) -> Self {
        let told = &made.told;
        let first = el.level_names.len() as u32;
        let param = |k| first + k;
        st.levels_are_open_from(first);
        let nodes = antt_text::door::open_nodes(globals, &made.shown, &param).unwrap_or_default();
        let by_blank = |hole: &'t Hole| match hole.is {
            HoleIs::Goal { blank, .. } => Some((blank.0, hole)),
            HoleIs::Unreachable(_) => None,
        };
        let at = |k| tree.at(antt_tree::syntax::TmId::new(k));
        let (mut beginnings, mut motives) = (Map::default(), crate::hash::Set::new());
        for e in (0..tree.tms()).map(antt_tree::syntax::TmId::new) {
            match tree[e] {
                antt_tree::syntax::Tm::App(_, args) => {
                    beginnings.extend(tree[args].iter().map(|it| (it.upto, e)))
                }
                antt_tree::syntax::Tm::Elim { motives: its, .. } => {
                    motives.extend(tree[its].iter().copied())
                }
                _ => {}
            }
        }
        let universe = |(k, it): (u32, &(Place, LevelOrigin, bool))| match it.1 {
            LevelOrigin::UniverseOf(b) => Some((b, k)),
            _ => None,
        };
        let mut t = Teller {
            root: Here {
                cx: root.clone(),
                levels: Default::default(),
                variables: Default::default(),
                helpers: Default::default(),
                functions: Vec::new(),
                symbols: Default::default(),
                in_a_form: false,
                header: None,
                holds: (None, holds_otherwise(tree)),
                functions_of_blanks: Default::default(),
            },
            under_the_line: None,
            above: Map::default(),
            nodes,
            contexts: Map::default(),
            unread: Map::default(),
            depths: depths_and_leaves(&told.steps),
            served_at: Default::default(),
            to_serve: Vec::new(),
            holes: made.holes.iter().filter_map(by_blank).collect(),
            metas: Map::default(),
            under_way: Vec::new(),
            origins: 0,
            to_solve: Vec::new(),
            names: told.names.iter().map(|(n, it)| (n.0, &**it)).collect(),
            beginnings,
            motives,
            universes: (0..).zip(&told.level_blanks).filter_map(universe).collect(),
            placed: (0..tree.tms())
                .map(|k| ((at(k).start, at(k).end), k))
                .collect(),
            put: Default::default(),
            decided: decided_by_matches(&told.steps),
            helpers: Map::default(),
            instead: Map::default(),
            beneath: Map::default(),
            sides: Map::default(),
            in_hand: None,
            at_holes: Vec::new(),
            lines_of_goals: Default::default(),
            lacks: false,
            el,
            st,
            made,
            tree,
            back,
            said,
        };
        for &(at, origin, _) in &told.level_blanks {
            let origin = t.level_origin(at, origin);
            t.el.metas.fresh_level(origin);
        }
        let open =
            |l: &antt_tree::ids::Level| l.params.iter().any(|it| it.0 >= antt_values::FIRST_BLANK);
        for (at, all) in told.level_lists.iter().filter(|it| it.1.iter().any(open)) {
            let all = all.iter().map(|it| t.level_of(it)).collect();
            t.el.metas.level_lists.insert(span(*at), all);
        }
        let mut solved = told.solved_levels.iter().peekable();
        for (k, _) in (0..).zip(&told.level_blanks).filter(|it| !it.1.2) {
            let to = solved.next_if(|it| it.0 == k);
            let to = to.map_or(Level::constant(0), |it| t.level_of(&it.1));
            (t.el.metas).solve_level(LevelParam(first + k), to);
        }
        t
    }

    /// The two sides that a stop was comparing, if they were handed over.
    fn compared_at(&self, stop: &antt_tree::finding::Stopped) -> Option<(Shown, Shown)> {
        let all = self.made.told.shown.len();
        (stop.comparing).filter(|it| (it.0.0.max(it.1.0) as usize) < all)
    }

    /// After the kernel's no: the comparisons that were left to it and are too long to make again.
    fn one_of_these_fails(&mut self, refusal: &mut ElabError) {
        use KernelRejected::{ElaborationMetALimit, RefusedByTheKernel};
        let Some(no) = self.made.stop.as_ref() else {
            return;
        };
        if !matches!(&no.matter, Matter::KernelRejected(RefusedByTheKernel { refused }) if refused.limit.is_none())
        {
            return;
        }
        let long = no.also.iter().skip(1).filter_map(|it| match &it.matter {
            Matter::KernelRejected(ElaborationMetALimit { stopped, .. }) => {
                Some((it.at, self.compared_at(stopped)?))
            }
            _ => None,
        });
        let (long, lines) = (Vec::from_iter(long), self.el.toks.lines(self.el.src));
        for (k, &(at, (expected, found))) in long.iter().enumerate() {
            let (cx, expected, found) = (self.cx(expected), self.val(expected), self.val(found));
            let [(expected, _), (found, _)] =
                (self.el).show_two_vals_metas_capped(&cx, self.st, None, &expected, &found);
            let before = match (k, long.len()) {
                (0, 1) => {
                    ". This comparison may be the one that does not hold; it takes too long to make again: at "
                }
                (0, _) => {
                    ". One of these comparisons may not hold; they take too long to make again: at "
                }
                _ => "; at ",
            };
            let at = crate::message::Place::range(self.el.src, &lines, span(at));
            refusal.message.append(crate::m![
                before,
                at,
                ", `",
                &found.plain(),
                "` against `",
                &expected.plain(),
                "`"
            ]);
        }
    }

    /// None: it is told at the horizon, with the other comparisons that waited.
    fn refusal(&mut self, it: &Finding) -> Option<ElabError> {
        (self.lacks, self.in_hand) = (false, it.text);
        if let Some(text) = it.text {
            self.el.in_arena(self.arena(self.back.nodes[text.ix()].0));
        }
        let placed = self.node(it.at).is_some() || it.text.is_some();
        for &b in &it.decided {
            let (m, by) = (self.meta(b), self.made.told.blanks[b.0 as usize].solved_at);
            (by.into_iter()).for_each(|by| self.el.metas.note_solved_at(m, span(by)));
            self.el.decided_as_told.push((span(it.at), m));
        }
        self.arrive_at(it.at);
        let mut told = match &it.matter {
            // (the session words it, from what is left here)
            Matter::KernelRejected(KernelRejected::ElaborationMetALimit { stopped, .. }) => {
                if let Some(doing) = stopped.doing.and_then(|it| self.doing(it)) {
                    let doing = std::rc::Rc::new(tactics::Doing(doing));
                    self.el
                        .deciding_from_here_on(|| super::Deciding::Tactic(doing));
                }
                let both = self.compared_at(stopped);
                if let (Some((expected, actual)), Some(sink)) = (both, self.el.comparing.clone()) {
                    let (cx, expected, actual) =
                        (self.cx(expected), self.val(expected), self.val(actual));
                    let [(expected, mut metas), (actual, more)] =
                        (self.el).show_two_vals_metas(&cx, self.st, &expected, &actual);
                    metas.extend(more);
                    let shown = super::ShownComparison {
                        expected: expected.plain(),
                        actual: actual.plain(),
                        legend: self.el.whose(&metas),
                    };
                    let again = stopped.again.map(span);
                    if (stopped.with_blanks || again.is_some()) && !self.lacks {
                        let (own, expected) = (shown.actual.clone(), shown.expected.clone());
                        sink.by_then.replace(Some((own, expected, again)));
                    }
                    sink.shown.replace((!self.lacks).then_some(shown));
                    if let Some((one, other, given)) = stopped.computing {
                        let (cx, one, other) = (self.cx(one), self.val(one), self.val(other));
                        let both =
                            (self.el).show_two_vals_metas_capped(&cx, self.st, None, &one, &other);
                        use crate::message::Part::Term;
                        if let [(Term(a), _), (Term(b), _)] = &both
                            && !std::mem::take(&mut self.lacks)
                        {
                            sink.failed.replace(Some(crate::elab::FailedAttempt {
                                calls: [a, b].map(|it| (**it).clone()),
                                again,
                                given,
                            }));
                        }
                    }
                }
                let leads = self.made.stop.as_ref() == Some(it);
                let stands_in = ElabError::new(EK::CannotInfer, span(it.at), "");
                return leads.then(|| self.guessing_at_the_stop(stopped.doing, stands_in));
            }
            Matter::OfAMatch {
                whole: Some(whole),
                code,
                ..
            } => {
                let mut told = self.of_a_match(&whole.0, None);
                if *code != of_match::code_and_kind(&whole.0.case.taken.why).0 {
                    told = self.left_to_a_tactic(told);
                }
                said::hinted(self, it, told)
            }
            Matter::ByATactic { answer, .. } => {
                let told = self.by_a_tactic(*answer, it.open);
                self.lacks = false;
                said::hinted(self, it, told)
            }
            _ => match words::worded(self, it) {
                // (no text says whose it is: its place does)
                Some(told) if !placed => ElabError { arena: 0, ..told },
                Some(told) => told,
                None if self.lacks => {
                    self.el.woken_failures.pop();
                    plainly(it, "")
                }
                None => return None,
            },
        };
        // (the kind is the core's: a host may give several texts one place, and the words may have found another)
        // (words that blame antt go on as they are: the telling notes them, and keeps the core's refusal)
        let its_own = told.blames_antt() || matches!(it.matter, Matter::BySession(_));
        if self.lacks || told.kind != words::kind(it.kind()) && !its_own {
            let text = self.el.written_briefly(span(it.at));
            let at = if text.is_empty() {
                text
            } else {
                format!(", at `{text}`")
            };
            told = plainly(it, &format!("{at}; its terms cannot be shown"));
        }
        let mut told = self.asides(it, told);
        if let Some(text) = it.text {
            told = self.of_a_member(text, told);
            told = told.came_out_of(self.back.nodes[text.ix()].0);
        }
        Some(match it.open {
            Some(Meta::Blank(b)) => told.about(self.meta(b)),
            Some(Meta::Level(k)) => told.about_a_level(self.level_meta(k)),
            None => told,
        })
    }

    // ---- names and places

    fn arena(&self, number: u32) -> &'a Ast {
        let mut all = self.back.decls.iter().map(|it| &it.ast);
        all.find(|it| it.tree() == number).unwrap_or(self.el.ast)
    }

    /// The node at this place, whose arena is in hand from now on.
    pub fn node(&mut self, at: Place) -> Option<TmRef> {
        let in_hand = self
            .in_hand
            .filter(|e| self.tree.at(*e) == at)
            .map(|e| e.ix());
        let placed = || self.placed.get(&(at.start, at.end)).copied();
        let (arena, node) = self.back.nodes[in_hand.or_else(placed)?];
        self.el.in_arena(self.arena(arena));
        Some(node)
    }

    pub fn root(&self) -> Cx {
        self.root.cx.clone()
    }

    /// What the kernel said.
    pub fn said(&self, it: antt_tree::finding::Said) -> &'t Refusal {
        &self.said[it.0 as usize]
    }

    pub fn tok(&self, x: Var) -> TokIx {
        self.back.vars[x.ix()]
    }

    fn own_con(&self, d: DeclId, k: u32) -> &'t str {
        let tree = self.tree;
        match tree[d].kind {
            DeclKind::Data { cons, .. } => tree.name(tree[cons][k as usize].name.name),
            _ => "_",
        }
    }

    fn spelled(&self, n: Sym) -> &'t str {
        self.names.get(&n.0).copied().unwrap_or("_")
    }

    /// Its bare name.
    pub fn text(&self, it: Thing) -> String {
        match it {
            Thing::Decl(_) | Thing::OwnCon(..) => {
                antt_text::names::bare(&self.declared_as(it)).into()
            }
            _ => self.declared_as(it),
        }
    }

    /// [`Self::text`], behind the named blocks in which it is declared.
    pub(super) fn declared_as(&self, it: Thing) -> String {
        let tree = self.tree;
        match it {
            Thing::Item(g) | Thing::Field(g, _) => self.el.name_of_the_row(GlobalId(g.0)).into(),
            Thing::Decl(d) => tree.name(tree[d].name.name).into(),
            Thing::OwnCon(d, k) => self.own_con(d, k).into(),
            Thing::Var(x) => tree.name(tree[x].name).into(),
            Thing::Written(at) => self.el.written_at(span(at)).into(),
            Thing::Text(n) | Thing::Label(n, _) => tree.name(n).into(),
            Thing::Bare(n) | Thing::Implicit(n) | Thing::Instance(n) => self.spelled(n).into(),
            Thing::Position(k) => k.to_string(),
            Thing::None => "_".into(),
        }
    }

    /// An item by its row; anything else bare.
    pub fn named(&self, it: Thing) -> NamedItem {
        match it {
            Thing::Item(g) => self.el.named_by_its_row(GlobalId(g.0)),
            Thing::Var(x) => self.el.named_at(self.tok(x)),
            Thing::Written(_) => self.el.named_so(&self.text(it), None),
            Thing::Implicit(_) | Thing::Instance(_) => self.el.named_implicit(&self.binder(it)),
            Thing::Label(_, instance) => {
                (self.el.named_bare(&self.text(it), None)).of_an_instance(instance)
            }
            Thing::Position(_) => self.el.label_named(&self.text(it)),
            _ => self.el.named_bare(&self.text(it), None),
        }
    }

    pub fn binder(&self, it: Thing) -> ImplicitBinder {
        ImplicitBinder {
            name: self.text(it),
            instance: matches!(it, Thing::Instance(_)),
        }
    }

    fn kernel_name(&self, text: &str) -> Name {
        match text {
            "_" => self.el.anon(),
            _ => self.el.terms().name(text),
        }
    }

    // ---- terms and contexts

    /// The term of this number, over the core's context, with our metavariables.
    fn term(&mut self, number: u32) -> TmId {
        let Some(&Some(t)) = self.nodes.get(number as usize) else {
            // (what was too long to read is left out of the words, which stand)
            self.lacks |= number != u32::MAX;
            if self.el.metas.left_out.is_none() {
                let (any, origin) = (self.any_type(), self.stand_in(Span::default()));
                let m = self.el.metas.fresh(&self.root.cx, self.st, any, origin).0;
                self.el.metas.is_not_owed(m);
                self.el.metas.left_out = Some(m);
            }
            return self.st.left_out();
        };
        let t = self.with_metas(t);
        subjects_in_place(self.el.terms(), self.st, t)
    }

    fn with_metas(&mut self, t: TmId) -> TmId {
        let ts = self.el.terms();
        let (mut met, mut helper, mut others) = (Vec::new(), false, Vec::new());
        let some = !self.el.where_names.is_empty();
        ts.for_each_reachable(&[t], |_, node| {
            helper |= matches!(node, Tm::Def(d, _) if self.helpers.contains_key(&d.0));
            if let (Tm::Def(d, _), true) = (node, some) {
                others.push(d);
            }
            if let Tm::Meta(MetaId(m @ FIRST_BLANK..)) = node {
                met.push(m - FIRST_BLANK);
            }
        });
        for d in others {
            helper |= self.a_helper_out_of_view(d);
        }
        if met.is_empty() && !helper {
            return t;
        }
        met.sort_unstable();
        met.into_iter().for_each(|b| _ = self.meta(Blank(b)));
        put_metas(
            ts,
            self.st,
            t,
            &mut self.put,
            (&self.metas, &self.helpers, &self.instead),
        )
    }

    fn eval(&mut self, here: &Here, t: TmId) -> Val {
        let t = self.moved(here, t);
        let (ts, v, mut head) = (self.el.terms(), here.cx.k.lazy(self.st, t), t);
        while let Tm::App(f, _) = ts.get(head) {
            head = f;
        }
        // (what a type is shows at sight)
        match ts.get(head) {
            Tm::Def(..) | Tm::DataTy(..) | Tm::RecordTy(..) => self.st.m.open(v),
            _ => v,
        }
    }

    /// `t`, a term over the core's context, as one over ours.
    fn moved(&mut self, here: &Here, t: TmId) -> TmId {
        let (theirs, ours) = (here.levels.len() as u32, here.cx.lvl().0);
        let ts = self.el.terms();
        let t = match theirs == ours {
            true => t,
            false => termmap::map_vars_of_a_graph(ts, self.st, t, &mut |_, under, i| {
                let level = here.levels[termmap::level_if_free(theirs, under, i)? as usize];
                Some(ts.add(Tm::Var(Ix(ours - 1 - level + under))))
            }),
        };
        let written = |level: &u32| here.cx.writable_at_levels(ts, &[Some(*level)])[0].is_some();
        let level = here.holds.0.filter(|it| !here.holds.1 && written(it));
        let t = level.map_or(t, |level| as_assumed(ts, self.st, t, ours - 1 - level));
        let lets = &here.functions_of_blanks;
        if lets.is_empty() {
            return t;
        }
        termmap::map_nodes_of_a_graph(ts, self.st, t, false, &mut |_, under, node| {
            let (m, at) = open_at(ts, node, ours + under)?;
            let fits = |it: &&(u32, Rc<OpenAt>)| it.1.0 == m && at.starts_with(&it.1.1);
            let var = |level: u32| ts.add(Tm::Var(Ix(ours + under - 1 - level)));
            let applied = |(level, its): &(u32, Rc<OpenAt>)| {
                (at[its.1.len()..].iter()).fold(var(*level), |f, &x| ts.add(Tm::App(f, var(x))))
            };
            let named = lets.iter().filter(fits).last().filter(|it| written(&it.0));
            Some(named.map_or(node, applied))
        })
    }

    fn here(&mut self, at: Context) -> Here {
        self.here_but(at, &[])
    }

    /// `dead`: the core's levels, rising, whose types are not to be read.
    fn here_but(&mut self, at: Context, dead: &[u32]) -> Here {
        let (steps, mut fronts) = (&self.made.told.steps, vec![0]);
        for &level in dead {
            let (front, next) = (fronts[fronts.len() - 1], self.unread.len() as u32 + 1);
            fronts.push(*self.unread.entry((front, level)).or_insert(next));
        }
        let key = |t: &Self, k: u32| {
            (
                k,
                fronts[dead.partition_point(|d| *d < t.depths[k as usize].0)],
            )
        };
        let (mut todo, mut next) = (Vec::new(), at);
        let mut here = loop {
            let Some(k) = next else {
                break self.root.clone();
            };
            match self.contexts.get(&key(self, k)) {
                Some(known) => break known.clone(),
                None => todo.push(k),
            }
            next = steps[k as usize].0;
        };
        while let Some(k) = todo.pop() {
            let after = todo.last().map(|next| &steps[*next as usize].1);
            let level = here.levels.len() as u32;
            let unread = dead.binary_search(&level).is_ok();
            let how = (unread, self.decided.contains(&k));
            here = self.step(here, &steps[k as usize].1, after, how);
            // (a kept context copies its lists' spines, one pointer for 64 entries)
            self.st.step_by(u64::from(level / 64));
            self.st.m.holds_beside(level as usize / 2);
            self.contexts.insert(key(self, k), here.clone());
        }
        if let Some(leaf) = at.and_then(|k| self.depths[k as usize].1)
            && let (leaf, front @ 1..) = key(self, leaf)
            && self.served_at.insert((leaf, front))
        {
            let below: Rc<[u32]> =
                dead[..dead.partition_point(|d| *d < self.depths[leaf as usize].0)].into();
            let at = |it: Shown| self.made.told.shown[it.0 as usize].1;
            let its =
                |it: &&[Shown; 2]| at(it[0]).and_then(|k| self.depths[k as usize].1) == Some(leaf);
            let its = Vec::from_iter(
                self.made
                    .told
                    .served
                    .iter()
                    .filter(its)
                    .map(|it| (*it, below.clone())),
            );
            self.to_serve.extend(its);
        }
        here
    }

    fn step(
        &mut self,
        mut here: Here,
        step: &Step<u32>,
        after: Option<&Step<u32>>,
        (unread, decided): (bool, bool),
    ) -> Here {
        let ours = |here: &Here, level: u32| Lvl(here.levels[level as usize]);
        let written = |t: &Self, x: Var| {
            let tok = t.tok(x);
            (t.el.binder_name(tok), t.el.binder_id(tok))
        };
        let cx = here.cx.clone();
        match *step {
            Step::Bind {
                var,
                name,
                ty,
                value,
                stated,
                inserted,
            } => {
                let stated = (stated && !unread).then(|| self.term(ty));
                let stated = stated.map(|it| self.moved(&here, it));
                let shown = self.kernel_name(self.spelled(name));
                let node = self.nodes.get(ty as usize).copied().flatten();
                let a_sort = |t| {
                    matches!(
                        self.el.terms().get(t),
                        Tm::IType | Tm::CofType | Tm::PrfType(_)
                    )
                };
                // (a blank that is under way is not come back to)
                let reads = |t| {
                    let mut not = self.el.terms().get(t) == Tm::Prf;
                    let under_way = |m: u32| {
                        m.checked_sub(FIRST_BLANK)
                            .is_none_or(|b| self.under_way.contains(&b))
                    };
                    (self.el.terms()).for_each_reachable(&[t], |_, it| {
                        not |= matches!(it, Tm::Meta(MetaId(m)) if under_way(m))
                    });
                    !not
                };
                let untold = unread && !node.is_some_and(a_sort);
                let reads = untold && node.is_some_and(reads);
                let (ty, value) = match untold {
                    true if reads => {
                        let ty = self.term(ty);
                        (self.eval(&here, ty), None)
                    }
                    true => (self.any_type(), None),
                    false => {
                        let (ty, value) = (self.term(ty), value.map(|it| self.term(it)));
                        (self.eval(&here, ty), value)
                    }
                };
                let function = match after {
                    Some(&Step::Mark(Mark::Function { level, decl })) => {
                        (level == here.levels.len() as u32).then_some(decl)
                    }
                    _ => None,
                };
                // (a recursive field, in a face of its constructor)
                let no_entry = unread && node.is_some_and(|ty| self.el.terms().get(ty) == Tm::Prf);
                here.cx = match (value, var.map(|x| written(self, x)), function) {
                    (Some(value), named, _) => {
                        let value = self.moved(&here, value);
                        let v = match decided {
                            true => cx.k.eval(self.st, value),
                            false => self.st.put_off(cx.k.env(), value),
                        };
                        match named {
                            Some((x, id)) if decided => cx.define(self.st, x, id, ty, v),
                            Some((x, id)) => {
                                let of = a_blank_under_lambdas(self.el.terms(), value, cx.lvl().0);
                                // (put off, so that an application prints the let's name)
                                let env = cx.k.env();
                                let v = of.as_ref().map_or(v, |it| self.st.put_off(env, it.0));
                                if let Some((_, it)) = of {
                                    here.functions_of_blanks.push((cx.lvl().0, it.into()));
                                }
                                cx.define_shown(self.st, x, id, ty, v, value, stated)
                            }
                            None if decided => cx.define_hidden(self.st, shown, ty, v),
                            None => {
                                let (ty_tm, definition) = (None, Some(value));
                                let so = super::AsElaborated {
                                    ty: ty_tm,
                                    definition,
                                };
                                let inner = cx.define_hidden_as(self.st, shown, ty, v, so);
                                let (ts, forms) = (self.el.terms(), self.el.unfolds.as_ref());
                                match forms.is_some_and(|it| it.named_in(ts, &[value])) {
                                    true => inner.with_the_whole(cx.lvl(), value),
                                    false => inner,
                                }
                            }
                        }
                    }
                    _ if matches!(node.map(|it| self.el.terms().get(it)), Some(Tm::PrfType(_))) => {
                        cx.with_kernel(cx.k.bind(self.st, shown, ty))
                    }
                    (None, _, Some(decl)) => self.bind_function(&mut here, decl, ty),
                    (None, Some(_), _) if no_entry => cx.bind_hidden(self.st, shown, ty),
                    (None, Some((x, id)), _) => cx.bind_written(self.st, x, id, shown, ty, None),
                    (None, None, _) if inserted => {
                        let it =
                            (self.el.toks).passed_over(self.spelled(name), None, Span::default());
                        cx.bind_id(self.st, shown, self.el.binder_id(it), ty)
                    }
                    (None, None, _) => cx.bind_hidden(self.st, shown, ty),
                };
                if unread {
                    here.cx = here.cx.leaving_behind([cx.lvl()]);
                    // (a goal lists nothing at a type that it does not have)
                    if untold && !reads {
                        here.cx = here.cx.displaying([cx.lvl()], [], []);
                    }
                    if let Some((x, id)) = var.filter(|_| no_entry).map(|x| written(self, x)) {
                        here.cx = here.cx.bind_phantom(id, (x != self.el.anon()).then_some(x));
                    }
                }
                if let Some(names) = var
                    .map(|x| self.behind_a_star(x, ty))
                    .filter(|it| !it.is_empty())
                {
                    here.cx = here.cx.claiming(names, None);
                }
                if let Some(skeleton) = var.and_then(|x| self.of_a_field(x)) {
                    here.cx = here.cx.clone().read_by(cx.lvl(), &skeleton);
                }
                here.levels.push(cx.lvl().0);
                if value.is_none() {
                    here.variables.push(cx.lvl().0);
                }
            }
            Step::Rename { var, level } => {
                let (x, id) = written(self, var);
                here.cx = cx.alias(ours(&here, level), x, id);
            }
            Step::Solved { var, term, ty } => {
                let ((x, id), term, ty) = (written(self, var), self.term(term), self.term(ty));
                let (v, ty) = (self.eval(&here, term), self.eval(&here, ty));
                here.cx = cx.define(self.st, x, id, ty, v);
            }
            Step::NoEntry { var } => {
                let (x, id) = written(self, var);
                here.cx = cx.bind_phantom(id, (x != self.el.anon()).then_some(x));
            }
            Step::OutOfReach { var } => {
                let level = cx.slot(written(self, var).1).flatten().map(|it| it.0);
                here.cx = cx.displaying([], level, []);
            }
            Step::Assume { face } => {
                let face = self.term(face);
                let face = self.moved(&here, face);
                let first = cx.lvl().0 == 0 && cx.assumed.is_empty() && !here.in_a_form;
                match first.then(|| self.under_the_line(face)).flatten() {
                    Some(under) => (here.cx, here.symbols) = under,
                    None => {
                        let ts = self.el.terms();
                        for part in antt_text::copy::conjuncts(ts, face) {
                            match ts.get(part) {
                                Tm::Var(i) => {
                                    let it = Some(cx.lvl().0 - 1 - i.0);
                                    let another = here.holds.0.is_some_and(|was| Some(was) != it);
                                    here.holds = (it, here.holds.1 || another);
                                }
                                Tm::CofEq(..) => here.holds.1 = true,
                                _ => {}
                            }
                        }
                        here.cx = self.assuming(&cx, face)
                    }
                }
            }
            Step::Mark(Mark::Form) => here.in_a_form = true,
            Step::Mark(Mark::Header(k)) => here.header = Some(k as usize),
            Step::Mark(Mark::Helper { decl, call }) => self.helper(&mut here, decl, call),
            Step::Mark(Mark::Opened {
                decl,
                value,
                ty,
                ref fields,
            }) => self.an_open_line(&here, decl, [value, ty], fields),
            Step::Mark(ref mark) => here.cx = self.marked(&here, mark),
        }
        here
    }

    /// For an entry whose type is not told.
    fn any_type(&mut self) -> Val {
        let zero = self.st.m.level_nat(0);
        self.st.m.universe_at(zero)
    }

    /// A `where` function is shown through, as a metavariable that is solved.
    fn helper(&mut self, here: &mut Here, decl: DeclId, call: u32) {
        let Some(&Some(call)) = self.nodes.get(call as usize) else {
            return;
        };
        let (ts, depth, mut at) = (self.el.terms(), here.cx.lvl().0, Vec::new());
        let mut head = call;
        while let Tm::App(f, a) = ts.get(head) {
            at.push(match ts.get(a) {
                Tm::Var(i) => meta::SpineAt::Var(here.levels[here.levels.len() - 1 - i.0 as usize]),
                Tm::Prf => meta::SpineAt::Prf,
                _ => return,
            });
            head = f;
        }
        at.reverse();
        let (def, closed) = match ts.get(head) {
            Tm::The(ty, body) => {
                let both = [ty, body].map(|t| self.with_metas(t));
                if both
                    .iter()
                    .any(|t| super::names_a_variable(ts, *t, FIRST_BLANK))
                {
                    return;
                }
                (None, both)
            }
            Tm::Def(d, _) => {
                let body = self.el.def_body_read(d).and_then(|it| it.term());
                let Some((its, body)) = self.el.def_read(d).zip(body) else {
                    return;
                };
                (Some(d), [its.ty, body].map(|t| self.with_metas(t)))
            }
            _ => return,
        };
        let scoped = self.back.decls[decl.ix()];
        let ScopedKind::Function { name: tok, ty, .. } = scoped.kind else {
            return;
        };
        let (name, site) = (self.el.text(tok).to_string(), self.el.toks.span(tok));
        let closed = meta::ClosedDefinition::as_told(closed, at, depth);
        let origin = Origin::Lifted {
            name: name.clone(),
            site,
        };
        let lifted = (self.el.metas).define_closed(&here.cx, self.st, closed, origin);
        self.helpers.extend(def.map(|d| (d.0, lifted.meta)));
        let around = self.el.in_arena(&scoped.ast);
        let telescope = self.el.skeleton(ty);
        self.el.back_to(around);
        let once = self
            .el
            .where_names
            .iter()
            .filter(|it| ***it == *name)
            .count()
            <= 1;
        let it = super::lift::WhereFn {
            name,
            lifted,
            determined: (self.of_a_helper(decl)).unwrap_or(vec![How::UNKNOWN; telescope.len()]),
            telescope,
            at: tok,
            shown_from: (once && self.el.toks.generated(tok).is_none()).then_some(depth),
        };
        here.helpers.insert(tok, it);
    }

    /// As [`Self::helper`], for one of the group's that no context tells of. Whether `d` is one.
    fn a_helper_out_of_view(&mut self, d: antt_terms::syntax::DefId) -> bool {
        self.st.m.meter.probe();
        use antt_text::names::{Made, Segment, segments};
        #[expect(clippy::disallowed_methods, reason = "the group's own items")]
        let own = self
            .st
            .g
            .tail()
            .contains(&antt_terms::globals::ItemRef::Def(d));
        let Some(its) = self
            .el
            .def_read(d)
            .filter(|_| own && !self.helpers.contains_key(&d.0))
        else {
            return false;
        };
        let body = self.el.def_body_read(d).and_then(|it| it.term());
        let bound = segments(its.name).rev().nth(1) == Some(Segment::Made(Made::Where));
        let Some(body) = body.filter(|_| bound) else {
            return false;
        };
        let closed = [its.ty, body].map(|t| self.with_metas(t));
        let closed = meta::ClosedDefinition::as_told(closed, Vec::new(), 0);
        let name = its.name.rsplit('.').next().unwrap_or_default().to_string();
        let (origin, root) = (
            Origin::Lifted {
                name,
                site: Span::default(),
            },
            self.root(),
        );
        let lifted = (self.el.metas).define_closed(&root, self.st, closed, origin);
        self.helpers.insert(d.0, lifted.meta);
        true
    }

    /// How the implicit places of a `where` function are determined.
    fn of_a_helper(&self, decl: DeclId) -> Option<Vec<Option<How>>> {
        let told = self.made.told.determined.iter().find(|it| it.0 == decl);
        told.map(|it| crate::trees::rows::old_determined(&it.1))
    }

    fn the_forms_that_were_put(&mut self) {
        use antt_text::names::Made;
        let (el, first) = (&*self.el, self.declared_as(Thing::Decl(self.tree.root())));
        let owner = format!("{}{first}", el.seen.prefix());
        let plan = |name: String| {
            let entry = el.seen.definition_met(&name)?;
            let (ty, body) = (el.def_read(entry)?.ty, el.def_body_read(entry)?.term());
            Some(super::unfold::Plan {
                entry,
                name,
                ty,
                body,
            })
        };
        let most = self.tree.tms() as u32;
        let names = (1..=most).map(|k| Made::Form(k).below(&owner));
        let both = names.flat_map(|it| [Made::Unfolding.below(&it), it]);
        let plans = both.filter_map(plan).collect();
        self.el.unfolds = Some(super::unfold::Lifts::as_put(plans));
    }

    /// The sealed definitions that the text names up to the refusal, those that it unfolds, and those whose bodies were read.
    fn what_the_text_mentions(&mut self) {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let (tree, until) = (self.tree, self.made.stop.as_ref().map(|it| it.at.end));
        let in_a_body = until.filter(|_| tree.decls() == 1);
        let mut lines =
            Vec::from_iter((0..tree.decls()).map(|d| tree[DeclId::new(d)].sealing.unfolding));
        let (mut named, mut has_forms) = (Vec::new(), false);
        // (the instances in scope are listed in the tree, and are no part of the text)
        let mut listed = crate::hash::Set::new();
        let lists =
            (tree.instances.iter()).flat_map(|it| tree[it.above_blocks].iter().chain([&it.here]));
        for &name in lists.flat_map(|it| tree[it.names].iter().chain(&tree[it.not_admitted])) {
            tree.walk(name, |it| listed.insert(it));
        }
        for e in (0..tree.tms())
            .map(Node::new)
            .filter(|it| !listed.contains(it))
        {
            match tree[e] {
                Text::Global(g, _) | Text::FromOutside(g) => named.push((tree.at(e), g)),
                Text::Unfold(names, _) => {
                    has_forms = true;
                    lines.push(names);
                }
                _ => {}
            }
        }
        if has_forms {
            self.the_forms_that_were_put();
        }
        named.retain(|it| in_a_body.is_none_or(|end| it.0.start <= end));
        named.sort();
        for (_, g) in named {
            if let super::KernelRef::Sealed(c) = self.el.seen.row(GlobalId(g.0)).kernel {
                self.el.met_sealed(c);
            }
        }
        for it in lines.into_iter().flat_map(|line| &tree[line]) {
            if let Some(c) = self.el.seen.row(GlobalId(it.item.0)).opens_by() {
                let its = self.el.guard_of(c);
                (self.el.named_to_unfold).extend(its.iter().map(|d| (*d, c, span(it.at))));
            }
        }
        let refused = self.made.stop.is_some();
        for &(found, at, [head, binder]) in self.made.told.looked_up.iter().filter(|_| refused) {
            let (cx, found, state) = (self.cx(found), self.tm(found), self.el.signature_state);
            self.arrive_at(at);
            let of = (self.head_name(head, at), self.binder(binder));
            let mut all = Vec::new();
            (self.el.terms()).for_each_reachable(&[found], |_, it| {
                all.extend(if let Tm::Def(d, _) = it {
                    Some(d)
                } else {
                    None
                })
            });
            for d in all {
                let row = self.el.seen.row_of_kernel(&[super::KernelRef::Sealed(d)]);
                if row.is_some_and(|it| it.instance) {
                    self.el.met_sealed(d);
                }
            }
            self.el.was_looked_up(&cx, (found, span(at)), of);
            self.el.signature_state = state;
        }
        let read = self.made.told.bodies_read.iter().map(|d| DefId(*d));
        self.el.bodies_read.list().1.extend(read.clone());
        self.el.read_in_the_run.list().1.extend(read);
    }

    fn clauses_and_cases(&mut self) {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let tree = self.tree;
        if self.made.told.waiting.is_empty() {
            return;
        }
        for d in (0..tree.decls()).map(DeclId::new) {
            // (a `where` function's clause is no case of the match around it)
            let of_the_group = d == tree.root()
                || matches!(tree[tree.root()].kind, DeclKind::Mutual(all) if tree[all].contains(&d));
            if let DeclKind::Function { clauses, .. } = tree[d].kind
                && (of_the_group || clauses.len() > 1)
            {
                (tree[clauses].iter()).for_each(|c| self.el.metas.a_clause_is_read(span(c.at)));
            }
        }
        for e in (0..tree.tms()).map(Node::new) {
            if let Text::Elim { cases, .. } = tree[e] {
                for it in &tree[cases] {
                    let (start, end) = (tree.pat_at(it.pat).start, tree.at(it.body).end);
                    self.el.metas.a_clause_is_read(Span { start, end });
                }
            }
        }
    }

    fn an_open_line(&mut self, here: &Here, line: DeclId, [value, ty]: [u32; 2], fields: &[u32]) {
        let tree = self.tree;
        let DeclKind::Open { value: text, .. } = tree[line].kind else {
            unreachable!("an open line")
        };
        let ScopedKind::Open { names, .. } = &self.back.decls[line.ix()].kind else {
            unreachable!("an open line")
        };
        let clauses = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
            DeclKind::Function { clauses, .. } => &tree[clauses],
            _ => &[],
        });
        let Some(clause) = { clauses }.find(|c| tree[c.wheres].contains(&line)) else {
            return;
        };
        let (mut whole, mut blocks) = (span(clause.at), vec![clause.wheres]);
        whole.end = whole.end.max(tree.at(text).end);
        while let Some(block) = blocks.pop() {
            for &g in &tree[block] {
                if let DeclKind::Function { clauses, .. } = tree[g].kind {
                    whole.end = tree[clauses]
                        .iter()
                        .fold(whole.end, |end, c| end.max(c.at.end));
                    blocks.extend(tree[clauses].iter().map(|c| c.wheres));
                }
            }
        }
        let (lacked, value, ty) = (
            std::mem::take(&mut self.lacks),
            self.term(value),
            self.term(ty),
        );
        let its_own = self.el.labels_from_a_name(value).len();
        let labels = |field: &u32| {
            let field = self.term(*field);
            Vec::from_iter(self.el.labels_from_a_name(field).into_iter().skip(its_own))
        };
        let names = names
            .iter()
            .map(|it| it.name)
            .zip(fields.iter().map(labels))
            .collect();
        let value = (
            self.moved(here, value),
            here.cx.lvl().0,
            self.eval(here, ty),
        );
        if !std::mem::replace(&mut self.lacks, lacked) {
            let clause = whole;
            (self.el.opened_in_clauses).push(super::OpenedInAClause {
                clause,
                value,
                names,
            });
        }
    }

    /// The implicit places of a field of the record that is being declared.
    fn of_a_field(&mut self, x: Var) -> Option<Vec<Option<ImplicitBinder>>> {
        let DeclKind::Record { fields, .. } = self.tree[self.tree.root()].kind else {
            return None;
        };
        let ty = self.tree[fields].iter().find(|f| f.var == x)?.ty;
        let skeleton = self.el.skeleton(self.back.nodes[ty.ix()].1);
        skeleton.iter().any(Option::is_some).then_some(skeleton)
    }

    /// The names that `open x use *` under this field may bring, as far as the declarations show them.
    fn behind_a_star(&mut self, x: Var, ty: Val) -> Vec<Name> {
        let (tree, ts, mut all) = (self.tree, self.el.terms(), Vec::new());
        let DeclKind::Record { fields, lines, .. } = tree[tree.root()].kind else {
            return all;
        };
        let line = tree[fields]
            .iter()
            .zip(&tree[lines])
            .find(|it| it.0.var == x);
        let star = line
            .and_then(|it| it.1.opened)
            .is_some_and(|it| it.1.is_empty());
        let mut todo = match star.then(|| view(self.st, ty)) {
            Some(View::Record { id, .. }) => vec![id],
            _ => Vec::new(),
        };
        while let Some(id) = todo.pop() {
            let fields = self.el.record_read(id).expect("admitted").fields;
            for k in 0..fields.len() {
                let (label, mut ty) = ts.field(fields, k);
                all.push(label);
                if self.el.seen.field_is_opened(id, k) == Some(true) {
                    let listed = self.el.seen.lends(id, k);
                    all.extend(listed.iter().map(|it| ts.name(&it.name)));
                    while let Tm::App(head, _) = ts.get(ty) {
                        ty = head;
                    }
                    if let (Tm::RecordTy(next, _), []) = (ts.get(ty), listed) {
                        todo.push(next);
                    }
                }
            }
        }
        all
    }

    fn bind_function(&mut self, here: &mut Here, decl: DeclId, ty: Val) -> Cx {
        let cx = &here.cx;
        let scoped = self.back.decls[decl.ix()];
        let ScopedKind::Function { name, ty: text, .. } = &scoped.kind else {
            unreachable!("a function")
        };
        let around = self.el.in_arena(&scoped.ast);
        let skeleton = self.el.skeleton(*text);
        self.el.back_to(around);
        let (tree, root) = (self.tree, self.tree.root());
        let member = match tree[root].kind {
            DeclKind::Mutual(all) => tree[all].iter().position(|it| *it == decl),
            _ => (decl == root).then_some(0),
        };
        let row = member.and_then(|k| self.made.rows.get(k));
        let how = row.map(|it| crate::trees::rows::old_determined(&it.determined));
        let how = how.or_else(|| self.of_a_helper(decl));
        let how = how.filter(|it| it.len() >= skeleton.len());
        let mut told = how.map_or(Vec::new(), |it| {
            super::determined::told_among_the_last(&it, skeleton.len())
        });
        // (what gets smaller at a call is read off the call's text, so a print writes each implicit argument on which a clause matches)
        if let DeclKind::Function { clauses, .. } = tree[decl].kind {
            use antt_tree::syntax::{ArgPat, Pat};
            let lists = tree[clauses].iter().filter_map(|it| it.pats);
            for pat in lists.flat_map(|it| &tree[it]) {
                if let ArgPat::Named(label, p) = *pat
                    && !matches!(tree[p], Pat::Var(_) | Pat::Blank)
                    && let name = tree.name(label.label.name)
                    && let Some(k) = (skeleton.iter())
                        .position(|it| it.as_ref().is_some_and(|it| it.name == name))
                    && let Some(told) = told.get_mut(k)
                {
                    *told = super::determined::Told::BY_NONE;
                }
            }
        }
        let DeclKind::Function { ty: mut rest, .. } = tree[decl].kind else {
            unreachable!("a function")
        };
        let mut arguments = Vec::new();
        while let antt_tree::syntax::Tm::Pi(binders, cod) = tree[rest] {
            let named = tree[binders].iter().flat_map(|b| &tree[b.vars]);
            arguments.extend(named.map(|x| self.kernel_name(tree.name(tree[*x].name))));
            rest = cod;
        }
        let cx = cx.before_a_match(arguments.into_iter());
        let shown = self.el.name_in_hand(*name);
        let bound = cx.bind_function(self.st, shown, ty, &skeleton, &told);
        let it = (*name, cx.lvl(), skeleton, bound.k.entries(), told);
        self.el.were_in_hand.push(it.clone());
        here.functions.push(it);
        bound.leaving_behind([cx.lvl()])
    }

    /// The root under `face`, if that is the symbols of the `unfolding` line.
    fn under_the_line(&mut self, face: TmId) -> Option<(Cx, super::LineSymbols)> {
        let ts = self.el.terms();
        let (mut symbols, mut only) = (Vec::new(), true);
        ts.for_each_reachable(&[face], |_, node| match node {
            Tm::CofSym(d) => symbols.push(d),
            Tm::CofAnd(..) => {}
            _ => only = false,
        });
        let segments = |name| Vec::from_iter(antt_text::names::segments(name));
        symbols.sort_by_cached_key(|d| self.el.def_read(*d).map(|it| segments(it.name)));
        if only && self.under_the_line.is_none() {
            let under = self
                .el
                .under_symbols(&self.root.cx, self.st, &mut symbols)?;
            self.under_the_line = Some((under, self.el.body_symbols.borrow().clone()));
        }
        self.under_the_line.clone().filter(|_| only)
    }

    fn assuming(&mut self, cx: &Cx, face: TmId) -> Cx {
        let phi = self.el.cof_val(cx, self.st, face);
        match self.el.branches(cx, self.st, phi) {
            Branches::Split(mut one) if one.len() == 1 => {
                cx.assuming(one.pop().expect("one branch").1, face)
            }
            _ => cx.clone(),
        }
    }

    fn marked(&mut self, here: &Here, mark: &Mark<u32>) -> Cx {
        let (cx, ours) = (&here.cx, |level: u32| Lvl(here.levels[level as usize]));
        match *mark {
            Mark::Leaf(ref it) => self.at_a_leaf(here, it),
            Mark::Calls(ref it) => {
                (self.calls(here, it).into_iter()).for_each(|it| cx.has_the_hypotheses(it));
                cx.clone()
            }
            Mark::PassedOver(level, at) => {
                let ahead = level.checked_sub(here.levels.len() as u32);
                let level = ahead.map_or_else(|| ours(level), |n| Lvl(cx.lvl().0 + n));
                cx.passing_over(std::iter::once((level, span(at))))
            }
            Mark::SectionsPlace(level) => cx.has_a_sections_place(ours(level)),
            Mark::Function { .. } | Mark::Helper { .. } | Mark::Opened { .. } => cx.clone(),
            Mark::Form | Mark::Header(_) => cx.clone(),
            Mark::Argument(name) => cx.before_the_argument(self.kernel_name(self.spelled(name))),
            Mark::Guest(e) => {
                let (arena, node) = self.back.nodes[e.ix()];
                let guest = self.arena(arena).guest(node).expect("it is marked");
                cx.in_the_guest(self.el.terms(), arena, guest)
            }
        }
    }

    /// What is shown next is shown as the text here writes it.
    fn stands_in(
        &mut self,
        Here {
            cx,
            helpers,
            symbols,
            functions,
            header,
            ..
        }: &Here,
    ) {
        self.el.block_in_hand = header.map(|k| (k, self.el.modules.blocks[k].0.module));
        self.el.where_fns = helpers.clone();
        self.el.amb.opaque_fns.clone_from(functions);
        self.el.body_symbols.replace(symbols.clone());
        let of = |is @ (tree, _)| {
            self.arena(tree)
                .guests()
                .iter()
                .find(|it| (tree, it.from) == is)
        };
        let guest = cx.display.guest.as_ref().and_then(|it| of(it.is));
        let above = header.and_then(|k| {
            let above = || crate::scope::OpenedHere::above(&self.el.opened, k);
            self.above.entry(k).or_insert_with(above).clone()
        });
        let opened = above.as_ref().unwrap_or(&self.el.opened);
        let lent = guest.and_then(|it| super::opened_in(opened, it));
        self.el.amb.opened_in_a_guest = lent.or(above);
    }

    pub(in crate::elab::shows::told) fn place_of(&mut self, it: Shown) -> (Here, TmId) {
        let (t, at, under) = self.made.told.shown[it.0 as usize];
        let (mut here, t) = (self.here(at), self.term(t));
        self.stands_in(&here);
        let key = (at, under, self.sides.get(&it).copied());
        if let Some(known) = self.beneath.get(&key).or((under == 0).then_some(&here)) {
            return (known.clone(), t);
        }
        let (told, mut sorts) = (&self.made.told, vec![None; under as usize]);
        for &(it, k, cof) in &told.atoms {
            let its = told.shown[it.0 as usize];
            if (its.1, its.2, self.sides.get(&it).copied()) == key && k < under {
                sorts[k as usize] = Some(if cof { Val::COF_SORT } else { Val::INTERVAL });
            }
        }
        for sort in sorts {
            let (level, ty) = (here.cx.lvl().0, sort.unwrap_or(self.any_type()));
            let x = match ty {
                Val::INTERVAL => "i",
                Val::COF_SORT => "φ",
                _ => "x",
            };
            here.cx = (here.cx).bind_unwritten(self.st, self.el.terms().name(x), ty);
            here.levels.push(level);
        }
        self.beneath.insert(key, here.clone());
        (here, t)
    }

    /// The context in which it is shown.
    pub fn cx(&mut self, it: Shown) -> Cx {
        self.place_of(it).0.cx
    }

    pub fn val(&mut self, it: Shown) -> Val {
        let (here, t) = self.place_of(it);
        self.eval(&here, t)
    }

    /// As a term of [`Self::cx`].
    pub fn tm(&mut self, it: Shown) -> TmId {
        let (here, t) = self.place_of(it);
        self.moved(&here, t)
    }

    pub fn level(&self, it: ShownLevel) -> Level {
        self.level_of(&self.made.told.levels[it.0 as usize])
    }

    fn level_of(&self, it: &antt_tree::ids::Level) -> Level {
        let param = |&(p, k): &(u32, u64)| match p {
            antt_values::FIRST_BLANK.. => (self.level_meta(p - antt_values::FIRST_BLANK), k),
            _ => (LevelParam(p), k),
        };
        let mut params = Vec::from_iter(it.params.iter().map(param));
        params.sort();
        Level::from_summands(it.n, &params).expect("a level")
    }

    // ---- blanks

    pub fn level_meta(&self, k: u32) -> LevelParam {
        LevelParam(self.el.level_names.len() as u32 + k)
    }

    pub fn meta(&mut self, b: Blank) -> MetaId {
        self.st.m.meter.probe();
        if let Some(known) = self.metas.get(&b.0) {
            return known.0;
        }
        let told = &self.made.told.blanks[b.0 as usize];
        // (its origin, context or type may lead back to it: there it has a twin, over fewer `let`s, or bare)
        let (any, site) = (self.any_type(), span(told.at));
        let visits = self.under_way.iter().filter(|it| **it == b.0).count();
        if let (1, Some(ty)) = (visits, told.ty) {
            let (ty, at, _) = self.made.told.shown[ty.0 as usize];
            let dead = self.but_the_lets_that_wait(b, at);
            self.under_way.push(b.0);
            let (here, ty) = (self.here_but(at, &dead), self.term(ty));
            self.under_way.pop();
            let (cx, ty) = (&here.cx, self.eval(&here, ty));
            let applied = match told.origin {
                BlankOrigin::Hole => {
                    (self.el.metas).hole(cx, self.st, (ty, &[]), site, &cx.but_unnamed_hypotheses())
                }
                _ => {
                    let origin = self.of_a_twin(told);
                    self.el.metas.fresh(cx, self.st, ty, origin).1
                }
            };
            let m = self.stands_for(b, &here, applied);
            self.el.metas.is_not_owed(m);
            return m;
        }
        if visits > 0 {
            let origin = self.of_a_twin(told);
            let (m, _) = self.el.metas.fresh(&self.root.cx, self.st, any, origin);
            self.el.metas.is_not_owed(m);
            self.metas.insert(b.0, (m, [].into(), u32::MAX));
            return m;
        }
        if let Some(m) = self.not_shown_again(b, any) {
            return m;
        }
        self.st.m.meter.probe();
        self.under_way.push(b.0);
        self.origins += 1;
        let origin = self.origin(told.at, told.origin);
        self.origins -= 1;
        let (here, ty) = match told.ty {
            Some(ty) => {
                let (ty, at, _) = self.made.told.shown[ty.0 as usize];
                let (here, ty) = (self.here_but(at, &told.dead), self.term(ty));
                if self.holes.contains_key(&b.0) {
                    self.served_above(at);
                }
                let ty = self.eval(&here, ty);
                (here, ty)
            }
            None => (self.root.clone(), any),
        };
        self.el.metas.now.header = here.header.is_some();
        let applied = match self.holes.get(&b.0).copied() {
            Some(hole) => self.goal(&here, hole, ty),
            None => self.el.metas.fresh(&here.cx, self.st, ty, origin).1,
        };
        self.under_way.pop();
        self.el.metas.now.header = false;
        let m = self.stands_for(b, &here, applied);
        if let Some(&k) = self.universes.get(&b) {
            let written = told.origin == BlankOrigin::Written;
            let hole = told.origin == BlankOrigin::Hole;
            (self.el.metas).level_is_of(self.level_meta(k), m, (hole, written));
        }
        match told.solution {
            Some(solution) => self.to_solve.push((here, b, solution)),
            None if !told.owed && !self.made.told.fits.iter().any(|it| it.0 == b) => {
                self.el.metas.is_not_owed(m)
            }
            None => {}
        }
        // (the solution of a whole names the part that asks for it)
        while self.origins == 0
            && let Some((here, b, solution)) = self.to_solve.pop()
        {
            self.is_solved(&here, b, solution);
        }
        while self.under_way.is_empty()
            && let Some((both, dead)) = self.to_serve.pop()
        {
            self.served(both, &dead);
        }
        m
    }

    /// A task's copy of a term that waits is told as that term.
    pub(super) fn as_it_waits(&mut self, m: MetaId) -> MetaId {
        let Origin::Guarded { span: at, .. } = self.el.metas.entry(m).origin else {
            return m;
        };
        let its =
            |it: &BlankTold| it.owed && it.origin == BlankOrigin::StandIn && span(it.at) == at;
        let first = self.made.told.blanks.iter().position(its);
        first
            .filter(|_| self.el.metas.waits_on(m).is_empty())
            .map_or(m, |b| self.meta(Blank(b as u32)))
    }

    /// That of the blank, or of the whole of which it is a part.
    fn of_a_twin(&mut self, mut told: &'t BlankTold) -> Origin {
        use BlankOrigin::{Component, Pruned, Refined};
        while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } = told.origin
        {
            told = &self.made.told.blanks[from.0 as usize];
        }
        self.origin(told.at, told.origin)
    }

    /// From now on the blank is written as this metavariable at its spine.
    fn stands_for(&mut self, b: Blank, here: &Here, applied: TmId) -> MetaId {
        let told = &self.made.told.blanks[b.0 as usize];
        let (ts, mut head, mut spine) = (self.el.terms(), applied, Vec::new());
        while let Tm::App(f, a) = ts.get(head) {
            spine.push(match ts.get(a) {
                Tm::Var(i) => {
                    let none = match here.cx.k.lookup(self.st, i.0).map(|it| it.ty) {
                        Some(Val::INTERVAL) => Tm::I0,
                        Some(Val::COF_SORT) => Tm::CofTop,
                        _ => Tm::Prf,
                    };
                    (here.theirs(here.cx.lvl().0 - 1 - i.0), ts.add(none))
                }
                _ => (None, a),
            });
            head = f;
        }
        spine.reverse();
        let Tm::Meta(m) = ts.get(head) else {
            unreachable!("a metavariable at its spine")
        };
        self.el.spans.entry(applied).or_insert(span(told.at));
        if let Some(twin) = self.metas.get(&b.0) {
            self.el.metas.is_shown_as(m, twin.0);
        }
        (self.metas).insert(
            b.0,
            (
                m,
                spine.into(),
                (here.levels.len() as u32).saturating_sub(told.lets),
            ),
        );
        m
    }

    /// The levels that are dead for the blank, and those of the `let`s that name a blank which has no metavariable yet.
    fn but_the_lets_that_wait(&self, b: Blank, mut at: Context) -> Vec<u32> {
        let (told, ts) = (&self.made.told, self.el.terms());
        let mut all = told.blanks[b.0 as usize].dead.clone();
        while let Some(k) = at {
            if let Step::Bind {
                ty,
                value: Some(value),
                ..
            } = told.steps[k as usize].1
            {
                let terms = [ty, value].map(|it| self.nodes.get(it as usize).copied().flatten());
                let (terms, mut names) = (Vec::from_iter(terms.into_iter().flatten()), false);
                ts.for_each_reachable(&terms, |_, it| {
                    names |= matches!(it, Tm::Meta(MetaId(m @ FIRST_BLANK..)) if !self.metas.contains_key(&(m - FIRST_BLANK)))
                });
                all.extend(names.then_some(self.depths[k as usize].0 - 1));
            }
            at = told.steps[k as usize].0;
        }
        all.sort();
        all.dedup();
        all
    }

    /// In the run that tells what would fit.
    fn guessed(&mut self) -> Vec<MetaId> {
        let made = self.made;
        let one = |&(b, fits): &(Blank, Shown)| {
            let (m, at) = (self.meta(b), self.made.told.shown[fits.0 as usize].1);
            let here = self.here_but(at, &self.made.told.blanks[b.0 as usize].dead);
            self.is_solved(&here, b, fits);
            m
        };
        let all = made.told.fits.iter().map(one).collect();
        for (k, _) in (0..).zip(&made.told.level_blanks).filter(|it| it.1.2) {
            (self.el.metas).solve_level(self.level_meta(k), Level::constant(0));
        }
        all
    }

    /// If the solution cannot be closed as the metavariable is, it is written in its place.
    fn is_solved(&mut self, here: &Here, b: Blank, solution: Shown) {
        let (m, spine, over) = self.metas[&b.0].clone();
        let theirs = self.term(self.made.told.shown[solution.0 as usize].0);
        let value = self.eval(here, theirs);
        let (ts, body) = (self.el.terms(), here.cx.k.quote(self.st, value));
        let (depth, arity) = (here.cx.lvl().0, spine.len() as u32);
        let closed = ts.rebuild_free_vars(body, &mut |ts, _, i, bound| {
            let is = |it: &(Option<u32>, _)| {
                (it.0).is_some_and(|l| here.levels[l as usize] == depth - 1 - i)
            };
            let place = spine.iter().position(is).ok_or(())? as u32;
            Ok::<_, ()>(ts.add(Tm::Var(Ix(arity - 1 - place + bound))))
        });
        let Ok(closed) = closed else {
            self.el.metas.is_not_owed(m);
            let there = ts.rebuild_free_vars(body, &mut |ts, _, i, bound| {
                let level = here.theirs(depth - 1 - i).filter(|l| *l < over).ok_or(())?;
                Ok::<_, ()>(ts.add(Tm::Var(Ix(over - 1 - level + bound))))
            });
            self.instead.extend(there.map(|it| (b.0, it)));
            return;
        };
        let doms = termmap::peel_telescope(ts, self.el.metas.entry(m).ty_tm()).0;
        let closed = termmap::lambdas_over(ts, &doms[..arity as usize], closed);
        self.el.metas.solve(self.st, m, closed);
        let at = self.made.told.blanks[b.0 as usize].solved_at;
        (at.into_iter()).for_each(|at| self.el.metas.note_solved_at(m, span(at)));
    }

    fn goal(&mut self, here: &Here, hole: &Hole, ty: Val) -> TmId {
        let cx = &here.cx;
        let HoleIs::Goal {
            blank,
            boundary,
            ahead,
            ..
        } = &hole.is
        else {
            unreachable!("it has a blank")
        };
        let face = |t: &mut Self, &(face, value, call): &(Shown, Shown, Option<Shown>)| {
            let face = t.tm(face);
            let cof = t.el.cof_val(cx, t.st, face);
            // (the face holds where its value is read)
            let mut val = |it| {
                let (mut here, it) = t.place_of(it);
                here.holds.1 = true;
                t.eval(&here, it)
            };
            PFace {
                cof,
                val: val(value),
                is: FaceIs::Itself,
                call: call.map(val),
            }
        };
        let faces = Vec::from_iter(boundary.iter().map(|it| face(self, it)));
        let (name, at) = (self.name_of_a_hole(hole), span(hole.place));
        if !ahead.is_empty() {
            let ahead = Vec::from_iter(ahead.iter().map(|it| self.binder(*it)));
            let text = crate::report::implicit_binders_note(&Vec::from_iter(&ahead));
            (self.el).note_once(Note::new(at, NoteKind::ImplicitBinders, text));
        }
        self.lines_of_goals += here.levels.len();
        self.at_holes.push((at, cx.clone()));
        self.stands_in(here);
        let state = self.el.signature_state;
        self.arrive_at(hole.place);
        let ours = |l: u32| here.levels[l as usize];
        let call = |(all, root): &(Vec<u32>, Result<u32, u32>)| {
            let root = match *root {
                Ok(l) => Referent::Variable(ours(l) as usize),
                Err(d) => Referent::Def(DefId(d)),
            };
            (all.iter().map(|&d| DefId(d)).collect(), root)
        };
        let found = self.made.found_again.iter().find(|it| it.0 == *blank);
        self.el.look_ups.found_here = found.map(|(_, it)| {
            let levels = it.levels.iter().map(|&l| Lvl(ours(l)));
            (levels.collect(), it.calls.iter().map(call).collect())
        });
        let its = self.made.told.blanks[blank.0 as usize].ty;
        let told = its.is_some_and(|it| self.made.told.shown[it.0 as usize].0 != u32::MAX);
        let it = (self.el).hole_as_told(cx, self.st, name, told, &ty, at, &faces);
        self.el.signature_state = state;
        it
    }

    /// Its arena is in hand from now on.
    fn name_of_a_hole(&mut self, hole: &Hole) -> Option<&'t str> {
        self.node(hole.place);
        hole.name.map(|n| self.tree.name(n))
    }

    /// A bare metavariable and a goal that says why it is not shown, if the goals are long already and this hole has one.
    fn not_shown_again(&mut self, b: Blank, any: Val) -> Option<MetaId> {
        let hole = self
            .holes
            .get(&b.0)
            .copied()
            .filter(|_| self.lines_of_goals > MOST_LINES)?;
        let (at, open) = (
            span(hole.place),
            self.made.told.blanks[b.0 as usize].solution.is_none(),
        );
        let bare =
            matches!(hole.is, HoleIs::Goal { probe: None, .. }) && !self.universes.contains_key(&b);
        // (a host may give several holes one place)
        (open && bare && at.start < at.end && self.at_holes.iter().any(|it| it.0 == at))
            .then_some(())?;
        let (root, name) = (self.root.clone(), self.name_of_a_hole(hole));
        let it = (self.el).hole_as_told(&root.cx, self.st, name, false, &any, at, &[]);
        let last = self.el.goals.len() - 1;
        let said = "(this goal is not shown, because the goals of this declaration are very long: the hole is met in several cases or faces, and the first are shown)";
        self.el.goals[last].goal = Some(crate::report::Shown::text(said));
        self.el.goals_changed_from(last);
        Some(self.stands_for(b, &root, it))
    }

    fn unreachable_holes(&mut self) {
        for hole in &self.made.holes {
            if let HoleIs::Unreachable(face) = hole.is {
                let (cx, face) = (self.cx(face), self.tm(face));
                let shown = self.el.show_tm(&cx, self.st, face).print().into_text();
                let name =
                    (hole.name).map(|n| self.tree.name(n).trim_start_matches('?').to_string());
                (self.el).list_as_unreachable(vec![(span(hole.place), name)], &shown);
            }
        }
    }

    fn head_item(&mut self, head: Thing, site: Place) -> Option<meta::HeadItem> {
        use crate::ast::{Head, Tm as A};
        let Thing::Item(g) = head else { return None };
        let mut node = self.node(site).or_else(|| self.application_up_to(site));
        while let Some(A::App(f, _)) = node.map(|it| self.el.ast.get(it)) {
            node = Some(*f);
        }
        let (names_it, from_outside) = match node.map(|it| self.el.ast.get(it)) {
            Some(A::Head(head) | A::OpApp { op: head, .. }) => match head {
                Head::Global(it, _) => (it.0 == g.0, false),
                Head::FromOutside(it) => (it.0 == g.0, true),
                Head::Con(all) => (all.iter().any(|it| it.0 == g.0), false),
                Head::Derived(it) => (it.sort.0 == g.0, it.from_outside),
                _ => (false, false),
            },
            _ => (false, false),
        };
        Some(meta::HeadItem {
            kernel: self.el.seen.row(GlobalId(g.0)).kernel,
            from_outside: names_it && from_outside,
            node: node.filter(|_| names_it).map(|it| (self.el.ast.tree(), it)),
        })
    }

    /// The application of which a beginning stands at `site`.
    fn application_up_to(&mut self, site: Place) -> Option<TmRef> {
        let e = *self.beginnings.get(&site)?;
        Some(self.node_of(e))
    }

    /// The name of the head of the text at `site`. A derived definition is told by its data type.
    fn head_name(&mut self, head: Thing, site: Place) -> String {
        let node = self.head_item(head, site).and_then(|it| it.node);
        match node.map(|it| self.el.ast.get(it.1)) {
            Some(crate::ast::Tm::Head(crate::ast::Head::Derived(it))) => {
                self.el.derived_name(it.sort, &it.which)
            }
            _ => self.text(head),
        }
    }

    /// Whether an explicit position of `head` comes before `binder`.
    fn comes_after_arguments(
        &mut self,
        (head, site): (Thing, Place),
        binder: &ImplicitBinder,
    ) -> bool {
        use antt_tree::syntax::{ArgKind, Tm as Text, TmId as Node};
        let tree = self.tree;
        let written_first = |e: Node| {
            match tree[e] {
            Text::App(_, args) if tree.at(e).start == site.start => (tree[args].iter())
                .take_while(|it| !matches!(it.kind, ArgKind::Explicit(_)))
                .any(|it| matches!(it.kind, ArgKind::Named(by, _) if tree.name(by.label.name) == binder.name)),
            _ => false,
        }
        };
        let after = |all: &[Option<ImplicitBinder>], how: &[Option<How>]| {
            let mut places = (0..all.len()).filter(|&k| all[k].as_ref() == Some(binder));
            let first = places.next().unwrap_or(all.len());
            let told = matches!(how.get(first), Some(Some(it)) if *it != How::ByResult);
            let later = places
                .next()
                .filter(|_| told || (0..tree.tms()).map(Node::new).any(written_first));
            all[..later.unwrap_or(first)].iter().any(Option::is_none)
        };
        match head {
            Thing::Item(g) => {
                use crate::ast::{Head, Tm as A};
                let node = self.head_item(head, site).and_then(|it| it.node);
                let row = self.el.seen.row(GlobalId(g.0));
                let passed = match node.map(|it| self.el.ast.get(it.1)) {
                    Some(A::Head(head) | A::OpApp { op: head, .. }) => match head {
                        Head::Global(_, passes) => self.el.parameters_passed(&row, passes),
                        _ => 0,
                    },
                    _ => self.el.module_prefix_of(&row).map_or(0, |it| it.1),
                };
                let how = row.determined.get(passed as usize..).unwrap_or_default();
                after(
                    row.telescope.get(passed as usize..).unwrap_or_default(),
                    how,
                )
            }
            Thing::Field(g, _) => {
                let row = self.el.seen.row(GlobalId(g.0));
                after(
                    row.telescope
                        .splitn(2, Option::is_none)
                        .last()
                        .unwrap_or_default(),
                    &[],
                )
            }
            Thing::Decl(decl)
                if let ScopedKind::Function { ty, .. } = self.back.decls[decl.ix()].kind =>
            {
                let around = self.el.in_arena(&self.back.decls[decl.ix()].ast);
                let skeleton = self.el.skeleton(ty);
                self.el.back_to(around);
                after(&skeleton, &[])
            }
            _ => false,
        }
    }

    fn stand_in(&mut self, span: Span) -> Origin {
        Origin::Guarded {
            span,
            run: self.el.metas.new_check(),
            text: self.el.written_briefly(span),
            over_lets: false,
        }
    }

    fn is_determined(&mut self, head: Thing, binder: &ImplicitBinder) -> bool {
        if let Thing::Decl(decl) = head
            && let (ScopedKind::Function { ty, .. }, Some(how)) =
                (&self.back.decls[decl.ix()].kind, self.of_a_helper(decl))
        {
            let around = self.el.in_arena(&self.back.decls[decl.ix()].ast);
            let skeleton = self.el.skeleton(*ty);
            self.el.back_to(around);
            let from_the_end = skeleton
                .iter()
                .rev()
                .position(|it| it.as_ref() == Some(binder));
            return from_the_end
                .and_then(|k| how.iter().rev().nth(k))
                .is_none_or(Option::is_some);
        }
        let (Thing::Item(g) | Thing::Field(g, _)) = head else {
            return true;
        };
        let row = self.el.seen.row(GlobalId(g.0));
        let place = row
            .telescope
            .iter()
            .rposition(|it| it.as_ref() == Some(binder));
        place
            .and_then(|k| row.determined.get(k))
            .is_none_or(Option::is_some)
    }

    /// The one constructor that heads the text at this place, and how many explicit arguments it has there.
    fn constructor_at(&self, at: Place) -> Option<(Thing, usize)> {
        use antt_tree::syntax::{ArgKind, Tm as Text, TmId as Node};
        let tree = self.tree;
        let applies = |e: Node| match tree[e] {
            Text::App(h, args) => {
                let written = tree[args]
                    .iter()
                    .filter(|a| matches!(a.kind, ArgKind::Explicit(_)));
                (h, written.count())
            }
            Text::Section(h, places) => (h, tree[places].iter().flatten().count()),
            _ => (e, 0),
        };
        let here = |e: &Node| tree.at(*e) == at || tree.at(applies(*e).0) == at;
        let all = (0..tree.tms()).map(Node::new).filter(here).map(applies);
        let one = |(h, written)| match tree[h] {
            Text::Con(all) if all.len() == 1 => Some((Thing::Item(tree[all][0]), written)),
            _ => None,
        };
        all.filter_map(one).max_by_key(|it| it.1)
    }

    /// Whether the constructor at this place lacks an argument or a dimension, and whether it is a point's.
    fn is_short(&self, con: Thing, at: Place) -> (bool, bool) {
        let short = || {
            let Thing::Item(g) = con else { return None };
            let row = self.el.seen.row(GlobalId(g.0));
            let super::KernelRef::Con(c) = row.kernel else {
                return None;
            };
            let dims = self.el.data_read(c.data)?.con(c).dims as usize;
            let fields = row.telescope.iter().filter(|it| it.is_none()).count();
            Some((self.constructor_at(at)?.1 < fields + dims, dims == 0))
        };
        short().unwrap_or_default()
    }

    /// "the argument `A` of `List` in"
    fn argument_of_the_type(&self, con: Thing, part: Thing) -> String {
        let named = || {
            let (Thing::Item(g), Thing::Position(k)) = (con, part) else {
                return None;
            };
            let super::KernelRef::Con(c) = self.el.seen.row(GlobalId(g.0)).kernel else {
                return None;
            };
            let (data, ts) = (self.el.data_read(c.data)?, self.el.terms());
            let sort = &data.sorts[data.con(c).sort as usize];
            let binders = termmap::peel_telescope(ts, sort.formation_ty).0;
            let of = crate::names::shown(sort.name.rsplit('.').next()?).into_owned();
            Some(match &*ts.name_str(binders.get(k as usize)?.0) {
                "_" => format!("argument {} of `{of}` in", k + 1),
                x if self.is_of_a_block(con, part) => {
                    format!(
                        "the block's parameter `{}`, which `{of}` takes, in",
                        crate::names::shown(x)
                    )
                }
                x => format!("the argument `{}` of `{of}` in", crate::names::shown(x)),
            })
        };
        named().unwrap_or_else(|| "an implicit field in".into())
    }

    /// That argument of the constructor's type is a parameter of a block around the text.
    fn is_of_a_block(&self, con: Thing, part: Thing) -> bool {
        let (Thing::Item(g), Thing::Position(k)) = (con, part) else {
            return false;
        };
        let row = self.el.seen.row(GlobalId(g.0));
        self.el.module_prefix_of(&row).is_some_and(|it| k < it.1)
    }

    fn notes_a_blocks_parameter(&mut self, con: Thing, part: Thing, site: Span) {
        if let (Thing::Item(g), true) = (con, self.is_of_a_block(con, part)) {
            let of = self.sort_of(GlobalId(g.0));
            let of = crate::names::shown(of.rsplit('.').next().unwrap_or_default()).into_owned();
            let (tree, marks) = (self.tree, antt_tree::syntax::Marks::WHOLE_PATH);
            let mut all = (0..tree.tms()).map(antt_tree::syntax::TmId::new);
            let whole = all.any(|e| tree.at(e).start == site.start && tree.marks(e).has(marks));
            let bare = whole.then(|| crate::names::shown(&self.text(con)).into_owned());
            self.el.metas.of_a_block.insert(site, (of, bare));
        }
    }

    fn origin(&mut self, at: Place, origin: BlankOrigin) -> Origin {
        self.st.m.meter.probe();
        let (site, shown) = (span(at), |it: &str| crate::names::shown(it).into_owned());
        let part_of = |t: &mut Self, from: Blank, what: String| {
            let from = t.meta(from);
            let whole = t.el.describes(&t.el.metas.entry(from).origin);
            (from, format!("{what} {whole}"))
        };
        match origin {
            BlankOrigin::Hole => Origin::Hole { span: site },
            BlankOrigin::TypeOfBinder {
                binder: Thing::None,
            } if let Some((con, _)) = self.constructor_at(at) => {
                let con = self.text(con);
                self.el.metas.as_a_function.insert(site);
                let what = format!(
                    "a part of the function type of constructor `{}`",
                    shown(&con)
                );
                Origin::ConType {
                    con,
                    what,
                    site,
                    short: false,
                }
            }
            BlankOrigin::Written | BlankOrigin::TypeOfBinder { .. } => {
                Origin::Placeholder { span: site }
            }
            BlankOrigin::StandIn | BlankOrigin::Called { .. } => self.stand_in(site),
            BlankOrigin::Implicit {
                head: con,
                binder: field,
                ..
            } if matches!(self.kernel(con), Some(super::KernelRef::Con(_))) => {
                self.origin(at, BlankOrigin::Field { con, field })
            }
            BlankOrigin::Implicit {
                head,
                binder,
                by_result,
            } => {
                let binder = self.binder(binder);
                let determined = self.is_determined(head, &binder);
                let applied = meta::Applied {
                    projection: matches!(head, Thing::Field(..)),
                    after_arguments: self.comes_after_arguments((head, at), &binder),
                    item: self.head_item(head, at),
                    opened: match head {
                        Thing::Field(_, e) => Some(self.back.nodes[e.ix()])
                            .filter(|it| self.arena(it.0).is_an_opened_field(it.1)),
                        _ => None,
                    },
                };
                Origin::Implicit {
                    head: self.head_name(head, at),
                    binder,
                    how: match by_result {
                        true => Some(How::ByResult),
                        false => How::UNKNOWN.filter(|_| determined),
                    },
                    site,
                    applied,
                }
            }
            BlankOrigin::Field { con, field } => {
                let field = self.binder(field);
                Origin::Field {
                    con: self.text(con),
                    after_fields: self.comes_after_arguments((con, at), &field),
                    field,
                    site,
                    item: self.head_item(con, at),
                }
            }
            BlankOrigin::StatedByCon { con, part, applied } => {
                self.notes_a_blocks_parameter(con, part, site);
                let (lacks, point) = self.is_short(con, at);
                let short = applied && lacks && !point;
                if lacks && point {
                    self.el.metas.as_a_function.insert(site);
                }
                let (part, con) = (self.argument_of_the_type(con, part), self.text(con));
                let what = format!(
                    "{part} the type that constructor `{}` states for itself here",
                    shown(&con)
                );
                Origin::ConType {
                    con,
                    what,
                    site,
                    short,
                }
            }
            BlankOrigin::Refined { from, part } => {
                let (part, because) = match self.constructor_at(at) {
                    Some((con @ Thing::Item(g), _)) => {
                        self.notes_a_blocks_parameter(con, part, site);
                        let (of, c) = (self.sort_of(GlobalId(g.0)), self.text(con));
                        let (of, c) = (shown(&of), shown(&c));
                        let because =
                            format!("a `{of}`, since constructor `{c}` is checked against it");
                        (self.argument_of_the_type(con, part), because)
                    }
                    _ => {
                        let its = |it: &&BlankTold| matches!(it.origin, BlankOrigin::Refined { from: of, .. } if of == from);
                        let n = self.made.told.blanks.iter().filter(its).count();
                        let because = format!(
                            "a `×` type of {n} components, since a tuple pattern takes it apart"
                        );
                        (
                            format!("the type of the component `.{}` of", self.text(part)),
                            because,
                        )
                    }
                };
                let again = matches!(
                    self.made.told.blanks[from.0 as usize].origin,
                    BlankOrigin::Refined { .. }
                );
                let (from, what) = part_of(self, from, part);
                let what = if again {
                    what
                } else {
                    format!("{what} ({because})")
                };
                Origin::Refined { from, what, site }
            }
            BlankOrigin::Pruned { from, on_behalf } => {
                let on_behalf = on_behalf.map(|it| self.meta(it));
                let (from, what) = part_of(self, from, "what is left of".into());
                Origin::Pruned {
                    from,
                    what,
                    site,
                    on_behalf,
                }
            }
            BlankOrigin::Component { from, field } => {
                let field = self.text(field);
                let (from, what) = part_of(self, from, String::new());
                let what = what.trim_start().to_string();
                Origin::Projected {
                    from,
                    field,
                    what,
                    site,
                }
            }
        }
    }

    fn level_origin(&mut self, at: Place, origin: LevelOrigin) -> meta::LevelOrigin {
        let mut it = meta::LevelOrigin {
            head: String::new(),
            item: None,
            param: String::new(),
            site: span(at),
            refined_from: None,
            stated_by: None,
            of_the_hole: None,
            written_as_a_blank: false,
        };
        match origin {
            LevelOrigin::Argument { head, param } => {
                (it.head, it.param) = (self.head_name(head, at), self.text(param));
                it.item = self.head_item(head, at);
                // (the extra level of a derived definition)
                if let (Thing::Position(_), Some(super::KernelRef::Sort(sort))) =
                    (param, it.item.map(|it| it.kernel))
                    && let Some(derived) = self.el.seen.derived_read(sort)
                {
                    it.param = derived.kappa.clone();
                }
            }
            LevelOrigin::StatedByCon { con, of, param } => {
                (it.head, it.param) = (self.text(of), self.text(param));
                it.stated_by = Some(self.text(con));
            }
            LevelOrigin::Written => it.written_as_a_blank = true,
            LevelOrigin::UniverseOf(_) => {
                it.head = "this blank, which stands as a type".into();
                it.written_as_a_blank = true;
            }
            LevelOrigin::OfAMotive => it.head = "the types that this `elim`'s motive gives".into(),
            LevelOrigin::OfAForm(what) => it.head = format!("this {what}, which stands as a type"),
        }
        it
    }

    // ---- comparisons

    /// `at`: a side of the comparison. What is shown next is shown where it stands.
    pub fn why(&mut self, why: &Why, at: Option<Shown>) -> UnifyError {
        let Some(why) = why else {
            return UnifyError::Mismatch;
        };
        let why = self.the_solvers(why, at);
        if let Some(at) = at {
            let here = self.here(self.made.told.shown[at.0 as usize].1);
            self.stands_in(&here);
        }
        why
    }

    fn the_solvers(&mut self, why: &Solvers, at: Option<Shown>) -> UnifyError {
        match *why {
            Solvers::CandidateRefused { .. } => UnifyError::Mismatch,
            Solvers::Levels { one, other, .. } => {
                let (lhs, rhs) = (self.level(one), self.level(other));
                UnifyError::LevelUnsolvable { lhs, rhs }
            }
            Solvers::NoUniverse {
                subject,
                family,
                found,
            } => UnifyError::SolutionPretype {
                meta: self.meta(subject),
                family,
                found: match found {
                    Sortless::Pretype => unify::NoUniverse::Pretype,
                    Sortless::Interval => unify::NoUniverse::Interval,
                    Sortless::Cofibrations => unify::NoUniverse::Cofibrations,
                    Sortless::Proofs => unify::NoUniverse::Proofs,
                },
                hint: "",
            },
            Solvers::Occurs { subject } => UnifyError::Occurs {
                meta: self.meta(subject),
            },
            Solvers::OffItsBoundary { subject } => UnifyError::OffItsBoundary {
                meta: self.meta(subject),
            },
            Solvers::OutOfScope { subject, level } => {
                let here = at.map_or(self.root.clone(), |at| self.place_of(at).0);
                let more = level.checked_sub(here.levels.len() as u32);
                let level =
                    more.map_or_else(|| here.levels[level as usize], |n| here.cx.lvl().0 + n);
                let index = (here.cx.lvl().0).checked_sub(level + 1);
                let name = index.and_then(|i| here.cx.k.lookup(self.st, i));
                // (no name that means a variable where the blank stands)
                let its = self.made.told.blanks[subject.0 as usize]
                    .ty
                    .map(|ty| self.cx(ty));
                let taken = its.map_or(Vec::new(), |cx| cx.writable(self.el));
                let mut own = |used| self.binder_of_a_side(at?, level - here.cx.lvl().0, used);
                let [used, any] = [true, false].map(|it| name.is_none().then(|| own(it)).flatten());
                let free =
                    ([used, any].into_iter().flatten()).find(|it| !taken.contains(&Some(*it)));
                let text = |it| self.el.terms().name_str(it).to_string();
                let primed = (used.map(|it| text(it) + "'"))
                    .filter(|it| !taken.iter().flatten().any(|other| text(*other) == *it));
                let name = (name.map(|it| it.name).or(free).map(text)).or(primed);
                let name = name.unwrap_or("_".into());
                UnifyError::Scope {
                    meta: self.meta(subject),
                    variable: (name, level),
                }
            }
            Solvers::Universe {
                subject,
                family,
                wants,
                has,
                ..
            } => UnifyError::SolutionUniverse {
                meta: self.meta(subject),
                family,
                wants: self.level(wants),
                has: self.level(has),
            },
        }
    }

    /// The name that `side`, or a term that is shown beside it, gives a variable that it binds under `n` others; with `used`, and uses.
    fn binder_of_a_side(&mut self, side: Shown, n: u32, used: bool) -> Option<Name> {
        let (ts, all, k) = (self.el.terms(), &self.made.told.shown, side.0 as usize);
        let there = |&it: &usize| (all[it].1, all[it].2) == (all[k].1, all[k].2);
        let near = Vec::from_iter((k.saturating_sub(1)..all.len().min(k + 2)).filter(there));
        let node = |&it: &usize| Some(((*self.nodes.get(all[it].0 as usize)?)?, 0));
        let mut todo = Vec::from_iter(near.iter().filter_map(node));
        for _ in 0..4096 {
            let Some((t, under)) = todo.pop() else { break };
            match ts.get(t) {
                Tm::Pi(x, _, b)
                | Tm::Lam(x, b)
                | Tm::ILam(x, b)
                | Tm::CLam(x, b)
                | Tm::Ext(x, b)
                | Tm::ExtLam(x, b)
                | Tm::Bind(x, b)
                    if under == n
                        && x != self.el.anon()
                        && (!used || antt_text::print::occurs(ts, b, 0)) =>
                {
                    return Some(x);
                }
                Tm::RecTy(fields)
                    if let Some(k) = n.checked_sub(under)
                        && (k + 1..fields.len() as u32).any(|later| {
                            antt_text::print::occurs(
                                ts,
                                ts.field(fields, later as usize).1,
                                later - 1 - k,
                            )
                        }) =>
                {
                    return Some(ts.field(fields, k as usize).0);
                }
                _ if under <= n => ts.push_children_under(t, under, &mut todo),
                _ => {}
            }
        }
        // (a function type may stand behind a definition)
        near.into_iter().find_map(|it| {
            let (mut k, mut ty) = (self.cx(Shown(it as u32)).k, self.val(Shown(it as u32)));
            for left in (0..=n).rev() {
                let head = self.st.head_in_a_share(ty);
                let View::Pi { name, dom, cod } = view(self.st, head) else {
                    return None;
                };
                if left == 0 {
                    return (name != self.el.anon()).then_some(name);
                }
                k = k.bind(self.st, name, dom);
                let x = k.value(self.st, 0);
                ty = self.st.inst(cod, x);
            }
            None
        })
    }

    fn block_reason(&mut self, why: Blocked) -> BlockReason {
        match why {
            Blocked::Hole => BlockReason::Hole,
            Blocked::NotAPattern => BlockReason::NotAPattern,
            Blocked::NonLinear => BlockReason::NonLinear,
            Blocked::UnderFace(_) => BlockReason::UnderFace(
                "a face that did not hold where the blank was written".into(),
            ),
            Blocked::UnfoldedSince => BlockReason::UnfoldedSince,
            Blocked::Occurs => BlockReason::Occurs,
            Blocked::Scope => BlockReason::Scope,
            Blocked::ScopeUnread => BlockReason::ScopeUnread,
            Blocked::OccursUnread => BlockReason::OccursUnread,
            Blocked::PruningTypeIllFormed => BlockReason::PruningTypeIllFormed,
            Blocked::LevelNonUnitary => BlockReason::LevelNonUnitary,
            Blocked::FlexFlex => BlockReason::FlexFlex,
            Blocked::TermWaits => BlockReason::TermWaits,
            Blocked::TypeNotKnown => BlockReason::TypeNotKnown,
            Blocked::StuckElimination => BlockReason::StuckElimination,
            Blocked::NotInvertible => BlockReason::NotInvertible,
        }
    }

    fn one_comparison(&mut self, sides: &SidesThatWaited) {
        if let SidesThatWaited::Values { left, right, ty } = *sides {
            let all = [left, right, ty.unwrap_or(left)];
            self.sides.extend(all.map(|it| (it, all)));
        }
    }

    fn problem(&mut self, sides: &SidesThatWaited) -> (Cx, unify::Problem) {
        self.one_comparison(sides);
        match *sides {
            SidesThatWaited::Values { left, right, ty } => {
                let under = |it: &Shown| self.made.told.shown[it.0 as usize].2;
                let deepest = [ty, Some(right), Some(left)]
                    .into_iter()
                    .flatten()
                    .max_by_key(under);
                let (cx, lhs, rhs) = (
                    self.cx(deepest.unwrap_or(left)),
                    self.val(left),
                    self.val(right),
                );
                let ty = ty.map(|it| self.val(it));
                (cx, unify::Problem::Value { ty, lhs, rhs })
            }
            SidesThatWaited::Levels { left, right } => {
                let (lhs, rhs) = (self.level(left), self.level(right));
                (self.root(), unify::Problem::Level { lhs, rhs })
            }
            SidesThatWaited::Universe { of, level } => {
                let Meta::Blank(of) = of else {
                    unreachable!("a level has no universe")
                };
                let problem = unify::Problem::universe_of(self.meta(of), self.level(level));
                (self.root(), problem)
            }
        }
    }

    /// Records a comparison as one that waits for `on`.
    fn post(
        &mut self,
        (cx, problem): (Cx, unify::Problem),
        at: Place,
        told_as: (EK, Option<unify::About>),
        (on, reason): (&[Meta], BlockReason),
    ) -> meta::ConstraintId {
        let (mut metas, mut levels) = (Vec::new(), Vec::new());
        for it in on {
            match *it {
                Meta::Blank(b) => metas.push(self.meta(b)),
                Meta::Level(k) => levels.push(self.level_meta(k)),
            }
        }
        let el = &mut *self.el;
        (el.metas).post_as_told((&cx, span(at)), problem, told_as, (metas, levels), reason)
    }

    /// Whether a λ, a system, a composition or a `vin` stands there, and is no written motive.
    fn has_faces(&self, at: Place) -> bool {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let Some(e) = self.placed.get(&(at.start, at.end)).map(|k| Node::new(*k)) else {
            return false;
        };
        let faces = matches!(
            self.tree[e],
            Text::Lam(..) | Text::Sys(_) | Text::Hcom { .. } | Text::Com { .. } | Text::Vin(_)
        );
        faces && !self.motives.contains(&e)
    }

    /// A term that has not been read yet: a hole lists it among what waits for it, and no blank among what was tried.
    fn a_check_waits(&mut self, stand_in: MetaId, (ty, at): (Shown, Place), on: Meta) {
        let call = self.node(at).map(|mut node| {
            while let crate::ast::Tm::App(f, _) = self.el.ast.get(node) {
                node = *f;
            }
            self.el.ast.get(node)
        });
        // (a recursive call that is not served stands as a hole of which nothing is told)
        if let Some(crate::ast::Tm::Head(crate::ast::Head::Sibling(_))) = call
            && !self.made.holes.is_empty()
        {
            return self.el.metas.is_not_owed(stand_in);
        }
        let (cx, lhs) = (self.cx(ty), self.val(ty));
        let problem = unify::Problem::Value {
            ty: None,
            lhs,
            rhs: lhs,
        };
        let outside = |it: &&Hole| !span(at).covers(span(it.place));
        let a_hole = matches!(on, Meta::Blank(b) if self.holes.get(&b.0).is_some_and(outside));
        let (told_as, listed) = ((EK::TypeMismatch, None), [on]);
        let listed = &listed[..usize::from(a_hole)];
        let id = self.post((cx, problem), at, told_as, (listed, BlockReason::TermWaits));
        let (blank, level) = match on {
            Meta::Blank(b) => (Some(self.meta(b)), None),
            Meta::Level(k) => (None, Some(self.level_meta(k))),
        };
        self.el.metas.constraints[id.0 as usize].state = unify::ConstraintState::Blocked {
            on: Vec::from_iter(blank),
            on_levels: Vec::from_iter(level),
            reason: BlockReason::TermWaits,
        };
        let nothing = self.el.terms().add(Tm::Prf);
        self.el.metas.is_guarded_by(stand_in, id, nothing);
    }

    /// A comparison that waited and then failed: the horizon tells it.
    fn has_failed(
        &mut self,
        problem: (Cx, unify::Problem),
        at: Place,
        told_as: (EK, Option<unify::About>),
        why: UnifyError,
    ) {
        let id = self.post(problem, at, told_as, (&[], BlockReason::FlexFlex));
        self.el.metas.constraints[id.0 as usize].state = unify::ConstraintState::Failed;
        self.el.woken_failures.push((id, why));
    }

    fn failed_late(&mut self, sides: &SidesThatWaited, at: Place, kind: EK, why: &Why) {
        self.one_comparison(sides);
        let side = match *sides {
            SidesThatWaited::Values { left, .. } => Some(left),
            _ => None,
        };
        let (mut problem, mut why) = (self.problem(sides), self.why(why, side));
        if let (
            (cx, unify::Problem::Value { ty, lhs, rhs }),
            UnifyError::Mismatch,
            EK::TypeMismatch,
        ) = (&mut problem, &why, &kind)
        {
            let [of, a, b] = [ty.unwrap_or(Val::NONE), *lhs, *rhs].map(|v| self.st.solved(v));
            let whole = crate::values::refused::Pair::new(of, [a, b]);
            if let Some(Some(it)) = self.st.in_a_share(|st| {
                st.a_short_part(cx.k.lvl().0, whole, (crate::values::refused::SHORT, false))
            }) {
                (*ty, [*lhs, *rhs]) = (it.ty.some(), it.sides);
            }
        }
        if let (&SidesThatWaited::Levels { left, right }, UnifyError::Mismatch) = (sides, &why) {
            let (lhs, rhs) = (self.level(left), self.level(right));
            why = UnifyError::LevelUnsolvable { lhs, rhs };
        }
        self.has_failed(problem, at, (kind, None), why);
        if let Some(&(id, _)) = self.el.woken_failures.last() {
            self.binds_its_own(id, sides);
        }
    }

    /// The variables that the comparison has bound are none of the text's.
    fn binds_its_own(&mut self, id: meta::ConstraintId, sides: &SidesThatWaited) {
        if let SidesThatWaited::Values { left, right, ty } = *sides {
            let under = |it: Shown| self.made.told.shown[it.0 as usize].2;
            let own = under(left).max(under(right)).max(ty.map_or(0, under));
            self.el.metas.constraints[id.0 as usize].own = own;
        }
    }

    // ---- notes and hovers

    fn notes(&mut self) {
        use antt_tree::made::NoteKind as Kind;
        for it in &self.made.notes {
            let (kind, said) = match it.kind {
                Kind::NeverHolds(face, text, how) => {
                    self.never_holds(it.place, face, (text, how));
                    continue;
                }
                Kind::UnfoldsNothing => {
                    let said = self.unfolds_nothing(it);
                    (self.el.notes).push(Note::new(span(it.place), NoteKind::UnfoldsNothing, said));
                    continue;
                }
                Kind::VariableLikeAConstructor {
                    var,
                    sort,
                    in_a_match,
                } => {
                    let (tok, sort) = (self.tok(var), crate::trees::rows::old_sort(sort));
                    let bound_in = match in_a_match {
                        true => super::BoundIn::AMatch,
                        false => super::BoundIn::ATupleOfNames,
                    };
                    self.el.warns_at_a_data_type(tok, sort, bound_in);
                    continue;
                }
                Kind::VariableAtADearType(var) => {
                    let said = crate::report::at_a_dear_type_note(self.el.text(self.tok(var)));
                    (self.el).note_once(Note::new(
                        span(it.place),
                        NoteKind::VariableLikeAConstructor,
                        said,
                    ));
                    continue;
                }
                Kind::SignatureNotAdmitted => (
                    NoteKind::SignatureNotAdmitted,
                    "this signature leaves a level to the body, where filling a hole may still decide or move it, so `--allow-holes` does not admit the definition; write the level in the signature, and it does",
                ),
                Kind::NestNotChecked => (
                    NoteKind::CasesNotChecked,
                    "antt skipped a check of its own work on this `elim`: it did not confirm that each case computes as written, because more than 8 `elim`s with nested patterns or indices nest here. The kernel still checks the term. To have every case confirmed, move an inner `elim` into a function of its own",
                ),
                Kind::Tactic(number) => {
                    self.remark(number);
                    continue;
                }
                Kind::Call(what) => {
                    let note = self.of_a_call(it, what);
                    self.el.note_once(note);
                    continue;
                }
            };
            self.el.note_once(Note::new(span(it.place), kind, said));
        }
    }

    /// A note for each place at which something left out was filled in with a large term. The first says what writing it gains.
    fn large_solutions(&mut self) {
        use antt_tree::finding::{KernelKind, Kind};
        const TOLD: usize = 9;
        let made = self.made;
        let gain = match &made.stop {
            None => "make this declaration much cheaper to check",
            Some(stop) if stop.kind() == Kind::KernelRejected(KernelKind::ResourceLimit) => {
                "bring the declaration under the limit"
            }
            Some(_) => return,
        };
        let mut places = Vec::<(Place, Vec<(Origin, u64)>)>::new();
        for it in made.large.iter().take(TOLD) {
            self.names
                .extend(it.binder.iter().map(|(x, name)| (x.0, &**name)));
            let one = (self.origin(it.at, it.origin), it.steps);
            match places.iter_mut().find(|here| here.0 == it.at) {
                Some(here) => here.1.push(one),
                None => places.push((it.at, vec![one])),
            }
        }
        let short = |it: &Origin| match it {
            Origin::Implicit { binder, .. } | Origin::Field { field: binder, .. } => binder.shown(),
            other => other.describe(),
        };
        for (k, (at, here)) in places.iter().enumerate() {
            let (first, steps) = &here[0];
            let beside = Vec::from_iter(
                here[1..]
                    .iter()
                    .map(|it| format!("{} ({} steps)", short(&it.0), it.1)),
            );
            let others = match &beside[..] {
                [] => String::new(),
                [one] => format!(", and so was {one} beside it"),
                [most @ .., last] => {
                    format!(", and so were {} and {last} beside it", most.join(", "))
                }
            };
            let how = match (first, beside.len()) {
                (Origin::Placeholder { .. }, _) => {
                    "replacing the `_` with the term it stands for".to_string()
                }
                (_, 0) => format!("giving it yourself, {},", self.el.how_to_give(first)),
                _ => format!(
                    "giving {} yourself, {}",
                    short(first),
                    self.el.how_to_give(first)
                ),
            };
            let rest = match beside.len() {
                0 => "",
                1 => ", and giving the other in its own place,",
                _ => ", and giving the others in their own places,",
            };
            let what = format!(
                "{} {} was filled in with a large term",
                crate::report::LARGE_SOLUTION_NOTE,
                first.describe()
            );
            let mut said = match k {
                0 => format!("{what} ({steps} steps to write out){others}; {how}{rest} may {gain}"),
                _ => format!("{what} too ({steps} steps){others}"),
            };
            if k + 1 == places.len() && made.large.len() > TOLD {
                said += &format!(
                    " (this declaration has more large solutions than the {TOLD} that its notes list)"
                );
            }
            self.el
                .notes
                .push(Note::new(span(*at), NoteKind::LargeSolution, said));
        }
    }

    /// The rows of what was solved late, and a note on the longest wait if that took half of a finished elaboration's steps.
    fn solved_late(&mut self) {
        const A_LONG_WAIT: u64 = 20_000;
        let made = self.made;
        let steps = made.steps + made.calls.iter().map(|it| it.1).sum::<u64>();
        let finished = made.stop.is_none() && made.unsolved.is_empty() && made.holes.is_empty();
        for (k, it) in (0..).zip(made.solved_late.iter().filter(|it| 100 * it.steps >= steps)) {
            self.names
                .extend(it.binder.iter().map(|(x, name)| (x.0, &**name)));
            let (left_out, at) = (self.origin(it.at, it.origin), span(it.at));
            self.el
                .solved_late
                .push((left_out.describe(), at, it.steps));
            if k > 0 || !finished || it.steps < A_LONG_WAIT.max(steps / 2) {
                continue;
            }
            // (nothing is said of a call that the text doesn't show so: a host built it, or a `use` line renamed its head)
            let text = self.el.written_at(at);
            let what = match &left_out {
                Origin::Placeholder { .. } if text == "_" => "a term in place of `_`".to_string(),
                Origin::Implicit { head, .. } | Origin::Field { con: head, .. }
                    if (head.rsplit('.').take(1).flat_map(|name| name.split('◌')))
                        .all(|part| text.contains(part)) =>
                {
                    format!(
                        "{}, {},",
                        left_out.describe(),
                        self.el.how_to_give(&left_out)
                    )
                }
                _ => continue,
            };
            let said = format!(
                "{} writing {what} may speed this declaration up, because comparisons ran for {} of its {steps} steps without it. `antt info` at this place shows what antt filled in",
                crate::report::SOLVED_LATE_NOTE,
                it.steps.min(steps),
            );
            self.el
                .notes
                .push(Note::new(at, NoteKind::SolvedLate, said));
        }
    }

    fn never_holds(
        &mut self,
        at: Place,
        face: Shown,
        (text, how): (antt_tree::syntax::TmId, Dead),
    ) {
        use super::{More, Written};
        let (cx, face) = (self.cx(face), self.tm(face));
        let phi = self.el.cof_val(&cx, self.st, face);
        let node = self.node_of(text);
        let one = [node];
        let written = match how {
            Dead::Term => Written::Term(node),
            Dead::InAV => Written::InAV(node),
            Dead::AtAPartialType => Written::AtAPartialType(node),
            Dead::Section => Written::Section(node),
            Dead::Binders => Written::TermsAnd(&one, More::Binders),
            Dead::Patterns { block } => {
                Written::TermsAnd(&one, More::Patterns(block.then_some(&[])))
            }
            Dead::Telescope => Written::TermsAnd(&one, More::Telescope),
            Dead::TubeInAFace => Written::TubeInAFace(node, span(at)),
        };
        self.el.passed_over(&cx, self.st, &phi, written);
        for it in std::mem::take(&mut self.el.dead) {
            (self.el).note_once(Note::new(it.at, NoteKind::NeverHolds, it.message()));
        }
    }

    fn unfolds_nothing(&self, it: &antt_tree::made::Note) -> String {
        let Thing::Item(g) = it.of[0] else {
            unreachable!("an item")
        };
        let in_a_form = |k| match self.tree[antt_tree::syntax::TmId::new(k)] {
            antt_tree::syntax::Tm::Unfold(names, _) => {
                self.tree[names].iter().any(|name| name.at == it.place)
            }
            _ => false,
        };
        let place = match (0..self.tree.tms()).any(in_a_form) {
            true => "`unfold … in`",
            false => "`unfolding` line",
        };
        let row = self.el.seen.row(GlobalId(g.0));
        let name = crate::names::shown(&row.name);
        match row.axiom {
            true => format!(
                "`{name}` is an axiom, which has no body: on this {place} the name unfolds nothing"
            ),
            false => format!(
                "`{name}` is an `abbrev` with no `unfolding` line of its own, so it unfolds everywhere already: on this {place} the name does nothing and can go"
            ),
        }
    }

    /// The note on each `elim` at a term in which a goal or the refusal lies.
    fn elims_at_terms(&mut self, refusal: Option<&ElabError>) {
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        let contexts = std::mem::take(&mut self.at_holes);
        for e in (0..self.tree.tms()).map(Node::new) {
            let Text::Elim {
                subject: Some(subject),
                motives,
                ..
            } = self.tree[e]
            else {
                continue;
            };
            let whole = span(self.tree.at(e));
            let refusal = refusal.filter(|it| whole.covers(it.span));
            let cx = contexts.iter().find(|it| whole.covers(it.0));
            if let (true, Some((_, cx))) = (motives.is_empty(), cx) {
                let subject = Some(self.node_of(subject));
                (self.el).note_an_elim_at_a_term(cx, subject, refusal, whole);
            }
        }
    }
}

/// What stands for each blank, each helper, and each blank that is written out.
type Instead<'a> = (
    &'a Map<u32, Remade>,
    &'a Map<u32, MetaId>,
    &'a Map<u32, TmId>,
);

/// Whether a type or an argument has a formula that holds by itself, or by a variable that is only a part of it. What a signature assumes for its clauses is shown in none.
fn holds_otherwise(tree: &antt_tree::Tree) -> bool {
    use antt_tree::syntax::{Cof, Dim, Tm as Text, TmId as Node};
    let (mut todo, mut assumed) = (Vec::new(), vec![false; tree.tms()]);
    for d in (0..tree.decls()).map(DeclId::new) {
        let DeclKind::Function { ty: mut rest, .. } = tree[d].kind else {
            continue;
        };
        while let Text::Pi(binders, cod) = tree[rest] {
            tree[binders]
                .iter()
                .for_each(|it| assumed[it.ty.ix()] = true);
            rest = cod;
        }
    }
    for e in (0..tree.tms()).map(Node::new) {
        match tree[e] {
            Text::Prf(it) | Text::Cof(it) if !assumed[e.ix()] => todo.push((it, false)),
            Text::Sub(_, all) => todo.extend(tree[all].iter().map(|it| (it.cof, false))),
            _ => {}
        }
    }
    while let Some((it, a_part)) = todo.pop() {
        match tree[it] {
            Cof::Eq(Dim::Zero, Dim::Zero) | Cof::Eq(Dim::One, Dim::One) => return true,
            Cof::Eq(Dim::Var(x), Dim::Var(y)) if x == y => return true,
            Cof::Var(_) if a_part => return true,
            Cof::And(a, b) => todo.extend([(a, a_part), (b, a_part)]),
            Cof::Or(a, b) => todo.extend([(a, true), (b, true)]),
            Cof::Forall(_, it) => todo.push((it, true)),
            _ => {}
        }
    }
    false
}

/// `t`, a term over `depth` variables, if it is a metavariable at variables.
fn open_at(ts: &antt_terms::syntax::Terms, mut t: TmId, depth: u32) -> Option<OpenAt> {
    let mut levels = Vec::new();
    loop {
        t = match ts.get(t) {
            Tm::App(f, x) if let Tm::Var(x) = ts.get(x) => {
                levels.push(depth.checked_sub(x.0 + 1)?);
                f
            }
            Tm::Meta(m) => break Some((m, levels.into_iter().rev().collect())),
            _ => break None,
        }
    }
}

/// `?m x̄`, if `t` is `λ ȳ. ?m x̄ ȳ`.
fn a_blank_under_lambdas(
    ts: &antt_terms::syntax::Terms,
    mut t: TmId,
    depth: u32,
) -> Option<(TmId, OpenAt)> {
    let mut under = depth;
    while let Tm::Lam(_, body) | Tm::ILam(_, body) = ts.get(t) {
        (t, under) = (body, under + 1);
    }
    let (m, mut levels) = open_at(ts, t, under).filter(|_| under > depth)?;
    let own = levels.split_off(levels.len().checked_sub((under - depth) as usize)?);
    (own.into_iter().eq(depth..under) && levels.iter().all(|l| *l < depth)).then_some(())?;
    let at = |f, l: &u32| ts.add(Tm::App(f, ts.add(Tm::Var(Ix(depth - 1 - l)))));
    Some((levels.iter().fold(ts.add(Tm::Meta(m)), at), (m, levels)))
}

/// `t` with that variable for each `⊤` in it.
fn as_assumed(
    ts: &antt_terms::syntax::Terms,
    st: &mut Reader<'_, '_>,
    t: TmId,
    index: u32,
) -> TmId {
    termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |_, under, node| {
        (node != t && ts.get(node) == Tm::CofTop).then(|| ts.add(Tm::Var(Ix(index + under))))
    })
}

/// `t` without the `let`s by which an `elim` with a motive names the variable that it matches on.
fn subjects_in_place(ts: &antt_terms::syntax::Terms, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    st.m.meter.probe();
    let named = |node| match node {
        Tm::Let(_, _, x, body) if let (Tm::Var(_), Tm::App(f, on)) = (ts.get(x), ts.get(body)) => {
            (ts.get(on) == Tm::Var(Ix(0)) && !antt_text::print::occurs(ts, f, 0))
                .then_some((x, body))
        }
        _ => None,
    };
    let mut any = false;
    ts.for_each_reachable(&[t], |_, node| any |= named(node).is_some());
    if !any {
        return t;
    }
    termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |st, _, node| {
        let (x, body) = named(ts.get(node))?;
        let body = subjects_in_place(ts, st, body);
        Some(termmap::subst0(ts, st, body, x))
    })
}

/// `t` with each blank at its context's entries written as its metavariable at its spine.
fn put_metas(
    ts: &antt_terms::syntax::Terms,
    st: &mut Reader<'_, '_>,
    t: TmId,
    memo: &mut termmap::NodeMemo,
    of @ (metas, helpers, instead): Instead<'_>,
) -> TmId {
    if let Some(&known) = memo.get(&t) {
        return known;
    }
    st.m.meter.probe();
    let mut put = |st: &mut Reader<'_, '_>, a| put_metas(ts, st, a, memo, of);
    let made = match ts.get(t) {
        Tm::Def(d, _) => helpers.get(&d.0).map_or(t, |m| ts.add(Tm::Meta(*m))),
        Tm::ExtApp(parts) if let Tm::Meta(MetaId(b @ FIRST_BLANK..)) = ts.get(ts.arg(parts, 0)) => {
            let part = |k: u32| ts.arg(parts, k as usize);
            let (Tm::Var(Ix(shared)), Tm::Var(Ix(skipped))) = (ts.get(part(1)), ts.get(part(2)))
            else {
                unreachable!("two counts")
            };
            let (m, spine, depth) = &metas[&(b - FIRST_BLANK)];
            let mut arg = |st: &mut Reader<'_, '_>, level: u32| match level.checked_sub(shared) {
                None => ts.add(Tm::Var(Ix(skipped + shared - 1 - level))),
                Some(k) if 3 + k < parts.len() as u32 => put(st, part(3 + k)),
                Some(_) => ts.add(Tm::Prf),
            };
            match instead.get(&(b - FIRST_BLANK)) {
                _ if *depth == u32::MAX => ts.add(Tm::Meta(*m)),
                Some(&solution) => {
                    let args = Vec::from_iter((0..*depth).map(|level| arg(st, level)));
                    termmap::instantiate_a_graph(ts, st, solution, &args, &mut Default::default())
                }
                None => spine
                    .iter()
                    .fold(ts.add(Tm::Meta(*m)), |f, &(level, none)| {
                        let arg = level
                            .map(|it| arg(st, it))
                            .filter(|a| ts.get(*a) != Tm::Prf);
                        ts.add(Tm::App(f, arg.unwrap_or(none)))
                    }),
            }
        }
        _ => {
            let kids = Vec::from_iter(ts.children_under(t).into_iter().map(|it| it.0));
            let new = Vec::from_iter(kids.iter().map(|it| put(st, *it)));
            if new == kids { t } else { ts.rebuild(t, &new) }
        }
    };
    memo.insert(t, made);
    made
}

fn depths_and_leaves(steps: &[(Context, Step<u32>)]) -> Vec<(u32, Context)> {
    let mut all = Vec::<(u32, Context)>::new();
    for (k, (outer, step)) in (0..).zip(steps) {
        let (depth, leaf) = outer.map_or((0, None), |k| all[k as usize]);
        all.push(match step {
            Step::Bind { .. } => (depth + 1, leaf),
            Step::Mark(Mark::Leaf(_)) => (depth, Some(k)),
            _ => (depth, leaf),
        });
    }
    all
}

fn decided_by_matches(steps: &[(Context, Step<u32>)]) -> crate::hash::Set<u32> {
    let (mut depths, mut all) = (Vec::<u32>::new(), crate::hash::Set::new());
    for (outer, step) in steps {
        let before = outer.map_or(0, |k| depths[k as usize]);
        depths.push(before + u32::from(matches!(step, Step::Bind { .. })));
        if let Step::Mark(Mark::Leaf(leaf)) = step {
            let up = std::iter::successors(*outer, |k| steps[*k as usize].0);
            all.extend(up.take_while(|k| depths[*k as usize] > leaf.own[1]));
        }
    }
    all
}
