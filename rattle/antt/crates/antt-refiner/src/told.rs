// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a group tells: the terms that findings show, goals, hovers, notes, and what is left open. Nothing is read back before the group
//! ends.

use crate::rules::of_a_term;
use crate::unify::{self, Problem};
use crate::wait::{Late, Mark as Since, On, Role, Site};
use crate::{Cx, El, Named, Res, cx};
use antt_tree::finding::parts::{PairThatWaited, SidesThatWaited, Solvers};
use antt_tree::finding::{
    Blank, BlankOrigin, BlankTold, BoundaryMismatch, CannotInfer, Context, Held, Holds, Kind,
    LevelOrigin, Mark as Marked, Matter, Meta, Shown, ShownLevel, Step, Stopped as StoppedAt, Sym,
    Thing, TypeMismatch, Unsolved, Waiting, Why,
};
use antt_tree::ids::Sort;
use antt_tree::made::{Doing, OwnWork};
use antt_tree::made::{Hole, HoleIs, Hover, Made, Note, NoteKind, OfACall, Phase, SolvedLate};
use antt_tree::syntax::{DeclId, Origin, Pat, Tm as Text, TmId, Var};
use antt_tree::{Finding, Place};
use antt_values::{
    self as values, At, BlankId, DefId, Entry, FIRST_BLANK, Level, Machine, Map, Name, Node, Ren,
    Set, Stopped, Tm, Unfinished, Val, View, Writer,
};

/// The work that the head form of a pattern variable's type may take: some 3,000 steps.
const HEAD_WORK: u64 = 1 << 14;

/// The steps after which two calls are shown at a stop, at most.
const A_TRIAL: u64 = 1_000_000;

/// The head form of a type, as far as no seal is opened.
fn short_of_a_seal(m: &mut Machine, mut ty: Val) -> Val {
    loop {
        ty = m.peek(ty);
        ty = m.open(ty);
        match m.view(ty) {
            View::Call(d, ..) if m.is_sealed(d) => return ty,
            _ if ty.waits() => ty = m.step(ty),
            _ => return ty,
        }
    }
}

/// Whether a type shows its former with nothing computed: as it stands, or at the head of a few bodies.
fn shows_its_former(m: &mut Machine, ty: Val) -> bool {
    let ty = m.peek(ty);
    let ty = m.open(ty);
    let View::Call(mut d, ..) = m.view(ty) else {
        return !ty.waits();
    };
    for _ in 0..8 {
        let Some(body) = m.body_text(d, values::Held::NONE) else {
            return false;
        };
        match m.node(m.terms.head_of(m.terms.lams(body).1)) {
            Node::Def(next, _) => d = next,
            head => return matches!(head, Node::Data(..) | Node::Record(..) | Node::Pi(..)),
        }
    }
    false
}

#[derive(Clone, Copy)]
enum Showing {
    /// with its type or `NONE`, under so many variables, of which those past the context have no names
    Value(Val, Val, u32),
    Term(Tm),
    /// solved blanks stay in it
    AsItIs(Tm),
    /// it took too long to find out
    Nothing,
}

/// An omitted argument that the type of a written one has told.
#[derive(Clone, Copy)]
pub struct FoundByAMatch {
    pub cx: Cx,
    pub call: TmId,
    pub at: Place,
    pub what: BlankOrigin,
    /// its type and value
    pub is: [Val; 2],
    pub by: Place,
}

/// Work for what is told alone. It is done when the run has ended, so that it spends none of the run's steps.
enum Later {
    /// a pattern has bound the variable at this type; whether it stands in a match, and whether seals are opened for its type
    Pattern(Var, Val, [bool; 2]),
    Work(Box<dyn FnOnce(&mut El<'_, '_>, &mut Made)>),
    /// it bounds each of its parts
    InParts(Box<dyn FnOnce(&mut El<'_, '_>, &mut Made)>),
}

#[derive(Default)]
pub struct Told {
    /// the work that had been done when the telling began
    pub began: u64,
    later: Vec<Later>,
    shown: Vec<(Cx, Showing)>,
    levels: Vec<Level>,
    holes: Vec<(TmId, Hole)>,
    pub hovers: Vec<(Cx, crate::hover::Noted)>,
    /// the note of the head that is applied next; how many readings of clauses have begun
    pub head: Option<u32>,
    pub copies: u32,
    pub unnamed: Vec<Vec<u32>>,
    notes: Vec<Note>,
    /// beside a hole: what a match has found that is open, with the type of its place
    pub found_at: Vec<[Val; 2]>,
    /// how many hovers stood before a reading whose recursion was refused, and that reading's
    pub refused_hovers: (usize, Vec<(Cx, crate::hover::Noted)>),
    served: Vec<[Shown; 2]>,
    /// for a refusal at a limit: the innermost text that is being read, and the outermost comparison, with whether it is of types
    pub in_hand: Option<TmId>,
    /// the patterns or clauses at which the run stands while no term is in hand
    pub stands_at: Option<Place>,
    pub bodies_read: Vec<u32>,
    /// definitions that the group has made, each with its type and body; those that were withdrawn are shown so
    pub made: Vec<(DefId, [Tm; 2])>,
    pub withdrawn: Vec<(DefId, [Tm; 2])>,
    /// of a stand-in that was given up, what it waited for
    pub waited_for: Map<u32, On>,
    /// the holes that trials met and dropped
    dropped: Vec<(TmId, Hole)>,
    /// the row of the last field with implicit places that was projected
    pub field: Option<antt_tree::Item>,
    /// in a run that guesses: what was open at a guess
    pub guessed: Vec<BlankId>,
    /// notes on patterns, until their turn comes
    warnings: Vec<Note>,
    /// in such a run, the comparisons that met a blank
    pub compared: Vec<(crate::unify::Pair, crate::wait::Site)>,
    /// in such a run, where the run before it was refused
    pub refused_at: Option<Place>,
    /// of a `let`, by its row: the terms of its type, if that is written, and of its value
    lets: Map<u32, (Option<Tm>, Tm)>,
    pub looked_up: Vec<(Shown, Place, [Thing; 2])>,
    pub level_lists: Vec<(Place, Vec<Level>)>,
    /// the type of a call whose rest waits, and for what
    pub types_that_wait: Vec<(BlankId, BlankId)>,
    pub determined: Vec<(DeclId, Vec<Option<antt_tree::rows::How>>)>,
    /// the phase in progress, the work done when it began, and that of each phase so far
    phases: (Phase, u64, [u64; 6]),
    of_holes: Vec<(Meta, Blank)>,
    /// with the steps of the piece whose term is counted
    own_work: Vec<(Option<BlankId>, u64, OwnWork)>,
    /// of the terms that the writer is asked for
    pub places: Vec<Place>,
    /// the projections of the `open` line that was read last
    pub fields_opened: Vec<Tm>,
    /// the text at whose check each blank was solved
    pub solved_at: Map<u32, Place>,
    /// where a comparison waits for what a tactic's choice may not decide
    pub chosen_at: Set<Place>,
    /// the arguments that are given by name, each with the number of its slot
    pub given_by_name: Vec<(usize, crate::skeleton::Implicit, TmId)>,
    /// the argument whose type is being matched with its place's, and its call
    pub matched: Option<(Place, TmId)>,
    /// the call whose result is being matched with the goal
    pub met: Option<Place>,
    pub found: Vec<FoundByAMatch>,
    /// what a match has found and took long to write, or a blank stands for: that blank, what was left out, and the steps
    pub written: Vec<(Option<u32>, Cx, Place, BlankOrigin, u64)>,
    /// what showing the term in hand may take, if that is more than usual
    room: u64,
    /// the type that an entry had before a match gave it this one, which names nothing dead; and the context that ends in it
    pub stated_so: Map<(u32, Val), (Val, values::Cx)>,
    /// how many types of entries were read so
    roomy: u8,
    pub narrowed: Vec<(Blank, Option<Blank>)>,
    pub refined_levels: Vec<(u32, Blank)>,
    pub ahead: Vec<(TmId, Vec<Option<Thing>>)>,
    pub comparing: Option<(Cx, Place, bool, [Val; 2])>,
    /// the first comparison that was left to the kernel and took more than the words' room
    pub dear: Option<(Cx, Place, bool, [Val; 2])>,
    /// `comparing` and `again` when it was made, if it had been put off
    pub around_the_dear: Option<((Cx, Place, bool, [Val; 2]), (Cx, Place))>,
    pub more_are_dear: bool,
    /// the first few of them
    pub all_dear: Vec<(Cx, Place, bool, [Val; 2])>,
    pub unfinished: Option<Unfinished>,
    /// the comparison that had been put off and is being run again
    pub again: Option<(Cx, Place)>,
    /// the handles that tactics' words hold
    of_calls: Vec<std::ops::Range<usize>>,
    /// the implicit arguments of which it is being asked what determines them, and whose they are
    pub examined: Option<(Thing, Vec<Name>)>,
    /// what a tactic was deciding when a limit stopped it
    pub doing: Option<u32>,
    /// the steps of the task of the call that a limit stopped
    pub steps_of_the_call: u64,
}

#[derive(Clone, Copy)]
pub struct Mark([usize; 4]);

impl Told {
    pub fn mark(&self) -> Mark {
        let (holes, hovers) = (self.holes.len(), self.hovers.len());
        Mark([holes, hovers, self.notes.len(), self.later.len()])
    }

    /// All that `make` shows is wanted.
    pub fn for_a_call(el: &mut El, make: impl FnOnce(&mut El)) {
        let from = el.told.shown.len();
        make(el);
        el.told.of_calls.push(from..el.told.shown.len());
    }

    /// Forgets the holes that trials have dropped from `keep` on, and gives how many are left.
    pub fn keep_dropped(&mut self, keep: usize) -> usize {
        self.dropped.truncate(keep);
        self.dropped.len()
    }

    /// Takes out what an editor is told since the mark, and gives the goals among it.
    pub fn goals_since(&mut self, Mark([_, hovers, ..]): Mark) -> Vec<(Cx, crate::hover::Noted)> {
        let goal = |it: &(Cx, _)| matches!(it.1, crate::hover::Noted::Goal(..));
        self.hovers.drain(hovers..).filter(goal).collect()
    }

    pub fn back_to(&mut self, Mark([holes, hovers, notes, later]): Mark) {
        self.later.truncate(later);
        self.dropped.extend(self.holes.drain(holes..));
        self.hovers.truncate(hovers);
        self.notes.truncate(notes);
    }
}

pub fn blank(b: BlankId) -> Blank {
    Blank(b.0)
}

pub fn meta(on: On) -> Meta {
    match on {
        On::Blank(b) => Meta::Blank(blank(b)),
        On::Level(p) => Meta::Level(p - FIRST_BLANK),
    }
}

/// A name of the kernel's, as a finding names it.
pub fn sym(name: Name) -> Sym {
    Sym(name.0)
}

/// From the first place to the end of the last. A host's ticket has no extent: beside it stands the range, and of two the first.
pub fn up_to(first: Place, last: Place) -> Place {
    const TICKET: u32 = 1 << 31;
    match (first.start >= TICKET, last.start >= TICKET) {
        (_, true) => first,
        (true, false) => last,
        _ => Place {
            start: first.start.min(last.start),
            end: first.end.max(last.end),
        },
    }
}

impl El<'_, '_> {
    fn showing(&mut self, cx: Cx, it: Showing) -> Shown {
        self.told.shown.push((cx, it));
        Shown(self.told.shown.len() as u32 - 1)
    }

    pub fn show(&mut self, cx: Cx, v: Val) -> Shown {
        self.show_at(cx, v, Val::NONE)
    }

    /// With its type, which some values need to be read; `NONE` for a type.
    pub fn show_at(&mut self, cx: Cx, v: Val, ty: Val) -> Shown {
        self.showing(cx, Showing::Value(v, ty, cx.depth()))
    }

    /// A value whose variables lie below `top`, perhaps beyond the context.
    pub fn show_below(&mut self, cx: Cx, v: Val, top: u32) -> Shown {
        self.showing(cx, Showing::Value(v, Val::NONE, top))
    }

    pub fn show_tm(&mut self, cx: Cx, t: Tm) -> Shown {
        self.showing(cx, Showing::Term(t))
    }

    /// What `find` gives, or nothing at `cx` if it stops.
    pub fn show_found(&mut self, cx: Cx, find: impl FnOnce(&mut Self) -> (Cx, Tm)) -> Shown {
        match self.unless_it_stops(find) {
            Some((cx, t)) => self.show_tm(cx, t),
            None => self.showing(cx, Showing::Nothing),
        }
    }

    /// Whether what serves display alone is kept in this run. If not, a refusal is worded by another. A tactic's note can show terms in
    /// any run.
    pub fn tells(&self) -> bool {
        self.mode.hovers || self.tells_without_hovers()
    }

    pub fn tells_without_hovers(&self) -> bool {
        self.wording || self.sketch || self.tree.calls() > 0
    }

    /// Gives the one that was in progress.
    pub fn phase(&mut self, next: Phase) -> Phase {
        let ((now, since, spent), done) = (&mut self.told.phases, self.m.meter.steps());
        spent[*now as usize] += done.saturating_sub(std::mem::replace(since, done));
        std::mem::replace(now, next)
    }

    pub fn in_phase<T>(&mut self, phase: Phase, work: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.phase(phase);
        let found = work(self);
        self.phase(outer);
        found
    }

    /// Shares of `steps` that add up to it.
    pub fn phases(&mut self, steps: u64) -> [u64; 6] {
        self.phase(Phase::Terms);
        let spent = self.told.phases.2.map(u128::from);
        let all = spent.iter().sum::<u128>().max(1);
        let mut shares = spent.map(|it| (it * u128::from(steps) / all) as u64);
        let most = (0..6).max_by_key(|&k| shares[k]).expect("six");
        shares[most] += steps - shares.iter().sum::<u64>();
        shares
    }

    /// Work that began at so many steps has ended, and may have made this term.
    #[inline]
    pub fn did(&mut self, doing: Doing, whose: Option<BlankId>, began: u64, made: Option<Tm>) {
        let now = self.m.meter.steps();
        let took = now.saturating_sub(began);
        if took >= 10_000 && 100 * took >= now {
            self.was_dear(doing, whose, took, made);
        }
    }

    #[cold]
    fn was_dear(&mut self, doing: Doing, whose: Option<BlankId>, took: u64, made: Option<Tm>) {
        use BlankOrigin::{Component, Pruned, Refined};
        let whole = |&b: &BlankId| match self.origin(b).what {
            Component { from, .. } | Pruned { from, .. } | Refined { from, .. } => {
                Some(BlankId(from.0))
            }
            _ => None,
        };
        let whose = std::iter::successors(whose, whole).last();
        let term = made.map(|t| self.m.terms.sizes(t, (took / 16).min(1_000_000)));
        let all = &mut self.told.own_work;
        match (all.iter_mut()).find(|it| (it.0, it.2.doing) == (whose, doing)) {
            Some((_, dearest, row)) => {
                row.steps += took;
                if took > *dearest && term.is_some() {
                    (*dearest, row.term) = (took, term);
                }
            }
            None => {
                let (steps, of) = (took, whose);
                let whose = None;
                let row = OwnWork {
                    doing,
                    whose,
                    steps,
                    term,
                };
                all.push((of, term.map_or(0, |_| took), row));
            }
        }
    }

    /// The five pieces that took the most steps.
    pub(crate) fn own_work(&mut self) -> Vec<OwnWork> {
        use BlankOrigin::{Field, Implicit, Written};
        let mut all = std::mem::take(&mut self.told.own_work);
        all.sort_by_key(|it| std::cmp::Reverse(it.2.steps));
        let whose = |b: BlankId| {
            let it = self.origin(b);
            let binder = match it.what {
                Implicit { binder: x, .. } | Field { field: x, .. } => match x {
                    Thing::Implicit(x) | Thing::Instance(x) => Some(x),
                    _ => return None,
                },
                Written => None,
                _ => return None,
            };
            let binder = binder.map(|x| (x, self.m.text_of(Name(x.0))));
            (self.ambient(it.cx).header == 0).then_some((it.at, it.what, binder))
        };
        let row = |(of, _, row): (Option<_>, _, _)| OwnWork {
            whose: of.and_then(whose),
            ..row
        };
        all.into_iter().take(5).map(row).collect()
    }

    /// Before the binder of the argument that the signature calls so.
    pub fn before_the_argument(&mut self, cx: Cx, name: Name) -> Cx {
        match name != Name(0) && self.tells() {
            true => self.mark_cx(cx, Marked::Argument(sym(name))),
            false => cx,
        }
    }

    /// The last `n` entries stand for the open places of a section.
    pub fn has_open_places(&mut self, cx: Cx, n: u32) -> Cx {
        let these = (cx.depth() - n..cx.depth()).filter(|_| self.tells());
        let these = Vec::from_iter(these);
        (these.into_iter()).fold(cx, |cx, l| self.mark_cx(cx, Marked::SectionsPlace(l)))
    }

    /// A refusal of the kernel's that names the term stands there.
    pub fn stands_at(&mut self, t: Tm, at: Place) {
        if self.wording {
            self.items.writer.asked.push(t);
            self.told.places.push(at);
        }
    }

    /// `before_the_argument`, if the places ahead are a signature's: those of a record's field are no arguments.
    pub fn before_the_place(&mut self, cx: Cx, ahead: u32, name: Name) -> Cx {
        match ahead != 0 && self.tells() && self.are_of_a_signature(ahead) {
            true => self.before_the_argument(cx, name),
            false => cx,
        }
    }

    /// The `let` that has just been bound is shown by these terms.
    pub fn as_written(&mut self, inner: Cx, ty: Option<Tm>, value: Tm) {
        if self.tells() {
            let binds = |&row: &u32| matches!(self.names.row(row).2, Named::Level(_));
            let mut up =
                std::iter::successors(Some(inner.last_row()), |&r| Some(self.names.row(r).0));
            let row = up.find(binds).expect("a row binds the `let`");
            self.told.lets.insert(row, (ty, value));
        }
    }

    /// The blank was pruned for the scope of another, or at two values of its own.
    pub fn note_narrowed(&mut self, b: BlankId, on_behalf: Option<BlankId>) {
        if self.wording {
            self.told.narrowed.push((blank(b), on_behalf.map(blank)));
        }
    }

    pub fn note_served(&mut self, cx: Cx, served: Tm, call: Tm) {
        if self.tells() {
            let both = [served, call].map(|t| self.show_tm(cx, t));
            self.told.served.push(both);
        }
    }

    /// Of what is open, what is written is named first, and a level last.
    pub fn rank_in_words(&self, on: On) -> u8 {
        match on {
            On::Blank(b) => u8::from(self.origin(b).what != BlankOrigin::Written),
            On::Level(_) => 2,
        }
    }

    pub fn show_level(&mut self, l: Level) -> ShownLevel {
        self.told.levels.push(l);
        ShownLevel(self.told.levels.len() as u32 - 1)
    }

    pub fn note(&mut self, place: Place, kind: NoteKind, of: Vec<Thing>) {
        self.told.notes.push(Note { place, kind, of });
    }

    /// `work` is done when the run has ended, unless a trial that asked for it is dropped.
    pub fn tell_later(&mut self, work: impl FnOnce(&mut El<'_, '_>, &mut Made) + 'static) {
        self.told.later.push(Later::Work(Box::new(work)));
    }

    pub fn tell_later_in_parts(&mut self, work: impl FnOnce(&mut El<'_, '_>, &mut Made) + 'static) {
        self.told.later.push(Later::InParts(Box::new(work)));
    }

    /// `compiled`: by the compiler of matches.
    pub fn a_pattern_binds(&mut self, var: Var, ty: Val, [in_a_match, compiled]: [bool; 2]) {
        if matches!(self.tree[var].origin, Origin::Written | Origin::Given) {
            let name = self.tree.name(self.tree[var].name);
            let opens = compiled || name.starts_with(|c: char| c.is_ascii_uppercase());
            (self.told.later).push(Later::Pattern(var, ty, [in_a_match, opens]));
        }
    }

    fn tell_what_was_put_off(&mut self, made: &mut Made) {
        let of_patterns = |it: &mut Later| matches!(it, Later::Pattern(..));
        let patterns = Vec::from_iter(self.told.later.extract_if(.., of_patterns));
        for it in std::mem::replace(&mut self.told.later, patterns) {
            match it {
                Later::InParts(work) => work(self, made),
                Later::Work(work) => _ = self.unless_it_stops(|el| work(el, made)),
                Later::Pattern(..) => unreachable!("taken out"),
            }
        }
        self.look_at_patterns();
        self.told.notes.append(&mut self.told.warnings);
    }

    /// Finds the variables that are spelled like constructors.
    pub(crate) fn look_at_patterns(&mut self) {
        let (mut bound, mut first, mut several) = (Vec::new(), Map::default(), Set::default());
        let mut dear = Vec::new();
        let of_patterns = |it: &mut Later| matches!(it, Later::Pattern(..));
        for it in Vec::from_iter(self.told.later.extract_if(.., of_patterns)) {
            let Later::Pattern(var, ty, [in_a_match, opens]) = it else {
                unreachable!("of a pattern")
            };
            let look = |m: &mut Machine| match (shows_its_former(m, ty), opens) {
                (shows, true) => (shows, m.force(ty)),
                (shows, false) => (shows, short_of_a_seal(m, ty)),
            };
            let head = self.unless_it_stops(|el| el.m.within(HEAD_WORK, look));
            let (shows, head) = head.flatten().unzip();
            dear.extend((opens && head.is_none()).then_some(var));
            let sort = match head.map(|it| self.m.view(it)) {
                Some(View::Data(data, sort, ..)) => {
                    let data = self.m.outer_id(data.0).1;
                    Some(Sort { data, sort })
                }
                _ => None,
            };
            let shows = shows == Some(true);
            if !shows && *first.entry(var).or_insert(sort) != sort {
                several.insert(var);
            }
            bound.extend(sort.map(|sort| (var, sort, in_a_match, shows)));
        }
        let (tree, looks, mut told) = (self.tree, self.looks, Set::default());
        let spelled =
            |it: &&(Var, Sort, _, _)| looks.may_be_meant(it.1, tree.name(tree[it.0].name), false);
        let exact = Set::from_iter(bound.iter().filter(spelled).map(|it| it.0));
        // (a variable that the text goes on to use was meant as one)
        let named = |e| match tree[TmId::new(e)] {
            Text::Var(x) => Some(x),
            _ => None,
        };
        let used = std::cell::LazyCell::new(|| Set::from_iter((0..tree.tms()).filter_map(named)));
        for (var, sort, in_a_match, shows) in bound {
            // (at types that are computed, a near spelling counts only if they come to one; the very spelling goes first)
            let near = in_a_match && (shows || !several.contains(&var)) && !exact.contains(&var);
            let info = self.tree[var];
            if !told.contains(&var)
                && (self.looks).may_be_meant(sort, self.tree.name(info.name), near)
            {
                told.insert(var);
                if near && used.contains(&var) {
                    continue;
                }
                let kind = NoteKind::VariableLikeAConstructor {
                    var,
                    sort,
                    in_a_match,
                };
                let (place, of) = (info.at, Vec::new());
                self.told.warnings.push(Note { place, kind, of });
            }
        }
        for var in dear.into_iter().filter(|&var| told.insert(var)) {
            let (place, kind, of) = (tree[var].at, NoteKind::VariableAtADearType(var), Vec::new());
            self.told.warnings.push(Note { place, kind, of });
        }
    }

    /// The goal of the hole `e`.
    pub fn a_hole(&mut self, e: TmId, hole: Hole) {
        self.told.holes.push((e, hole));
    }

    /// The boundary of the goal for which this blank stands.
    pub fn goals_boundary(
        &mut self,
        b: BlankId,
    ) -> Option<&mut Vec<(Shown, Shown, Option<Shown>)>> {
        self.told
            .holes
            .iter_mut()
            .find_map(|it| match &mut it.1.is {
                HoleIs::Goal {
                    blank: its,
                    boundary,
                    ..
                } if *its == blank(b) => Some(boundary),
                _ => None,
            })
    }

    /// A hole is out of reach only if no visit has come to it.
    pub fn one_word_of_each_hole(&mut self) {
        let reached = |it: &Hole| matches!(it.is, HoleIs::Goal { .. });
        let all = self.told.holes.iter().filter(|it| reached(&it.1));
        let mut told = Set::from_iter(all.map(|it| it.0));
        (self.told.holes).retain(|it| reached(&it.1) || told.insert(it.0));
    }

    pub fn only_goals_since(&mut self, met: usize) {
        let later = self.told.holes.split_off(met.min(self.holes_met()));
        let reached = |it: &(TmId, Hole)| matches!(it.1.is, HoleIs::Goal { .. });
        self.told.holes.extend(later.into_iter().filter(reached));
    }

    /// Notes dead text first.
    pub fn nothing_is_told(&mut self) -> bool {
        self.note_dead_text();
        self.told.holes.is_empty() && self.told.notes.is_empty() && self.told.later.is_empty()
    }

    pub fn was_met(&self, hole: TmId) -> bool {
        self.told.holes.iter().any(|it| it.0 == hole)
    }

    pub fn holes_met(&self) -> usize {
        self.told.holes.len()
    }

    /// A comparison that `waits` is shown as it was asked; one that has failed, if else a call of a call would be lost.
    fn sides(&mut self, cx: Cx, what: Result<Problem, [Level; 2]>, waits: bool) -> SidesThatWaited {
        match what {
            Ok(Problem::Pair(p)) => {
                // (the side that held the blank comes first)
                let mut holds = |v: Val| match waits {
                    true => self.m.open_in(v) != values::Open::Nothing,
                    false => v.meta(),
                };
                let turned = holds(p.b) && !holds(p.a);
                let asked = crate::unify::as_it_stood(self, p);
                let mut of_a_call = |v| match self.m.view(v) {
                    View::Call(.., xs) => (xs.iter().map(|x| self.m.to_call(x))).any(|x| x.waits()),
                    _ => false,
                };
                let outside = asked.depth < p.depth;
                let p = match waits || outside || of_a_call(asked.a) || of_a_call(asked.b) {
                    true => asked,
                    false => p,
                };
                let [a, b] = if turned { [p.b, p.a] } else { [p.a, p.b] };
                let of = p.ty.unwrap_or(Val::NONE);
                SidesThatWaited::Values {
                    left: self.showing(cx, Showing::Value(a, of, p.depth)),
                    right: self.showing(cx, Showing::Value(b, of, p.depth)),
                    ty: (p.ty).map(|ty| self.showing(cx, Showing::Value(ty, Val::NONE, p.depth))),
                }
            }
            Ok(Problem::Sort(b)) => {
                let (mut depth, mut ty) = (self.m.row(b).cx.depth, self.m.row(b).ty);
                let level = loop {
                    ty = self.m.force(ty);
                    let (n, next) = match self.m.view(ty) {
                        View::Type(l) => break l,
                        View::Ext(n, ..) => {
                            let dims = Vec::from_iter((depth..depth + n).map(Val::dim));
                            let dims = self.m.run_of(&dims);
                            (n, self.m.family(ty, dims))
                        }
                        _ => {
                            let dom = self.m.pi_dom(ty);
                            let x = self.m.variable(depth, dom).1;
                            (1, self.m.pi_cod(ty, x))
                        }
                    };
                    (depth, ty) = (depth + n, next);
                };
                let (of, level) = (Meta::Blank(blank(b)), self.show_level(level));
                SidesThatWaited::Universe { of, level }
            }
            Err([a, b]) => SidesThatWaited::Levels {
                left: self.show_level(a),
                right: self.show_level(b),
            },
        }
    }

    fn late(&mut self, what: Result<Problem, [Level; 2]>, reason: Why) -> Finding {
        self.late_at(self.site().clone(), what, reason)
    }

    pub(crate) fn late_at(
        &mut self,
        site: Site,
        what: Result<Problem, [Level; 2]>,
        reason: Why,
    ) -> Finding {
        if let (Late::Says(say), Ok(Problem::Pair(_))) = (&site.late, what) {
            return say(self, reason);
        }
        let (beneath, sides) = (None, self.sides(site.cx, what, false));
        let pair = Box::new(PairThatWaited { beneath, sides });
        match site.late {
            Late::Types | Late::Result => {
                TypeMismatch::ComparisonFailedAfterWaiting { pair, reason }.at(site.at)
            }
            _ => BoundaryMismatch::BoundaryConditionFailedAfterWaiting { pair, reason }.at(site.at),
        }
    }

    pub(crate) fn failed_late(&mut self, problem: Problem, why: Why) -> Finding {
        let written = |b: &BlankId| self.origin(*b).what == BlankOrigin::Written;
        let mut decided = self.has_waited_for();
        // (what has waited for the tactics among its arguments alone is told as if they had come first)
        let called = |b: &BlankId| {
            let it = self.origin(*b);
            let call = it
                .text
                .is_some_and(|e| matches!(self.tree[e], Text::Call(_)));
            let (here, its) = (self.site().at, it.at);
            let inside = here.start <= its.start && its.end <= here.end;
            call && inside && it.what == BlankOrigin::StandIn
        };
        if let (Late::Result, Problem::Pair(part)) = (&self.site().late, problem)
            && decided.iter().all(called)
        {
            let (whole, site) = (unify::from_its_start(self, part), self.site().clone());
            if whole.ty.is_none() && whole.depth == site.cx.depth() {
                let (wanted, found) = (self.show(site.cx, whole.b), self.show(site.cx, whole.a));
                return of_a_term(wanted, found, why).at(site.at);
            }
        }
        decided.retain(|b| written(b) && self.told.solved_at.contains_key(&b.0));
        (self.late(Ok(problem), why)).decided_by(decided.into_iter().map(blank).collect())
    }

    pub(crate) fn levels_failed_late(&mut self, a: Level, b: Level) -> Finding {
        let (one, other) = (self.show_level(a), self.show_level(b));
        self.late(Err([a, b]), Some(Box::new(Solvers::Levels { one, other })))
    }

    /// Something that is compared with the blank names another variable or definition at the former of `ty` than the head of `t`, a term
    /// of `cx`.
    pub(crate) fn another_is_spoken_of(&mut self, b: BlankId, cx: Cx, t: Tm, ty: Val) -> bool {
        let (terms, head) = (self.m.terms, values::data::spine(self.m.terms, t).0);
        let ends = |mut t| {
            while let Node::Pi(_, cod) = terms.node(t) {
                t = cod;
            }
            match terms.node(terms.head_of(t)) {
                Node::Record(r, _) => Some((true, r.0)),
                Node::Data(d, ..) => Some((false, d.0)),
                _ => None,
            }
        };
        let names = |el: &mut Self, former, v, src: u32| {
            let (prefix, dst, stamp) = (src, src, el.m.stamp());
            let all = Ren {
                src,
                prefix,
                dst,
                stamp,
                ..Ren::own(values::Cx::empty(cx.k.env.lv))
            };
            let (Ok(side), mut named, mut open) = (el.m.read(&all, v), false, false) else {
                return false;
            };
            el.m.rewrite(side, &mut |m, part, under| {
                open |= matches!(m.node(part), Node::Blank(id) if id == b);
                let level = terms
                    .var(part)
                    .and_then(|x| (src + under - 1).checked_sub(x));
                let its = match (level.filter(|&l| l < cx.depth()), terms.def(part)) {
                    (Some(l), _) if terms.var(head) != Some(cx.index(l)) => {
                        let ty = m.type_at(cx.k, l);
                        let ty = m.former(ty);
                        m.quote(m.outer(cx.k, l), ty)
                    }
                    (_, Some((d, _))) if terms.def(head).is_none_or(|it| it.0 != d) => {
                        m.type_text(d)
                    }
                    _ => return None,
                };
                named |= ends(its) == former;
                None
            });
            named && !open
        };
        let pairs = self.pairs_that_wait_on(b);
        let any = |el: &mut Self| {
            let ty = el.m.former(ty);
            let former = ends(el.quote(cx, ty));
            let mut sides = pairs
                .iter()
                .flat_map(|it| [(it.a, it.depth), (it.b, it.depth)]);
            former.is_some() && sides.any(|(v, depth)| names(el, former, v, depth))
        };
        self.unless_it_stops(any).unwrap_or(false)
    }

    /// The blanks and levels made since the mark that are open. A stand-in is listed only if nothing else is.
    pub fn unsolved(&mut self, since: Since) -> Vec<Unsolved> {
        self.unsolved_but(since, &[])
    }

    /// `unsolved` at the end of a body, less what the filling of a hole past the blocks' headers may decide.
    pub fn unsolved_in_a_body(&mut self, since: Since, own_text: Since) -> Vec<Unsolved> {
        let theirs = match self.sketch {
            true => self.belonging_to_holes(own_text),
            false => Vec::new(),
        };
        self.told.of_holes = theirs.iter().map(|it| (meta(it.0), blank(it.1))).collect();
        self.unsolved_but(since, &theirs)
    }

    pub fn place_of(&self, on: On) -> Place {
        match on {
            On::Blank(b) => self.origin(b).at,
            On::Level(p) => self.level_origin(p).0,
        }
    }

    fn unsolved_but(&mut self, since: Since, theirs: &[(On, BlankId)]) -> Vec<Unsolved> {
        if self.nothing_open() {
            return Vec::new();
        }
        let now = self.mark();
        let levels = (since.levels..now.levels).map(|k| FIRST_BLANK + k);
        let of_a_hole = |p| matches!(self.level_origin(p).1, LevelOrigin::UniverseOf(b) if self.is_open(BlankId(b.0)) && self.role(BlankId(b.0)) == Role::Hole);
        let levels = levels.filter(|&p| self.m.level_is_open(p) && !of_a_hole(p));
        let levels = Vec::from_iter(levels.map(On::Level));
        let blanks = (since.blanks..now.blanks)
            .map(BlankId)
            .filter(|&b| self.is_open(b));
        let owed = |b: &BlankId| matches!(self.role(*b), Role::Free | Role::Instance);
        let mut open = Vec::from_iter(blanks.clone().filter(owed).map(On::Blank).chain(levels));
        open.retain(|&on| !self.born_before(since, on) && !theirs.iter().any(|it| it.0 == on));
        open.sort_by_key(|&on| self.place_of(on));
        if open.is_empty() && self.told.holes.is_empty() {
            open.extend(
                blanks
                    .filter(|&b| self.role(b) == Role::StandIn)
                    .map(On::Blank),
            );
        }
        let each = |on| Unsolved { open: meta(on) };
        open.into_iter().map(each).collect()
    }

    /// Where the run stood when it was stopped.
    pub(crate) fn stopped(&mut self, steps: u64) -> StoppedAt {
        let types = self.told.comparing.filter(|it| it.2);
        let in_hand = self.told.in_hand.map(|e| self.tree.at(e));
        let again = types
            .and(self.told.again)
            .filter(|it| Some(it.1) != types.map(|it| it.1));
        let cx = again.map(|it| it.0).or(types.map(|it| it.0));
        let trial = (self.mode.steps / 25).min(A_TRIAL);
        let found = types.zip(self.told.unfinished).and_then(|(it, first)| {
            let beside = self.m.meter.beside(u64::MAX);
            let meter = std::mem::replace(&mut self.m.meter, beside);
            let found = (self.m).catch(|m| m.never_finished(first, (it.0.depth(), it.3), trial));
            self.m.meter = meter;
            found.ok()?
        });
        let computing = cx.zip(found).map(|(cx, it)| {
            let [own, expected] = it
                .calls
                .map(|v| self.show_below(cx, v, it.depth.max(cx.depth())));
            (expected, own, crate::drive::as_told(trial))
        });
        StoppedAt {
            steps: steps.max(self.told.steps_of_the_call),
            computing,
            again: again.map(|it| it.1),
            with_blanks: types.is_some_and(|it| it.3.iter().any(|v| v.meta())),
            at: (self.told.comparing.map(|it| it.1).or(in_hand)).or(self.told.stands_at),
            doing: self.told.doing,
            comparing: types.map(|(cx, _, _, [a, b])| (self.show(cx, b), self.show(cx, a))),
        }
    }

    /// The five longest waits that took a hundredth of `steps` or more. The parts of one blank count as one.
    pub(crate) fn solved_late(&self, steps: u64) -> Vec<SolvedLate> {
        use BlankOrigin::{Component, Field, Implicit, Pruned, Refined, Written};
        let whole = |&(mut b, since, until): &(BlankId, u64, u64)| {
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
                self.origin(b).what
            {
                b = BlankId(from.0);
            }
            (b.0, since, until)
        };
        let mut stretches = Vec::from_iter(self.m.lacked().iter().map(whole));
        stretches.sort_unstable();
        let (mut all, mut known) = (Vec::<SolvedLate>::new(), Map::default());
        for these in stretches.chunk_by(|a, b| a.0 == b.0) {
            let (b, mut end) = (BlankId(these[0].0), 0);
            let (at, origin) = (self.origin(b).at, self.origin(b).what);
            let binder = match origin {
                Implicit { binder: x, .. } | Field { field: x, .. } => match x {
                    Thing::Implicit(x) | Thing::Instance(x) => Some(x),
                    // (no text can write what a look-up leaves out of an instance)
                    _ => continue,
                },
                Written => None,
                _ => continue,
            };
            if self.m.is_given_up(b) || self.ambient(self.origin(b).cx).header != 0 {
                continue;
            }
            let key = (at.start, at.end, binder.map(|x| x.0));
            let k = *known.entry(key).or_insert(all.len());
            if k == all.len() {
                let binder = binder.map(|x| (x, self.m.text_of(Name(x.0))));
                let steps = 0;
                all.push(SolvedLate {
                    at,
                    origin,
                    binder,
                    steps,
                });
            }
            for &(_, since, until) in these {
                all[k].steps += until.saturating_sub(since.max(end));
                end = end.max(until);
            }
        }
        all.retain(|it| 100 * it.steps >= steps.max(10_000));
        all.sort_by_key(|it| std::cmp::Reverse(it.steps));
        all.truncate(5);
        all
    }

    /// What was left out under a `let` and took long to write: the ten largest, if all took a hundredth of these steps.
    pub(crate) fn large_solutions(&self, steps: u64) -> Vec<SolvedLate> {
        use BlankOrigin::{Component, Field, Implicit, Pruned, Refined, Written};
        let named = self.told.written.iter();
        let named = Map::from_iter(named.filter_map(|it| Some((it.0?, (it.1, it.2, it.3)))));
        let of_a_blank = |&(mut b, steps): &(BlankId, u64)| {
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
                self.origin(b).what
            {
                b = BlankId(from.0);
            }
            let own = self.origin(b);
            let (cx, at, what) = *named.get(&b.0).unwrap_or(&(own.cx, own.at, own.what));
            (cx, at, what, steps)
        };
        let found = self.told.written.iter().map(|it| (it.1, it.2, it.3, it.4));
        let each = found.chain(self.m.large_solutions().iter().map(of_a_blank));
        let lets =
            (0..self.tree.tms()).any(|e| matches!(self.tree[TmId::new(e)], Text::Let { .. }));
        let (mut all, mut sum) = (Vec::<SolvedLate>::new(), 0);
        for (cx, at, origin, steps) in each.filter(|it| lets && it.3 >= values::LARGE_SOLUTION) {
            let binder = match origin {
                Implicit { binder: x, .. } | Field { field: x, .. } => match x {
                    Thing::Implicit(x) | Thing::Instance(x) => Some(x),
                    _ => continue,
                },
                Written => None,
                _ => continue,
            };
            if self.ambient(cx).header != 0 {
                continue;
            }
            sum += steps;
            match all.iter_mut().find(|it| (it.at, it.origin) == (at, origin)) {
                Some(it) => it.steps = it.steps.max(steps),
                None => all.push(SolvedLate {
                    at,
                    origin,
                    binder: binder.map(|x| (x, self.m.text_of(Name(x.0)))),
                    steps,
                }),
            }
        }
        all.retain(|_| 100 * sum >= steps);
        all.sort_by_key(|it| (std::cmp::Reverse(it.steps), it.at));
        all.truncate(10);
        all
    }

    /// Fills in what the handles stand for.
    pub(crate) fn tell(&mut self, made: &mut Made) {
        if self.guessing {
            let ended = made.stop.is_none() && made.unsolved.is_empty();
            if !ended || self.told.guessed.is_empty() {
                return;
            }
            (self.told.holes, self.told.notes, self.told.later) = Default::default();
            (self.told.hovers, self.told.served, self.told.of_calls) = Default::default();
        }
        // (a refusal can be that of a trial, which had met them)
        for it in std::mem::take(&mut self.told.dropped) {
            if made.stop.is_some() && !self.told.holes.iter().any(|had| had.0 == it.0) {
                self.told.holes.push(it);
            }
        }
        // (these stand though the telling is stopped)
        made.holes = self.told.holes.iter().map(|it| it.1.clone()).collect();
        made.notes.clone_from(&self.told.notes);
        let refused = made.stop.as_ref().is_some_and(|no| !no.is_declined());
        if !self.m.has_forgotten() {
            // (a term whose check the refused comparison has settled is shown as itself)
            if self.wording
                && made
                    .stop
                    .as_ref()
                    .is_some_and(crate::drive::blames_the_text)
            {
                // (a blank at a type with one element hides nothing of what two sides compute to)
                if made.stop.as_ref().map(Finding::kind) == Some(Kind::TypeMismatch) {
                    self.unless_it_stops(|el| _ = unify::give_units(el, 0));
                }
                self.settle_for_words(Since::default());
            }
            crate::unify::contract_to_tell(self);
        }
        self.tell_what_was_put_off(made);
        made.holes = self.told.holes.iter().map(|it| it.1.clone()).collect();
        made.notes.clone_from(&self.told.notes);
        let refusals = (made.stop.iter()).flat_map(|it| std::iter::once(it).chain(&it.also));
        let holes = self.told.holes.iter().filter(|_| self.mode.hovers);
        let asking = Vec::from_iter(refusals.map(|it| it.at).chain(holes.map(|it| it.1.place)));
        if made.stop.is_some() && self.told.refused_hovers.0 == self.told.hovers.len() {
            self.takes_the_hovers_kept_aside();
        }
        (made.hovers, made.filled) = self.hovers_worked_out(&asking);
        let none = made.unsolved.is_empty() && self.told.holes.is_empty();
        let some = !(none && made.hovers.is_empty() && made.filled.is_empty());
        let some = some || !self.told.notes.is_empty() || self.guessing;
        let mut out = Telling {
            // (a `let` may hold a form's constant, which is shown by its name)
            by_need: made.holes.is_empty()
                && !self.mode.hovers
                && !self.group_holds(crate::text::UNFOLD),
            ..Telling::default()
        };
        out.writer.shows = true;
        if (refused || some) && !self.m.has_forgotten() {
            if self.mode.asked.fillings.is_none() {
                self.m.read_to_show();
            }
            self.found_before(made.stop.as_ref());
            if !refused {
                self.left_of_a_family();
            }
            self.tell_blanks(&mut out);
            let (mut waiting, mut wanted_waits) = (Vec::new(), Vec::new());
            for (what, site, why, mut on, (stood, by)) in self.still_waiting(Since::default()) {
                let (mut demanded, mut own) = (Vec::new(), Vec::new());
                if let (Late::Boundary, Ok(Problem::Pair(p))) = (&site.late, what) {
                    self.open_in_value(p.a, &mut own);
                }
                // (a case whose faces are owed is shown through)
                let mut next = 0;
                while let Some(&it) = on.get(next) {
                    next += 1;
                    if let On::Blank(b) = it
                        && self.matches.owed.contains(&b)
                    {
                        let mut behind = self.waits_for(b).unwrap_or_default();
                        own.extend(
                            behind
                                .iter()
                                .filter(|_| own.contains(&it))
                                .collect::<Vec<_>>(),
                        );
                        behind.retain(|it| !on.contains(it));
                        behind.dedup();
                        on.extend(behind);
                    }
                }
                if let (Late::Boundary, Ok(Problem::Pair(_))) = (&site.late, what) {
                    demanded.extend(on.iter().filter(|it| !own.contains(it)).copied().map(meta));
                }
                waiting.push(Some(Waiting {
                    demanded,
                    at: site.at,
                    sides: self.sides(site.cx, what, true),
                    why,
                    on: on.into_iter().map(meta).collect(),
                    guards: stood.map(blank),
                    by: by.map(|e| self.tree.at(e)),
                    of_a_boundary: matches!(site.late, Late::Boundary),
                    chosen: self.told.chosen_at.contains(&site.at),
                }));
            }
            self.decided_near(made, &mut out);
            self.solved_by_forms(&mut out);
            self.what_would_fit(&mut out);
            let (mut wanted, mut names) = (vec![false; self.told.shown.len()], Set::default());
            let mut held = |it| match it {
                Held::Shown(it) => wanted[it.0 as usize] = true,
                Held::Sym(n) => _ = names.insert(n.0),
                Held::Meta(Meta::Blank(b)) => out.met.push(b.0),
                Held::Level(_) | Held::Meta(_) => {}
            };
            let of_calls = self.told.of_calls.iter().cloned().flatten();
            of_calls.for_each(|k| held(Held::Shown(Shown(k as u32))));
            made.stop.each(&mut held);
            (out.told.fits.iter()).for_each(|it| it.1.each(&mut held));
            out.told.of_holes = std::mem::take(&mut self.told.of_holes);
            out.told.narrowed = std::mem::take(&mut self.told.narrowed);
            out.told.narrowed.retain(|_| refused);
            out.told.narrowed.each(&mut held);
            out.told.refined_levels = std::mem::take(&mut self.told.refined_levels);
            (out.told.refined_levels).retain(|it| out.told.level_blanks[it.0 as usize].2);
            out.told.refined_levels.each(&mut held);
            out.told.ahead = std::mem::take(&mut self.told.ahead);
            (out.told.ahead.iter()).for_each(|it| it.1.each(&mut held));
            out.told.looked_up = std::mem::take(&mut self.told.looked_up);
            for &(found, _, [head, binder]) in out.told.looked_up.iter().filter(|_| refused) {
                (found, (head, binder)).each(&mut held);
            }
            for (_, it) in &self.told.holes {
                match &it.is {
                    HoleIs::Goal {
                        boundary, ahead, ..
                    } => {
                        ahead.each(&mut held);
                        (boundary.iter())
                            .for_each(|&(face, is, call)| (face, (is, call)).each(&mut held))
                    }
                    HoleIs::Unreachable(face) => face.each(&mut held),
                }
            }
            (made.hovers.iter().flat_map(Hover::shown)).for_each(|it| it.each(&mut held));
            (made.filled.iter()).for_each(|it| (it.term, it.origin).each(&mut held));
            for it in &self.told.notes {
                it.of.each(&mut held);
                if let NoteKind::Call(OfACall::Left(left)) | NoteKind::NeverHolds(left, ..) =
                    it.kind
                {
                    left.each(&mut held);
                }
            }
            // (beside a refusal only the holes are listed, and what its terms and theirs reach)
            let all =
                !refused && !self.guessing || made.stop.as_ref().is_some_and(Finding::is_late);
            // (and the blanks that stand as types, if they are few: each brings its context)
            let of_a_type = |it: &LevelOrigin| matches!(it, LevelOrigin::UniverseOf(_));
            let levels = out.told.level_blanks.iter().map(|it| &it.1);
            let few = all || levels.clone().filter(|it| of_a_type(it)).count() <= A_FEW_TYPES;
            (levels.filter(|it| few || !of_a_type(it))).for_each(|it| it.each(&mut held));
            let listed = |it: &(u32, &BlankTold)| {
                it.1.owed && (all || it.1.origin == BlankOrigin::Hole) || it.1.solution.is_some()
            };
            let listed = (0..).zip(&out.told.blanks).filter(listed).map(|it| it.0);
            out.met.extend(listed.collect::<Vec<_>>());
            // (served calls only say how other terms are written)
            if wanted.contains(&true) || !out.met.is_empty() || !waiting.is_empty() {
                out.told.served = std::mem::take(&mut self.told.served);
                (out.told.served.iter().flatten()).for_each(|it| wanted[it.0 as usize] = true);
            }
            let shown = std::mem::take(&mut self.told.shown);
            let mut todo = Vec::from_iter((0..shown.len()).rev().filter(|&k| wanted[k]));
            let (mut met, mut again) = (vec![false; out.told.blanks.len()], 0);
            out.told.shown = vec![(u32::MAX, None, 0); shown.len()];
            let mut beside = Map::<Place, Vec<u32>>::default();
            for (b, it) in (0..).zip(&out.told.blanks).filter(|it| it.1.owed && !all) {
                beside.entry(it.at).or_default().push(b);
            }
            let mut named = Vec::new();
            if let Some(Matter::CannotInfer(it)) = made.stop.as_ref().map(|it| &it.matter)
                && let CannotInfer::NotDeterminedByTheWhereBlock { open, .. } = it
            {
                named.push(*open);
            }
            let mut guarded = Map::<u32, Vec<usize>>::default();
            for (k, it) in waiting.iter().flatten().enumerate() {
                let tried = |on: &Meta| named.contains(on);
                let all = all || it.on.iter().any(tried);
                let whose = it
                    .guards
                    .filter(|_| !all)
                    .map_or(u32::MAX - u32::from(!all), |b| b.0);
                guarded.entry(whose).or_default().push(k);
            }
            let mut waits = guarded.remove(&u32::MAX).unwrap_or_default();
            loop {
                let mut more = Vec::new();
                if let Some(k) = waits.pop() {
                    let it = waiting[k].as_ref().expect("once");
                    it.each(&mut |it| more.push(it));
                    wanted_waits.push(k);
                } else if let Some(b) = out.met.pop() {
                    if !std::mem::replace(&mut met[b as usize], true) {
                        let it = &out.told.blanks[b as usize];
                        let parts = ((it.ty, it.solution), (it.behind, (it.origin, it.waits_for)));
                        parts.each(&mut |it| more.push(it));
                        waits.extend(guarded.remove(&b).unwrap_or_default());
                        // (what the same call leaves out is told beside it)
                        out.met.extend(beside.remove(&it.at).unwrap_or_default());
                        if it.ty.is_some() {
                            out.told.blanks[b as usize].dead = self.dead_for(BlankId(b));
                        }
                    }
                } else if let Some((t, at)) = out.read.pop() {
                    self.tell_the_lets_of(&mut out, t, at);
                } else if let Some(k) = todo.pop() {
                    out.told.shown[k] = self.tell_term(&mut out, shown[k].0, shown[k].1);
                    // (a few terms are read once more, with more room)
                    let some = !matches!(shown[k].1, Showing::Nothing);
                    if out.told.shown[k].0 == u32::MAX && some && again < 4 {
                        let room = SHOWN_IN_ALL >> if refused { 3 } else { 5 };
                        (self.told.room, again) = (room, again + 1);
                        out.told.shown[k] = self.tell_term(&mut out, shown[k].0, shown[k].1);
                        self.told.room = 0;
                    }
                    if let (1.., (cx, Showing::Value(v, ..))) = (out.told.shown[k].2, shown[k]) {
                        let all = self.unless_it_stops(|el| el.m.atoms_in(v));
                        let past = |l| self.m.level_of_atom(l).checked_sub(cx.depth());
                        let beyond = |x| match self.m.view(x) {
                            View::Dim(l) => Some((past(l)?, false)),
                            View::CofVar(l) => Some((past(l)?, true)),
                            _ => None,
                        };
                        let all = all.into_iter().flatten().filter_map(beyond);
                        (out.told.atoms).extend(all.map(|it| (Shown(k as u32), it.0, it.1)));
                    }
                } else {
                    break;
                }
                for it in more {
                    match it {
                        Held::Shown(it) if !std::mem::replace(&mut wanted[it.0 as usize], true) => {
                            todo.push(it.0 as usize)
                        }
                        Held::Sym(n) => _ = names.insert(n.0),
                        Held::Meta(Meta::Blank(b)) => out.met.push(b.0),
                        _ => {}
                    }
                }
            }
            wanted_waits.sort_unstable();
            out.told.waiting = wanted_waits
                .into_iter()
                .filter_map(|k| waiting[k].take())
                .collect();
            for (it, _) in out.told.blanks.iter_mut().zip(met).filter(|it| !it.1) {
                it.one_of_many = it.owed && !few && it.origin == BlankOrigin::Written;
                (it.owed, it.ty, it.behind) = (false, None, None);
            }
            for (_, step) in &out.told.steps {
                match step {
                    Step::Bind { name, .. } | Step::Mark(Marked::Argument(name)) => {
                        names.insert(name.0);
                    }
                    Step::Mark(Marked::Leaf(it)) => {
                        names.extend(it.unnamed.iter().filter_map(|it| Some(it.1??.0)));
                        names.extend(it.arguments.iter().flatten().map(|it| it.0.0));
                    }
                    _ => {}
                }
            }
            let levels = std::mem::take(&mut self.told.levels);
            let lists = std::mem::take(&mut self.told.level_lists);
            let some_open = out.told.level_blanks.iter().any(|it| it.2);
            let solved = (0..)
                .zip(&out.told.level_blanks)
                .filter(|it| some_open && !it.1.2);
            let solved =
                Vec::from_iter(solved.map(|it| (it.0, self.m.level_param(FIRST_BLANK + it.0))));
            let mut level = |l| {
                let l = self.m.solved_level(l);
                let n = self.m.terms.level_constant(l);
                let params = self.m.terms.level_pairs(l).collect();
                antt_tree::ids::Level { n, params }
            };
            out.told.solved_levels = solved.into_iter().map(|(k, l)| (k, level(l))).collect();
            let lists = lists.into_iter().filter(|_| some_open);
            let list = |(at, all): (_, Vec<_>)| (at, all.into_iter().map(&mut level).collect());
            out.told.level_lists = lists.map(list).collect();
            out.told.levels = levels.into_iter().map(level).collect();
            let spelled = |n| (Sym(n), self.m.text_of(Name(n)).into());
            out.told.names = names.sorted().into_iter().map(spelled).collect();
        }
        out.writer.finish(&mut made.shown);
        made.told = out.told;
        let told = std::mem::take(&mut self.told);
        made.told.bodies_read = told.bodies_read;
        made.told.determined = told.determined;
    }

    /// The telling has stopped. Holes and notes stand without their terms.
    pub(crate) fn leave_untold(&mut self, made: &mut Made, met: Option<antt_tree::finding::Limit>) {
        made.holes = self.told.holes.drain(..).map(|it| it.1).collect();
        self.told.notes.append(&mut self.told.warnings);
        made.notes = std::mem::take(&mut self.told.notes);
        (made.hovers, made.filled, made.found_again) = Default::default();
        (made.told, made.shown, made.untold) = (Default::default(), Vec::new(), Some(met));
    }

    /// An omitted argument that was pruned into the solution of an omitted function is told as what is left of that.
    fn left_of_a_family(&mut self) {
        for (b, by) in self.told.narrowed.clone() {
            let (b, Some(from)) = (BlankId(b.0), by) else {
                continue;
            };
            let (by, mut open) = (BlankId(from.0), Vec::new());
            let omitted = |b| matches!(self.origin(b).what, BlankOrigin::Implicit { .. });
            if !(omitted(b) && omitted(by) && self.m.is_wanted(b) && self.m.solution(by).is_some())
            {
                continue;
            }
            let (ty, term) = (self.m.force(self.m.row(by).ty), self.m.own_term(by).tm);
            self.m.open_blanks_of(term, &mut open);
            if ty.tag() == values::Tag::Pi && open.contains(&b) {
                let (at, on_behalf) = (self.origin(by).at, None);
                self.tell_as(b, at, BlankOrigin::Pruned { from, on_behalf });
            }
        }
    }

    /// What a constructor has left open of the type that it states, and the type of a term that waits, is told as what that type
    /// was taken for, or as a part of it.
    fn stated_for_others(&mut self) {
        use BlankOrigin::{StatedByCon, TypeOfBinder};
        let stated = |el: &mut Self, v| {
            let v = el.m.open(v);
            let View::Blank(b, _) = el.m.view(v) else {
                return None;
            };
            matches!(el.origin(b).what, StatedByCon { .. } | TypeOfBinder { .. }).then_some(b)
        };
        for b in (0..self.m.blanks_made()[0]).map(BlankId) {
            let (what, at, from) = (self.origin(b).what, self.origin(b).at, blank(b));
            let (BlankOrigin::Implicit { .. } | BlankOrigin::Field { .. }, Some(v)) =
                (what, self.m.solution(b))
            else {
                continue;
            };
            if let Some(its) = stated(self, v) {
                self.tell_as(its, at, what);
            }
            let v = self.m.open(v);
            let View::Data(_, _, lv, args) = self.m.view(v) else {
                continue;
            };
            for (k, arg) in (0..).zip(args.iter()) {
                if let Some(its) = stated(self, arg) {
                    let (part, at) = (Thing::Position(k), self.origin(its).at);
                    self.tell_as(its, at, BlankOrigin::Refined { from, part });
                }
            }
            for &l in self.m.terms.levels(lv.levels()) {
                let l = self.m.solved_level(l);
                if let Some((p @ FIRST_BLANK.., 0)) = self.m.terms.atom(l)
                    && let LevelOrigin::StatedByCon { .. } = self.level_origin(p).1
                    && (self.told.refined_levels.iter()).all(|it| it.0 != p - FIRST_BLANK)
                {
                    self.told.refined_levels.push((p - FIRST_BLANK, from));
                }
            }
        }
        for (b, on) in std::mem::take(&mut self.told.types_that_wait) {
            if let (TypeOfBinder { .. }, at) = (self.origin(b).what, self.origin(b).at) {
                let (from, on_behalf) = (blank(on), None);
                self.tell_as(b, at, BlankOrigin::Pruned { from, on_behalf });
            }
        }
    }

    fn tell_blanks(&mut self, out: &mut Telling) {
        self.stated_for_others();
        use BlankOrigin::{Component, Pruned, Refined};
        let ([blanks, levels], mut in_part) = (self.m.blanks_made(), Set::default());
        for mut b in (0..blanks).map(BlankId).filter(|&b| self.m.is_wanted(b)) {
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
                self.origin(b).what
                && in_part.insert(from.0)
            {
                b = BlankId(from.0);
            }
        }
        let goals = self.told.holes.iter().filter_map(|it| match it.1.is {
            HoleIs::Goal { blank, .. } => Some(blank.0),
            HoleIs::Unreachable(_) => None,
        });
        let goals = Set::from_iter(goals);
        for b in (0..blanks).map(BlankId) {
            let (cx, at, origin) = (self.origin(b).cx, self.origin(b).at, self.origin(b).what);
            let wanted = self.m.is_wanted(b);
            let typed = self.m.solution(b).is_none() || in_part.contains(&b.0);
            let waits = self.role(b) == Role::StandIn && wanted;
            let waited = self.told.waited_for.get(&b.0).copied();
            let first = |all: Vec<On>| all.first().copied().map(meta);
            let (its, free) = (self.m.row(b).cx, self.role(b) == Role::Free);
            let whole = typed && free && self.is_as_it_was_made(b);
            let whole = whole || typed && self.has_lost_its_last(b);
            let there = if whole { cx } else { self.with_values(cx, its) };
            out.told.blanks.push(BlankTold {
                at,
                origin,
                ty: typed.then(|| self.show(there, self.m.row(b).ty)),
                lets: there.depth() - its.depth,
                owed: wanted && !matches!(self.role(b), Role::Dropped | Role::Unknown)
                    || goals.contains(&b.0)
                    || waited.is_some(),
                one_of_many: false,
                dead: Vec::new(),
                solved_at: self.told.solved_at.get(&b.0).copied(),
                solution: None,
                waits_for: (waits.then(|| self.waits_for(b).and_then(first)).flatten())
                    .or(waited.map(meta)),
                failed: waits && self.has_failed(b),
                behind: (self.behind(b).filter(|_| waits)).map(|t| self.show_tm(cx, t)),
            });
        }
        for p in (0..levels).map(|k| FIRST_BLANK + k) {
            let (at, origin) = self.level_origin(p);
            (out.told.level_blanks).push((at, origin, self.m.level_is_open(p)));
        }
    }

    /// What `work` gives within what showing a term may take.
    pub fn unless_it_stops<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        if self.m.meter.spent() - self.told.began > SHOWN_IN_ALL && !self.mode.hovers {
            return None;
        }
        // (an editor is told of each node, so the pieces are bounded one by one)
        let apart = self.mode.hovers && self.items.decided && self.m.meter.allowances() == 0;
        let apart = apart.then(|| self.m.meter.apart());
        let narrowed = (self.m).narrow(SHOWN_STEPS.max(self.mode.asked.work).max(self.told.room));
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.looks.passes(antt_tree::looks::Door::Showing);
            work(self)
        }));
        let done = self.m.catch(|m| m.widen(narrowed, done));
        apart.inspect(|&it| self.m.meter.back(it));
        match done {
            Ok(it) => it,
            Err(Stopped::Limit(it)) => {
                self.looks.felt(crate::limit_of(it));
                None
            }
            Err(Stopped::Broke) => None,
        }
    }

    /// What the match found in the call of which a later argument is refused is told as a blank that was solved there.
    fn found_before(&mut self, no: Option<&Finding>) {
        let (tree, Some(at)) = (self.tree, no.map(|it| it.at)) else {
            return;
        };
        let holds = |call| {
            let mut holds = false;
            tree.kids(call, |kid| holds |= tree.at(kid) == at);
            holds
        };
        let (all, outer) = (std::mem::take(&mut self.told.found), self.told.in_hand);
        let mut met = Vec::new();
        for it in all.into_iter().rev() {
            if it.by.end <= at.start && !met.contains(&it.what) && holds(it.call) {
                met.push(it.what);
                self.told.in_hand = Some(it.call);
                let b = (self.blank(it.cx, it.is[0], it.at, it.what, Role::Free)).0;
                self.m.solve(b, it.is[1], None);
                self.told.solved_at.insert(b.0, it.by);
            }
        }
        self.told.in_hand = outer;
    }

    /// The written blanks and omitted arguments of the calls and lets around a refusal stand in its terms for their solutions.
    fn decided_near(&mut self, made: &Made, out: &mut Telling) {
        let (tree, mut told) = (self.tree, Set::default());
        let mut above = vec![
            None;
            if self.told.solved_at.is_empty() {
                0
            } else {
                tree.tms()
            }
        ];
        for e in (0..above.len()).map(TmId::new) {
            tree.kids(e, |kid| above[kid.ix()] = Some(e));
        }
        let outward = |e| std::iter::successors(e, |e: &TmId| *above.get(e.ix())?);
        for no in made
            .stop
            .iter()
            .flat_map(|it| std::iter::once(it).chain(&it.also))
        {
            // (a let counts if the form around the refusal names it, be it through other lets)
            let mut named = Set::default();
            let names = |named: &mut Set<Var>, e| {
                tree.walk(e, |it| {
                    if let Text::Var(x) = tree[it] {
                        named.insert(x);
                    }
                    true
                })
            };
            let form = outward(no.text).find(|&e| tree.at(e) != no.at).or(no.text);
            form.into_iter().for_each(|e| names(&mut named, e));
            let around = outward(no.text).filter_map(|e| match tree[e] {
                Text::App(..) => Some(e),
                Text::Let { pat, ty, val, .. } => {
                    let unnamed = matches!(tree[pat], Pat::Var(x) if !named.contains(&x));
                    let texts = ty.into_iter().chain([val]).filter(|_| !unnamed);
                    texts.for_each(|e| names(&mut named, e));
                    (!unnamed).then_some(val)
                }
                _ => None,
            });
            let (around, mut near) = (Map::from_iter(around.zip(0..)), Vec::new());
            for (&b, by) in self.told.solved_at.sorted() {
                let it = self.origin(BlankId(b));
                if let BlankOrigin::Written | BlankOrigin::Implicit { .. } = it.what {
                    // (those first that an earlier text has decided)
                    let far = |e| Some(((by.end > no.at.start, *around.get(&e)?), b));
                    near.extend(outward(it.text).find_map(far));
                }
            }
            near.sort_unstable();
            let rank = Map::from_iter(near.iter().take(16).map(|it| (BlankId(it.1), it.0)));
            let mut shown = Vec::new();
            no.matter.each(&mut |it| {
                if let Held::Shown(it) = it {
                    shown.push(it.0 as usize);
                }
            });
            for k in shown {
                let (cx, Showing::Value(v, ty, depth)) = self.told.shown[k] else {
                    continue;
                };
                let src = depth.max(cx.depth());
                let mut these = Vec::new();
                for b in near.iter().take(16).map(|it| BlankId(it.1)) {
                    let its = self.m.row(b).cx;
                    let shared = self.m.common(its.env.list, cx.k.env.list);
                    if self.m.count(shared) == its.depth {
                        let solution = |m: &mut Machine| {
                            let it = m.own_term(b);
                            let tm = m.zonk(it.cx, it.tm);
                            At { tm, ..it }
                        };
                        let found = self.m.within(SHOWN_STEPS, solution);
                        these.extend(found.map(|it| (b, it)));
                    }
                }
                let omitted = |b: &BlankId| self.origin(*b).what != BlankOrigin::Written;
                let omitted = Vec::from_iter(these.iter().map(|it| it.0).filter(omitted));
                let put = |m: &mut Machine| {
                    let (own, stamp) = (Ren::own(cx.k), m.stamp());
                    let t = match ty == Val::NONE || src > cx.depth() {
                        true => m.read(&Ren { src, stamp, ..own }, v).ok()?,
                        false => m.quote_at(cx.k, v, ty),
                    };
                    let here = |&(b, it): &(_, At)| {
                        m.extends(cx.k, it.cx).then(|| (b, m.rebound(it, cx.k)))
                    };
                    let mut these = Vec::from_iter(these.iter().filter_map(here));
                    // (what a nearer call has left out shows through what holds it)
                    for k in (1..these.len()).rev() {
                        let (mut todo, mut seen) = (vec![these[k].1], Set::default());
                        while let Some(part) = todo.pop().filter(|_| omitted.contains(&these[k].0))
                        {
                            let nearer = |it: &(_, Tm)| {
                                it.1 == part
                                    && omitted.contains(&it.0)
                                    && rank[&it.0] < rank[&these[k].0]
                            };
                            if part != these[k].1 && these[..k].iter().any(nearer) {
                                these.remove(k);
                                break;
                            }
                            m.meter.walk(1);
                            todo.extend(
                                m.terms.children(part).iter().filter(|&&it| seen.insert(it)),
                            );
                        }
                    }
                    Some(m.rewrite(t, &mut |m, part, under| {
                        let &(b, _) = these.iter().find(|it| m.shift(it.1, under) == part)?;
                        told.insert(b.0);
                        Some(m.blank_node_under(b, cx.k, under))
                    }))
                };
                if !these.is_empty()
                    && let Some(t) = self.m.within(SHOWN_STEPS, put).flatten()
                {
                    self.told.shown[k].1 = Showing::AsItIs(t);
                }
            }
        }
        for b in told.sorted().into_iter().map(BlankId) {
            let cx = self.with_values(self.origin(b).cx, self.m.row(b).cx);
            let both = (self.show(cx, self.m.row(b).ty), self.show_solution(b));
            let it = &mut out.told.blanks[b.0 as usize];
            (it.ty, it.solution) = (Some(both.0), Some(both.1));
        }
    }

    /// The kernel's word on what a run has guessed: each term has the type of its blank.
    pub(crate) fn guesses_are_typed(&mut self) -> Res {
        let mut all = self.told.guessed.clone();
        all.sort_unstable_by_key(|b| b.0);
        all.dedup();
        for b in all {
            if self.role(b) == Role::Free && self.m.solution(b).is_some() {
                let (it, ty, at) = (self.m.own_term(b), self.m.row(b).ty, self.origin(b).at);
                let cx = self.with_values(self.origin(b).cx, it.cx);
                let ty = self.quote(cx, ty);
                self.owe_term(cx, [it.tm, ty], at, false);
            }
        }
        self.ask_dropped_that_is_closed()
    }

    /// Of a run that has guessed: the blanks that the text can write, each with what it took.
    fn what_would_fit(&mut self, out: &mut Telling) {
        use BlankOrigin::{Component, Field, Implicit, Pruned, Refined, Written};
        let (mut told, mut all) = (Set::default(), std::mem::take(&mut self.told.guessed));
        for b in &mut all {
            while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } =
                self.origin(*b).what
            {
                *b = BlankId(from.0);
            }
        }
        // (a text that is read more than once has a blank for each reading, and one term is to serve them all)
        let mut places = Map::<_, Vec<_>>::default();
        for it in all.iter().map(|&b| self.origin(b)) {
            places.entry(it.at).or_default().push(it.what);
        }
        let again = |&b: &BlankId| {
            let it = self.origin(b);
            let alike = places.get(&it.at).is_some_and(|all| all.contains(&it.what));
            alike && self.role(b) != Role::Dropped
        };
        all.extend((0..self.m.blanks_made()[0]).map(BlankId).filter(again));
        for b in all {
            let written = matches!(
                self.origin(b).what,
                Written | Implicit { .. } | Field { .. }
            );
            if written && self.m.solution(b).is_some() && told.insert(b.0) {
                let (cx, its) = (self.origin(b).cx, self.m.row(b).cx);
                // (with the names that are defined there)
                let whole = self.is_as_it_was_made(b);
                let cx = if whole { cx } else { self.with_values(cx, its) };
                let ty = Some(self.show(cx, self.m.row(b).ty));
                let it = &mut out.told.blanks[b.0 as usize];
                (it.ty, it.lets, it.owed) = (ty, cx.depth() - its.depth, true);
                (out.told.fits).push((blank(b), self.show_solution(b)));
                out.met.push(b.0);
            }
        }
    }

    /// The written blanks that were solved by the constant of an `unfold … in`. No text shows that, so the `let` of one keeps it.
    fn solved_by_forms(&mut self, out: &mut Telling) {
        let some = self.group_holds(crate::text::UNFOLD);
        let blanks = if some { self.m.blanks_made()[0] } else { 0 };
        for b in (0..blanks).map(BlankId) {
            if self.origin(b).what != BlankOrigin::Written || self.m.solution(b).is_none() {
                continue;
            }
            let found = self.m.within(SHOWN_STEPS, |m| {
                let it = m.own_term(b);
                m.zonk(it.cx, it.tm)
            });
            if found.is_some_and(|t| self.is_a_forms_call(t)) {
                let cx = self.with_values(self.origin(b).cx, self.m.row(b).cx);
                let both = (self.show(cx, self.m.row(b).ty), self.show_solution(b));
                let it = &mut out.told.blanks[b.0 as usize];
                (it.ty, it.solution) = (Some(both.0), Some(both.1));
                out.by_forms.insert(b.0);
            }
        }
    }

    /// The blank's solution, in the context in which the blank is written.
    fn show_solution(&mut self, b: BlankId) -> Shown {
        let it = self.m.own_term(b);
        let cx = self.with_values(self.origin(b).cx, it.cx);
        self.show_tm(cx, it.tm)
    }

    /// The blank has lost no entry of its context.
    fn is_as_it_was_made(&self, b: BlankId) -> bool {
        let (k, row) = (self.origin(b).cx.k, self.m.row(b));
        let dead = |&l| self.m.entry_at(k, l) == Entry::Dead;
        row.cx.depth == k.bound && row.dead().iter().all(dead)
    }

    fn dead_for(&self, b: BlankId) -> Vec<u32> {
        let (k, pruned) = (self.m.row(b).cx, self.m.row(b).dead());
        let values = (0..).zip(self.m.entries_from(k.env.list, 0));
        let dead = |&(l, v): &(u32, Val)| v == Val::DEAD || pruned.binary_search(&l).is_ok();
        let lost = k.depth..self.origin(b).cx.depth();
        let lost = lost.filter(|_| self.has_lost_its_last(b));
        values.filter(dead).map(|it| it.0).chain(lost).collect()
    }

    /// A written blank that was pruned of its innermost variables still stands beneath their names.
    fn has_lost_its_last(&self, b: BlankId) -> bool {
        let (origin, row) = (self.origin(b), self.m.row(b));
        origin.what == BlankOrigin::Written
            && row.dead().is_empty()
            && row.cx.depth < origin.cx.k.bound
    }

    /// The number of the term's node; `u32::MAX` if it is too long to read.
    fn node_of(&mut self, out: &mut Telling, read: impl FnOnce(&mut Machine) -> Tm) -> u32 {
        let t = self.unless_it_stops(|el| read(el.m));
        t.map_or(u32::MAX, |t| self.put_shown(out, t))
    }

    fn without_the_withdrawn(&mut self, out: &mut Telling, t: Tm) -> Tm {
        let put = |m: &mut Machine, gone: &Map<DefId, Tm>, t| {
            m.rewrite(t, &mut |m, part, _| match m.node(part) {
                Node::Def(d, _) => gone.get(&d).copied(),
                _ => None,
            })
        };
        // (each names earlier ones alone)
        for (d, both) in std::mem::take(&mut self.told.withdrawn) {
            let [ty, body] = both.map(|it| put(self.m, &out.gone, it));
            out.gone.insert(d, self.mk(Node::The(ty, body)));
        }
        match out.gone.is_empty() {
            true => t,
            false => put(self.m, &out.gone, t),
        }
    }

    fn put_shown(&mut self, out: &mut Telling, t: Tm) -> u32 {
        let t = self.without_the_withdrawn(out, t);
        if !out.put_off.is_empty() {
            out.read.push((t, out.here));
        }
        let (terms, mut todo) = (self.m.terms, vec![t]);
        while let Some(t) = todo.pop() {
            if terms.hole(t) && out.seen.insert(t) {
                match terms.node(t) {
                    Node::Blank(id) => out.met.push(id.0),
                    Node::Moved(inner, _) => todo.push(inner),
                    _ => {}
                }
                todo.extend(terms.kids(t).map(|it| it.0));
            }
        }
        out.writer.term(self.m, t)
    }

    fn tell_value(&mut self, out: &mut Telling, k: values::Cx, v: Val) -> u32 {
        self.tell_value_at(out, k, v, Val::NONE)
    }

    /// `ty`: the value's type, or `NONE`.
    fn tell_value_at(&mut self, out: &mut Telling, k: values::Cx, v: Val, ty: Val) -> u32 {
        let t = self.unless_it_stops(|el| {
            let t = el.m.quote_at(k, v, ty);
            el.by_closed_lets(&mut out.sizes, k, t)
        });
        t.map_or(u32::MAX, |t| self.put_shown(out, t))
    }

    /// A term that is long as a tree names the lets whose values name no variable, as it does the others.
    fn by_closed_lets(&mut self, sizes: &mut Map<Tm, u64>, k: values::Cx, t: Tm) -> Tm {
        fn size(m: &mut Machine, known: &mut Map<Tm, u64>, t: Tm) -> u64 {
            if let Some(&it) = known.get(&t) {
                return it;
            }
            m.deeper();
            let all = m.terms.kids(t).map(|it| size(m, known, it.0));
            let it = all.fold(1, u64::saturating_add);
            known.insert(t, it);
            it
        }
        if k.lets == Val::NONE || size(self.m, sizes, t) <= LONG {
            return t;
        }
        let mut named = Map::default();
        for level in (0..k.depth)
            .filter(|&l| self.m.entry_at(k, l) == Entry::Let)
            .collect::<Vec<_>>()
        {
            let (before, value) = (self.m.outer(k, level), self.m.at_level(k.env, level));
            let value = self.m.quote(before, value);
            let closed = self.m.terms.loose(value) == 0 && !self.m.terms.rooted(value);
            if closed && size(self.m, sizes, value) > 1 {
                named.insert(value, level);
            }
        }
        self.m.rewrite(t, &mut |m, part, under| {
            Some(m.out().var(k.depth + under - 1 - named.get(&part)?))
        })
    }

    /// A case whose faces wait for a hole is shown as what it gives.
    fn through_cases(&mut self, cx: Cx, v: Val) -> Val {
        if self.matches.owed.is_empty() || !v.meta() {
            return v;
        }
        let through = |el: &mut Self| {
            let t = el.quote(cx, v);
            let seen = el.seen_through(t);
            (seen != t).then(|| {
                let seen = el.m.shared_again(seen, cx.depth());
                el.eval(cx, seen)
            })
        };
        self.unless_it_stops(through).flatten().unwrap_or(v)
    }

    fn tell_term(&mut self, out: &mut Telling, cx: Cx, it: Showing) -> (u32, Context, u32) {
        let at = self.tell_cx(out, cx);
        out.here = (at, 0);
        match it {
            Showing::Nothing => (u32::MAX, at, 0),
            Showing::AsItIs(t) => (self.put_shown(out, t), at, 0),
            Showing::Term(t) => (self.node_of(out, |m| m.zonk(cx.k, t)), at, 0),
            Showing::Value(v, ty, depth) if depth <= cx.depth() => {
                let v = self.through_cases(cx, v);
                (self.tell_value_at(out, cx.k, v, ty), at, 0)
            }
            Showing::Value(v, ty, src) => {
                let mut more = 0;
                let mut read = |m: &mut Machine| {
                    let (own, stamp) = (Ren::own(cx.k), m.stamp());
                    let within = Ren { src, stamp, ..own };
                    m.read_at(&within, v, ty, src).or_else(|_| {
                        more = src - cx.depth();
                        let (prefix, dst, stamp) = (src, src, m.stamp());
                        let all = Ren {
                            prefix,
                            dst,
                            stamp,
                            ..within
                        };
                        m.read_at(&all, v, ty, src)
                    })
                };
                let through = |el: &mut Self| {
                    let t = read(el.m).ok()?;
                    let seen = el.seen_through(t);
                    let reduced =
                        &mut |m: &mut Machine, t, _| Some(m.reduced(t)).filter(|it| *it != t);
                    Some(match seen == t {
                        true => t,
                        false => el.m.rewrite(seen, reduced),
                    })
                };
                let t = self.unless_it_stops(through).flatten();
                out.here.1 = more;
                (t.map_or(u32::MAX, |t| self.put_shown(out, t)), at, more)
            }
        }
    }

    /// An entry is read in the values' context that stood before the next face.
    fn tell_cx(&mut self, out: &mut Telling, cx: Cx) -> Context {
        let (mut todo, mut row, mut k) = (Vec::new(), cx.last_row(), cx.k);
        while self.names.depth_at(row) > cx.depth() {
            row = self.names.row(row).0;
        }
        let (mut at, mut depth) = loop {
            let (outer, _, named, _) = self.names.row(row);
            if let Named::Told(n) = named {
                k = self.names.telling(n).0;
            }
            let depth = self.names.depth_at(row);
            let key = (row, self.m.types_of_the_first(k, depth));
            match out.rows.get(&key) {
                _ if row == 0 => break (None, 0),
                Some(&known) => break (known, depth),
                None => todo.push((key, k)),
            }
            // (a context may have been cut, or have grown by entries that no row tells of)
            let before = self.names.depth_before(row);
            row = outer;
            while self.names.depth_at(row) > before {
                row = self.names.row(row).0;
            }
        };
        let candidates = Vec::from_iter(self.candidate_levels(cx).take_while(|_| !todo.is_empty()));
        for (key @ (row, _), k) in todo.into_iter().rev() {
            let before = self.names.depth_before(row);
            at = self.tell_unnamed(out, at, k, depth..before);
            (depth, out.here) = (before, (at, 0));
            let step = match self.names.row(row) {
                (_, var, Named::Level(level), hint) if level == depth => {
                    depth += 1;
                    let inserted = var.is_none() && candidates.contains(&level);
                    self.tell_entry(out, (k, row), level, (var, inserted), hint)
                }
                (_, Some(var), Named::Level(level), _) => Step::Rename { var, level },
                (_, Some(var), Named::Term { tm, depth, .. }, _)
                    if let Some(x) = self.m.terms.var(tm) =>
                {
                    let level = depth - 1 - x;
                    Step::Rename { var, level }
                }
                (_, Some(var), it @ Named::Term { .. }, _) => {
                    let here = self.m.outer(k, depth);
                    let [term, ty] = it.written(self.m, here).expect("a term").map(|it| {
                        self.node_of(out, |m| {
                            let t = m.weaken(it, here);
                            m.zonk(here, t)
                        })
                    });
                    Step::Solved { var, term, ty }
                }
                (_, _, Named::Told(n), _) => match self.names.telling(n).1.clone() {
                    cx::Telling::Face(s) => {
                        let face = self.m.clause(s);
                        let face = self.tell_value(out, k, face);
                        Step::Assume { face }
                    }
                    cx::Telling::Mark(it) => {
                        Step::Mark(it.map(|t| self.node_of(out, |m| m.zonk(k, t))))
                    }
                    cx::Telling::NoEntry(var) => Step::NoEntry { var },
                    cx::Telling::OfALeaf(it, at) => {
                        let it = self.with_its_terms(it, at);
                        Step::Mark(it.map(|t| self.node_of(out, |m| m.zonk(k, t))))
                    }
                },
                (_, Some(var), ..) => Step::OutOfReach { var },
                // (a name that is out of reach here)
                (_, None, ..) => {
                    out.rows.insert(key, at);
                    continue;
                }
            };
            out.told.steps.push((at, step));
            out.depths.push(depth);
            at = Some(out.told.steps.len() as u32 - 1);
            out.rows.insert(key, at);
        }
        self.tell_unnamed(out, at, cx.k, depth..cx.depth())
    }

    fn tell_unnamed(
        &mut self,
        out: &mut Telling,
        mut at: Context,
        k: values::Cx,
        levels: std::ops::Range<u32>,
    ) -> Context {
        for level in levels {
            let x = self.m.name("x");
            out.here = (at, 0);
            let step = self.tell_entry(out, (k, 0), level, (None, false), x);
            out.told.steps.push((at, step));
            out.depths.push(level + 1);
            at = Some(out.told.steps.len() as u32 - 1);
        }
        at
    }

    fn tell_entry(
        &mut self,
        out: &mut Telling,
        (k, row): (values::Cx, u32),
        level: u32,
        (var, inserted): (Option<Var>, bool),
        hint: Name,
    ) -> Step<u32> {
        let is_let = matches!(self.m.entry_at(k, level), Entry::Let);
        // (a call's words go through what is open in its sight)
        let open = |el: &mut Self| {
            let both = [el.m.type_at(k, level), el.m.at_level(k.env, level)];
            el.tree.calls() > 0 && both.into_iter().any(|v| el.first_open(v).is_some())
        };
        // (a name for a part of a variable is written in the part's place)
        let a_part = |m: &Machine, mut t| {
            while let Node::Proj(of, _) = m.node(t) {
                t = of;
                if let Node::Var(_) = m.node(t) {
                    return true;
                }
            }
            false
        };
        let written = self.told.lets.get(&row).filter(|_| is_let && out.by_need);
        let (ty, value) = match written.is_some_and(|it| !a_part(self.m, it.1)) && !open(self) {
            true => {
                out.put_off.insert(out.told.steps.len() as u32, (k, row));
                (u32::MAX, Some(u32::MAX))
            }
            false => self.terms_of_an_entry(out, (k, row), level),
        };
        Step::Bind {
            var,
            name: sym(hint),
            ty,
            value,
            stated: is_let && self.told.lets.get(&row).is_some_and(|it| it.0.is_some()),
            inserted,
        }
    }

    pub fn type_as_stated(&self, k: values::Cx, level: u32) -> Val {
        let ty = self.m.type_at(k, level);
        let stated = self.told.stated_so.get(&(level, ty));
        let its = stated.filter(|it| self.m.is_made_from(k, it.1));
        its.map_or(ty, |it| it.0)
    }

    fn terms_of_an_entry(
        &mut self,
        out: &mut Telling,
        (k, row): (values::Cx, u32),
        level: u32,
    ) -> (u32, Option<u32>) {
        let (before, ty) = (self.m.outer(k, level), self.type_as_stated(k, level));
        let is_let = matches!(self.m.entry_at(k, level), Entry::Let);
        // (a blank may have no reading at what a match has left behind)
        // (nor has what is dead, where texts are read to be written)
        let reads = |m: &mut Machine| m.read(&Ren::own(before), ty).is_ok();
        let unread = self.m.entry_at(k, level) == Entry::Dead
            && (self.mode.asked.fillings.is_some()
                || ty.meta() && self.m.within(SHOWN_STEPS, reads) != Some(true));
        let value = is_let.then(|| self.m.at_level(k.env, level));
        value.inspect(|&v| self.m.list_parts(v));
        let written = self.told.lets.get(&row).copied().filter(|_| is_let);
        let (stated, term) = (written.and_then(|it| it.0), written.map(|it| it.1));
        fn keeping(m: &mut Machine, k: values::Cx, t: Tm, these: &Set<u32>) -> Tm {
            m.meter.probe();
            match m.node(t) {
                Node::Blank(id) if these.contains(&id.0) => t,
                Node::Rec(_, parts) if !these.is_empty() => {
                    let parts = Vec::from_iter(parts.iter().map(|&it| keeping(m, k, it, these)));
                    m.out().remake(t, &parts)
                }
                _ => m.zonk(k, t),
            }
        }
        let these = out.by_forms.clone();
        let mut one = |el: &mut Self, written: Option<Tm>, v, of| match written {
            Some(t) => el.node_of(out, |m| keeping(m, before, t, &these)),
            None => el.tell_value_at(out, before, v, of),
        };
        let mut its = match unread {
            true => u32::MAX,
            false => one(self, stated, ty, Val::NONE),
        };
        if its == u32::MAX && !unread && self.told.room == 0 && self.told.roomy < 2 {
            (self.told.room, self.told.roomy) = (SHOWN_IN_ALL >> 5, self.told.roomy + 1);
            its = one(self, stated, ty, Val::NONE);
            self.told.room = 0;
        }
        (its, value.map(|v| one(self, term, v, ty)))
    }

    /// The `let`s that a term names, which was read in this context.
    fn tell_the_lets_of(&mut self, out: &mut Telling, t: Tm, (at, more): (Context, u32)) {
        let (terms, mut todo, mut seen, mut named) = (
            self.m.terms,
            vec![(t, more)],
            Set::default(),
            Set::default(),
        );
        while let Some((t, under)) = todo.pop() {
            match terms.var(t) {
                Some(x) => named.extend(x.checked_sub(under)),
                None if terms.loose(t) > under && seen.insert((t, under)) => {
                    todo.extend(terms.kids(t).map(|(kid, binds)| (kid, under + binds)));
                }
                None => {}
            }
        }
        let (depth, mut next) = (at.map_or(0, |k| out.depths[k as usize]), at);
        while let Some(k) = next.filter(|_| !named.is_empty()) {
            next = out.told.steps[k as usize].0;
            let level = out.depths[k as usize].wrapping_sub(1);
            if let Step::Bind { .. } = out.told.steps[k as usize].1
                && named.remove(&(depth - 1 - level))
                && let Some(entry) = out.put_off.remove(&k)
            {
                out.here = (next, 0);
                let read = self.terms_of_an_entry(out, entry, level);
                if let Step::Bind { ty, value, .. } = &mut out.told.steps[k as usize].1 {
                    (*ty, *value) = read;
                }
            }
        }
    }
}

const LONG: u64 = 4096;
const A_FEW_TYPES: usize = 64;

/// The steps that reading one term back may take.
const SHOWN_STEPS: u64 = 1 << 16;
/// And all of a group's.
pub(crate) const SHOWN_IN_ALL: u64 = 1 << 26;

#[derive(Default)]
struct Telling {
    told: antt_tree::finding::Told<u32, antt_tree::ids::Level>,
    writer: Writer,
    /// blanks that are named or shown, and the terms that have been gone through for them
    met: Vec<u32>,
    seen: Set<Tm>,
    /// Where no goal lists a context, a written `let` is read when something names it.
    /// By step: how many entries there are after it, and those that are put off.
    by_need: bool,
    depths: Vec<u32>,
    put_off: Map<u32, (values::Cx, u32)>,
    /// the context of what is being read, with the binders beyond it; and what has been read so
    here: (Context, u32),
    read: Vec<(Tm, (Context, u32))>,
    gone: Map<DefId, Tm>,
    by_forms: Set<u32>,
    sizes: Map<Tm, u64>,
    /// of a row of names over these types: its context
    rows: Map<(u32, Val), Context>,
}
