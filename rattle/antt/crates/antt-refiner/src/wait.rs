// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What waits, and what wakes it: problems, the runs that they guard, stand-ins, trials and the horizon.

use crate::unify::{self, Asked, Compared, Problem};
use crate::{Cx, El, Out, Res};
#[cfg(antt_second_reading)]
use antt_matches::flip::{Flip, turn};
use antt_tree::finding::parts::ForTheKernel;
use antt_tree::finding::{BlankOrigin, Blocked, CannotInfer, LevelOrigin, Why};
use antt_tree::made::Doing;
use antt_tree::syntax::TmId;
use antt_tree::{Finding, Place};
use antt_values::{At, BlankId, FIRST_BLANK, Frozen, Level, Map, News, Node, Open, Set, Tm, Val};
use std::collections::VecDeque;
use std::mem::{replace, take};

mod horizon;
pub use horizon::{Because, Ending, Ends, Mark, Trial};

/// What a problem waits for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum On {
    Blank(BlankId),
    /// a level blank, by its parameter
    Level(u32),
}

impl On {
    fn opening(self) -> Result<BlankId, u32> {
        match self {
            On::Blank(b) => Ok(b),
            On::Level(p) => Err(p),
        }
    }
}

/// What a comparison may do with a blank.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Role {
    /// solve, prune or split it
    Free,
    Hole,
    /// it stands for a term whose check waits
    StandIn,
    /// an omitted `⦃x⦄`: solve it whole
    Instance,
    /// it is older than the trial in progress
    Frozen,
    /// a trial that was dropped left it open
    Dropped,
    /// an unknown of a test of the unifier's: never solved, never reported
    Unknown,
}

/// How far the work on what waits has gone. Each stage allows what the earlier ones do. All that a stage solves is forced.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Stage {
    /// while the text is read
    Walk,
    /// pairs that were parked for an open level or beneath an unfolding go on; records are split; normal forms are read
    Horizon,
    /// blanks at a type with one element
    One,
    /// the rule under an eliminator
    Invert,
    /// pruned types read again, and repeated variables
    Last,
}

const STAGES: [Stage; 4] = [Stage::Horizon, Stage::One, Stage::Invert, Stage::Last];

type Words = std::rc::Rc<dyn Fn(&mut El<'_, '_>, Why) -> Finding>;
/// All that is open in what a term goes by, and whether it can work on its text now.
pub type Sees = std::rc::Rc<dyn Fn(&mut El<'_, '_>) -> (Vec<On>, bool)>;
type Asks = Box<dyn Fn(&mut El<'_, '_>) -> Option<On>>;

/// How a comparison is told if it fails after it has waited.
#[derive(Clone)]
pub enum Late {
    Types,
    /// of a term's type and its goal
    Result,
    Boundary,
    /// in its maker's words
    Says(Words),
}

/// Where a comparison was asked.
#[derive(Clone)]
pub struct Site {
    pub cx: Cx,
    pub at: Place,
    pub late: Late,
    /// the face on which the rule asks, beyond those of the context
    pub face: Val,
}

impl Site {
    pub fn new(cx: Cx, at: Place, late: Late) -> Site {
        let face = Val::TOP;
        Site { cx, at, late, face }
    }
}

/// When a term that waits is taken up.
pub enum Until {
    /// the head form of this value or type is not stuck on a blank
    Head(Val),
    Solved(On),
    /// its maker finds nothing more to wait for
    Asked(Asks),
}

/// What a term that waits is told when it is taken up.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum When {
    /// what it waited for has come
    Ready,
    /// Nothing else can decide it: it says its last word, or refuses. It does not wait again for the same thing.
    Last,
}

/// The last word of a term that waits. The lesser is heard first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Speaks {
    /// it says what the open type must be, as a tuple pattern does
    OfItsType,
    /// it waits by choice, and is read as things stand
    AsThingsStand,
    /// a call, whose last term or result may decide what it waits for
    ByItsMatch,
    /// the same, with an equation in which something is open
    ByAnOpenEquation,
    /// a call that can pass over what it waits for
    ByWhatIsKnown,
    /// a call that cannot work on its text as it is
    AfterItsText,
    Refuses,
    /// it refuses after the checks for which it may wait
    RefusesLast,
    /// the same, at the end of a text alone
    WhenAllHasEnded,
    /// it has none: what it waits for is told as open
    Never,
}

/// None: the blank has been left to another wait.
type Go = Box<dyn FnOnce(&mut El<'_, '_>, When) -> Res<Option<Out>>>;

/// Where the reading of the text stands, beside its context. A term that has waited goes on as it stood.
#[derive(Clone, Copy, Default)]
pub struct Now {
    /// how many calls stand around
    pub around: u32,
    /// how many blanks there were when the innermost check began (0 in a text with no check), and how many checks stand outside the term that was taken up
    pub began: Option<u32>,
    outside: u32,
    /// the text is read as a type; as one under a face that splits
    pub in_a_type: bool,
    pub in_a_branch: bool,
    /// of the innermost such type: its place, the blanks before it, and what stood around it
    pub branch: Option<(Place, u32, Around)>,
    /// in a `let`, form or check that stands in a type, whose binders end no text
    pub inside: bool,
    /// in a `let` whose type is inferred
    pub in_a_let: bool,
    /// the next type is written on a binder, and ends when it has met the domain
    pub annotates: bool,
    /// the number of the innermost text at whose end forms and calls stop waiting (seal.rs)
    pub ends: u32,
}

/// How many calls and checks stand around, and whether a check or `let` does.
pub type Around = (u32, usize, bool);

/// How many blanks, levels, moves, jobs, and holes or lifted definitions there were when a check began.
#[derive(Clone, Copy)]
struct Began {
    blanks: u32,
    levels: u32,
    moved: u32,
    jobs: u32,
    made: u32,
}

impl Now {
    /// A check stands around that can wait for the blank.
    pub fn can_wait_for(self, b: u32) -> bool {
        self.began.is_some_and(|it| b < it)
    }
}

struct Later {
    stand_in: BlankId,
    until: Until,
    /// all that is open in what it goes by; none: what it waits for
    sees: Option<Sees>,
    speaks: Speaks,
    /// it has nothing to say of what it waits for now, and can only refuse
    mute: bool,
    /// the type under a face that splits, in a part of which it has waited to the end
    overdue: Option<Place>,
    /// nothing evaluates the term
    unread: bool,
    now: Now,
    go: Go,
}

enum Work {
    Done,
    Unify(Problem),
    Levels(Level, Level),
    /// the blank's type may come to have one element
    Unit(BlankId),
    Term(Box<Later>),
}

struct Job {
    work: Work,
    run: Run,
    site: u32,
    /// its place in the order of posting, which it keeps when it is parked again
    posted: u32,
    /// the next of its run
    next: u32,
    /// a range of `ons`
    on: (u32, u32),
    why: Blocked,
    queued: bool,
    repeated: bool,
    /// the term in whose text it was posted, if that had waited: a place in `resumed`
    resumed: u32,
    /// the stage at which it was last run
    tried: Stage,
    /// the choice of which it comes: a place in `choices`
    chosen: u32,
}

/// A stretch of checking that answers for the comparisons posted in it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Run(u32);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Reads {
    /// nothing evaluates what is built in it: the kernel is the first to read it
    Nothing,
    /// what is built is evaluated, so each check has a run of its own, and the smallest term that waits is stood for
    EachPart,
}

struct RunRow {
    reads: Reads,
    waiting: u32,
    jobs: u32,
    /// what stands for the run's term, and the term
    stood: Option<(BlankId, Out)>,
}

/// No run: a level equation or a universe guards no term.
const NO_RUN: Run = Run(0);
const NONE: u32 = u32::MAX;
const ROOM_FOR_WORDS: u64 = 1 << 21;

pub struct Origin {
    pub cx: Cx,
    pub at: Place,
    /// the innermost text that was being read
    pub text: Option<TmId>,
    /// how it is told
    pub what: BlankOrigin,
    /// it was made for a `_`, or for an argument or field that is left out
    pub an_argument: bool,
    pub role: Role,
    /// of a stand-in: the run or the job that lets it through
    by: By,
    narrowed: bool,
}

impl Origin {
    fn new(cx: Cx, at: Place, what: BlankOrigin, role: Role) -> Origin {
        use BlankOrigin::{Field, Implicit, Written};
        let (by, narrowed, text) = (By::Nothing, false, None);
        Origin {
            cx,
            at,
            text,
            what,
            an_argument: matches!(what, Written | Implicit { .. } | Field { .. }),
            role,
            by,
            narrowed,
        }
    }
}

#[derive(Clone, Copy)]
enum By {
    Nothing,
    Run(Run),
    Job(u32),
}

/// On whose account jobs are posted.
struct Account {
    /// until it has a place in `sites`
    site: Option<Site>,
    id: u32,
    /// of the job that is being run
    posted: u32,
    /// the kernel repeats the comparison
    repeated: bool,
}

impl Account {
    fn new(site: Option<Site>, repeated: bool) -> Account {
        let (id, posted) = (NONE, NONE);
        Account {
            site,
            id,
            posted,
            repeated,
        }
    }
}

pub struct Waiting {
    jobs: Vec<Job>,
    ons: Vec<On>,
    /// lists of jobs: job, next
    links: Vec<(u32, u32)>,
    runs: Vec<RunRow>,
    run: Run,
    sites: Vec<Site>,
    /// of each, the innermost text that was being read
    texts: Vec<Option<TmId>>,
    asked: Account,
    woken: VecDeque<u32>,
    woken_terms: VecDeque<u32>,
    /// of each term that was taken up: when it was posted, and the place here of the text in which it stands
    resumed: Vec<(u32, u32)>,
    resuming: u32,
    /// of each in `resumed`, what stands for the term
    stands_for_it: Vec<BlankId>,
    /// how often blanks had moved when a pair was last posted to be run at once, and how many were posted so since they did
    soon: [u32; 2],
    /// where each call of a tactic that has chosen begins (`true`), and each form whose faces wait
    choices: Vec<(Mark, bool)>,
    /// of each call that may be gone past: where its text begins and ends, and whether it has moved something older
    watched: Vec<(Mark, u32, bool)>,
    chosen: u32,
    /// while work comes of a choice: what is frozen without it
    tried: [u32; 2],
    /// comparisons that failed after they had waited, in the run for words: told at the next horizon
    failed: Vec<Finding>,
    /// so many of them are older than the trial in progress
    failed_before: usize,
    /// not 0 where the first failure ends the work; 1 in a trial whose term may be dropped unchecked, so that nothing is left to the kernel
    tries: u32,
    ending: Ending,
    /// what was posted before the trial in progress is not taken up
    floor: u32,
    /// how many walks of the unifier are under way
    walks: u32,
    stage: Stage,
    /// the moves up to which the news has been heard
    heard: u32,
    news: Vec<News>,
    /// the least age of a blank or level that has moved
    oldest: u32,
    /// the age of each that has been solved or pruned
    moved: Vec<u32>,
    /// those in progress
    checks: Vec<Began>,
    /// the first job of the text that is watched
    watched_from: u32,
    /// how many jobs wait, and how many were given up
    live: u32,
    given_up: usize,
    /// the blanks below this have been asked whether their types have one element
    units: u32,
    /// blanks that are asked again, since they were frozen then
    frozen_units: Vec<BlankId>,
    /// by the stage that is next offered to them; in the first place the terms that wait
    due: [Vec<u32>; STAGES.len() + 2],
    origins: Vec<Origin>,
    /// of a blank that was made with its solution, to name a value
    of_a_value: Origin,
    level_origins: Vec<(Place, LevelOrigin, u32)>,
    /// of what the unifier has made for a part of another: the one that was made for a text
    part_of: Map<On, On>,
    /// the job for an equation of levels, by its sides as they were solved then and the posting of which it came
    equations: Map<([Level; 2], u32), u32>,
}

/// Lists that are empty.
#[derive(Default)]
pub struct Room(Vec<RunRow>, Vec<Origin>, Vec<News>);

impl Waiting {
    pub fn trade(&mut self, room: &mut Room) {
        room.0.extend(self.runs.drain(..1));
        std::mem::swap(&mut self.runs, &mut room.0);
        std::mem::swap(&mut self.origins, &mut room.1);
        std::mem::swap(&mut self.news, &mut room.2);
        room.0.clear();
        room.1.clear();
        room.2.clear();
    }
}

impl Waiting {
    /// The job comes of the text that was read from the mark on, until so many jobs had been posted.
    fn is_of(&self, it: &Job, from: Mark, to: u32) -> bool {
        let at = |k: u32| Some((k, *self.resumed.get(k as usize)?));
        let terms = std::iter::successors(at(it.resumed), |it| at(it.1.1));
        let mut posted = terms.clone().map(|it| it.1.0).chain([it.posted]);
        let mut elsewhere = terms.filter(|it| it.0 >= from.resumed);
        posted.any(|k| (from.jobs..to).contains(&k)) && !elsewhere.any(|it| it.1.0 < from.jobs)
    }

    /// A limit has ended all walks and trials.
    pub fn break_off(&mut self) {
        let new = Waiting::default();
        (self.run, self.asked, self.stage) = (new.run, new.asked, new.stage);
        (self.resuming, self.chosen, self.soon) = (NONE, NONE, [0; 2]);
        (self.walks, self.tries, self.floor) = (0, 0, 0);
    }
}

impl Default for Waiting {
    fn default() -> Waiting {
        let run = |reads| RunRow {
            reads,
            waiting: 0,
            jobs: NONE,
            stood: None,
        };
        Waiting {
            jobs: Vec::new(),
            ons: Vec::new(),
            links: Vec::new(),
            runs: vec![run(Reads::EachPart)],
            run: NO_RUN,
            sites: Vec::new(),
            texts: Vec::new(),
            asked: Account::new(None, false),
            woken: Default::default(),
            woken_terms: Default::default(),
            resumed: Vec::new(),
            resuming: NONE,
            stands_for_it: Vec::new(),
            soon: [0; 2],
            choices: Vec::new(),
            watched: Vec::new(),
            chosen: NONE,
            tried: [0; 2],
            failed: Vec::new(),
            failed_before: 0,
            tries: 0,
            ending: Ending::Text,
            floor: 0,
            walks: 0,
            stage: Stage::Walk,
            heard: 0,
            news: Vec::new(),
            oldest: NONE,
            moved: Vec::new(),
            checks: Vec::new(),
            watched_from: 0,
            live: 0,
            given_up: 0,
            units: 0,
            frozen_units: Vec::new(),
            due: Default::default(),
            origins: Vec::new(),
            part_of: Map::default(),
            equations: Map::default(),
            of_a_value: Origin::new(
                Cx::EMPTY,
                Place::default(),
                BlankOrigin::StandIn,
                Role::Unknown,
            ),
            level_origins: Vec::new(),
        }
    }
}

impl El<'_, '_> {
    /// A blank of this type here.
    pub fn blank(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        what: BlankOrigin,
        role: Role,
    ) -> (BlankId, Out) {
        // (a let is its value to a blank that the unifier solves)
        let k = match role {
            Role::Free => self.m.outer(cx.k, cx.k.bound),
            _ => cx.k,
        };
        let text = self.told.in_hand;
        (self.w.origins).push(Origin {
            text,
            ..Origin::new(cx, at, what, role)
        });
        let (b, val) = (self.m).new_blank(k, ty, self.w.origins.len() as u32 - 1);
        self.m.row_mut(b).guard = role != Role::Free;
        let tm = self.m.blank_node(b, cx.k);
        (b, Out { tm, val })
    }

    fn stand_in(&mut self, cx: Cx, ty: Val, at: Place) -> (BlankId, Out) {
        self.blank(cx, ty, at, BlankOrigin::StandIn, Role::StandIn)
    }

    /// A blank that the unifier makes of another, in a context of values that extends or restates that one's.
    pub fn blank_like(
        &mut self,
        from: BlankId,
        k: antt_values::Cx,
        ty: Val,
        what: BlankOrigin,
        role: Role,
    ) -> (BlankId, Out) {
        let Origin { cx, at, .. } = *self.origin(from);
        let own = self.with_values(cx, self.m.row(from).cx);
        let cx = self.with_values(own, k);
        let it = self.blank(cx, ty, at, what, role);
        self.inherit_age(On::Blank(it.0), On::Blank(from));
        it
    }

    /// A blank that is a type, in a universe of its own.
    pub fn type_blank(
        &mut self,
        cx: Cx,
        at: Place,
        what: BlankOrigin,
        role: Role,
    ) -> (BlankId, Out, Level) {
        let next = antt_tree::finding::Blank(self.m.blanks_made()[0]);
        let level = self.level_blank(at, LevelOrigin::UniverseOf(next));
        let (b, out) = self.blank(cx, self.m.universe_at(level), at, what, role);
        (b, out, level)
    }

    pub fn level_blank(&mut self, at: Place, what: LevelOrigin) -> Level {
        self.w.level_origins.push((at, what, NONE));
        self.m.new_level().1
    }

    /// The reading of a value, or a blank that stands for it.
    pub fn quote_or_name(&mut self, cx: Cx, v: Val, ty: Val, at: Place) -> Tm {
        // (in a form what is open is computed when the form is lifted, but for what a hole holds up)
        let mut later = self.infers_by_value(cx) && self.m.open_in(v) != Open::Nothing;
        if later && self.sketch {
            let mut open = Vec::new();
            self.open_in_value(v, &mut open);
            later = !open.into_iter().any(|on| self.hangs_on_a_hole(on));
        }
        if !later && let Some(t) = self.computed_for_a_form(cx, cx.k, v, ty) {
            return t;
        }
        let next = self.m.blanks_made()[0];
        let t = self.m.quote_or_name(cx.k, v, ty, later);
        if let Node::Blank(b) = self.m.node(t)
            && b.0 >= next
        {
            let origin = Origin::new(cx, at, BlankOrigin::StandIn, Role::Unknown);
            self.m.row_mut(b).origin = self.w.origins.len() as u32;
            self.w.origins.push(origin);
        }
        t
    }

    pub fn origin(&self, b: BlankId) -> &Origin {
        let origins = &self.w.origins;
        (origins.get(self.m.row(b).origin as usize)).unwrap_or(&self.w.of_a_value)
    }

    fn origin_mut(&mut self, b: BlankId) -> &mut Origin {
        &mut self.w.origins[self.m.row(b).origin as usize]
    }

    /// Gives the blank another origin.
    pub fn tell_as(&mut self, b: BlankId, at: Place, what: BlankOrigin) {
        let it = self.origin_mut(b);
        (it.at, it.what) = (at, what);
    }

    pub fn tell_level_as(&mut self, p: u32, at: Place, what: LevelOrigin) {
        let it = &mut self.w.level_origins[(p - FIRST_BLANK) as usize];
        (it.0, it.1) = (at, what);
    }

    /// From now on the work comes of this choice, so that what is older than its call is frozen.
    fn come_of(&mut self, chosen: u32) -> (u32, [u32; 2], Frozen) {
        let w = &mut self.w;
        let tried = match w.chosen {
            NONE => self.m.frozen_below(),
            _ => w.tried,
        };
        let call = w.choices.get(chosen as usize);
        let floor = tried.map(|age| age.max(call.map_or(0, |it| it.0.blanks + it.0.levels)));
        let (outer, below) = (replace(&mut w.chosen, chosen), replace(&mut w.tried, tried));
        (outer, below, self.m.freeze_below(floor))
    }

    fn come_back(&mut self, (chosen, tried, frozen): (u32, [u32; 2], Frozen)) {
        (self.w.chosen, self.w.tried) = (chosen, tried);
        self.m.thaw(frozen);
    }

    /// `f` puts in what a tactic has chosen. That, and what still waits in the text between the last two marks, solves nothing older
    /// than the first, now or later.
    pub fn by_a_choice<T>(&mut self, marks: [Mark; 3], f: impl FnOnce(&mut Self) -> T) -> T {
        let ([call, from, to], w) = (marks, &mut self.w);
        w.choices.push((call, true));
        let chosen = w.choices.len() as u32 - 1;
        for k in from.jobs as usize..w.jobs.len() {
            if w.is_of(&w.jobs[k], from, to.jobs) {
                match w.choices.get_mut(w.jobs[k].chosen as usize) {
                    // (the choice of a call inside holds more)
                    Some(inside) if inside.0.jobs > call.jobs => inside.1 = true,
                    _ => w.jobs[k].chosen = chosen,
                }
            }
        }
        let outer = self.come_of(chosen);
        let found = f(self);
        self.come_back(outer);
        found
    }

    /// What `f` compares solves nothing older than the mark, now or later.
    pub fn solving_since<T>(&mut self, mark: Mark, f: impl FnOnce(&mut Self) -> T) -> T {
        self.m.hand_ages_on();
        let w = &mut self.w;
        let of_a_tactic = w.choices.get(w.chosen as usize).is_some_and(|it| it.1);
        w.choices.push((mark, of_a_tactic));
        let outer = self.come_of(self.w.choices.len() as u32 - 1);
        let found = f(self);
        self.come_back(outer);
        found
    }

    pub fn role(&self, b: BlankId) -> Role {
        match self.origin(b).role {
            Role::Free | Role::Instance if self.m.is_frozen(b) => Role::Frozen,
            role => role,
        }
    }

    pub fn is_open(&self, b: BlankId) -> bool {
        self.m.is_wanted(b)
    }

    /// Fills an `Instance`, or a blank whose maker has found its term. What waited for it is queued.
    pub fn fill(&mut self, b: BlankId, by: Out) {
        let here = self.origin(b).cx;
        let tm = self.as_its_leaf_takes_it(here, by.tm);
        let it = At { tm, cx: here.k };
        if self.m.row(b).guard && self.infers_by_value(here) {
            self.lifts.waited.insert(b, it);
        }
        self.m.solve(b, by.val, Some(it));
    }

    /// `a ≡ b` at `ty`, or as types. What waits guards the run in progress. `repeated`: the kernel makes the same comparison on the term
    /// that is built: at its change of mode, at a constructor's indices, at a boundary, or where faces overlap.
    pub fn compare(
        &mut self,
        site: Site,
        ty: Option<Val>,
        a: Val,
        b: Val,
        repeated: bool,
    ) -> Res<Compared> {
        if a == b {
            return Ok(Compared::Held);
        }
        let repeated = repeated && self.is_all_put(site.cx);
        let closed = !a.meta() && !b.meta() || self.nothing_open();
        if repeated && closed && !self.wording && self.may_leave() {
            if cfg!(antt_audit_comparisons) {
                self.audit_what_is_left(site.cx.depth(), [ty.unwrap_or(Val::NONE), a, b]);
            }
            self.m.a_rule();
            return self.settle().map(|()| Compared::Held);
        }
        let pair = unify::Pair::at(site.cx, ty, a, b);
        if self.guessing && !closed {
            self.told.compared.push((pair, site.clone()));
        }
        self.compare_pair(pair, site, repeated)
    }

    /// For the words of a refusal: what was left to the kernel is not computed again beyond a small room.
    /// The first comparison that needs more is noted.
    pub(crate) fn differ_at_small_cost(&mut self, depth: u32, [ty, a, b]: [Val; 3]) -> bool {
        // (a guess is told only if all has held)
        let room = match self.guessing {
            true => u64::MAX,
            false => ROOM_FOR_WORDS.min(self.m.meter.left() / 2),
        };
        let equal = (self.m).within_or_unfinished(room, |m| m.conv(depth as usize, ty, a, b));
        let elsewhere = self.told.dear.is_some_and(|it| it.1 != self.site().at);
        self.told.more_are_dear |= elsewhere && equal.is_err();
        if let (Err(_), ..5, Some(whole)) = (equal, self.told.all_dear.len(), self.unifier.whole) {
            let (&Site { cx, at, .. }, whole) = (self.site(), unify::from_its_start(self, whole));
            let (all, both) = (&mut self.told.all_dear, [whole.a, whole.b]);
            if all.iter().all(|it| (it.1, it.3) != (at, both)) {
                all.push((cx, at, whole.ty.is_none(), both));
            }
        }
        if let (Err(calls), None, Some(whole)) = (equal, self.told.dear, self.unifier.whole) {
            let (Site { cx, at, .. }, whole) = (self.site(), unify::from_its_start(self, whole));
            let long = (*cx, *at, whole.ty.is_none(), [whole.a, whole.b]);
            (self.told.dear, self.told.unfinished) = (Some(long), calls);
            self.told.around_the_dear = self.told.comparing.zip(self.told.again);
        }
        matches!(equal, Ok(false))
    }

    /// For the words of a refusal: the two differ whatever is solved, and a small room shows it.
    pub(crate) fn differ_for_words(&mut self, pair: unify::Pair) -> bool {
        let ask = |el: &mut Self| unify::ask(el, pair);
        let room = (ROOM_FOR_WORDS / 32).min(self.m.meter.left() / 8);
        antt_values::view::within(self, |el| el.m, room, ask) == Some(Asked::No)
    }

    fn compare_pair(&mut self, pair: unify::Pair, site: Site, repeated: bool) -> Res<Compared> {
        self.m.a_rule();
        let (leave, comparing) = (repeated && self.may_leave(), self.told.comparing);
        (self.told.comparing).get_or_insert((
            site.cx,
            site.at,
            pair.ty.is_none(),
            [pair.a, pair.b],
        ));
        let (cx, face) = (site.cx, site.face);
        let outer = replace(&mut self.w.asked, Account::new(Some(site), repeated));
        let found = self.walking(|el| unify::compare(el, pair, leave));
        self.w.asked = outer;
        if cfg!(antt_audit_comparisons)
            && !leave
            && pair.depth == cx.depth()
            && self.nothing_open_in(pair)
        {
            match found {
                Ok(Compared::Held) => self.audit_comparison((cx, face), pair, true),
                Ok(Compared::Differs(_)) => self.audit_comparison((cx, face), pair, false),
                _ => {}
            }
        }
        let settled = match found {
            Ok(Compared::Held | Compared::Waits) => self.settle(),
            _ => Ok(()),
        };
        self.told.comparing = comparing;
        settled.and(found)
    }

    fn walking(&mut self, f: impl FnOnce(&mut Self) -> Res<Compared>) -> Res<Compared> {
        self.w.walks += 1;
        let found = self.in_phase(antt_tree::made::Phase::Unification, f);
        self.note_where_solved();
        self.w.walks -= 1;
        found
    }

    /// `compare`, with the refusal that the rule gives if the two differ. Returns whether the comparison has held.
    pub fn same(
        &mut self,
        site: Site,
        ty: Option<Val>,
        [a, b]: [Val; 2],
        repeated: bool,
        refuse: impl FnOnce(&mut Self, Why) -> Finding,
    ) -> Res<bool> {
        match self.compare(site, ty, a, b, repeated)? {
            Compared::Held => Ok(true),
            Compared::Waits => Ok(false),
            Compared::Differs(why) => Err(refuse(self, why)),
        }
    }

    /// What `f` leaves waiting was asked there.
    pub fn asked_at<T>(&mut self, site: Site, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = replace(&mut self.w.asked, Account::new(Some(site), false));
        let found = f(self);
        self.w.asked = outer;
        found
    }

    /// Where the comparison in progress was asked.
    pub fn site(&self) -> &Site {
        match &self.w.asked.site {
            Some(site) => site,
            None => &self.w.sites[self.w.asked.id as usize],
        }
    }

    /// The context of the comparison that is in hand.
    pub fn compared_in(&self) -> Option<Cx> {
        let posted = || self.w.sites.get(self.w.asked.id as usize);
        self.w.asked.site.as_ref().or_else(posted).map(|it| it.cx)
    }

    /// As they stand: nothing is solved or parked, and nothing is put off for its cost.
    pub fn ask(&mut self, cx: Cx, ty: Option<Val>, a: Val, b: Val) -> Asked {
        let stage = replace(&mut self.w.stage, Stage::Horizon);
        let pair = unify::Pair::at(cx, ty, a, b);
        let found = (self.if_closed(cx, pair)).unwrap_or_else(|| unify::ask(self, pair));
        self.w.stage = stage;
        if cfg!(antt_audit_comparisons) && a != b && self.nothing_open_in(pair) {
            self.audit_comparison((cx, Val::TOP), pair, found == Asked::Yes);
        }
        found
    }

    pub fn stage(&self) -> Stage {
        self.w.stage
    }

    /// How many blanks and levels have been solved.
    pub fn progress(&self) -> u32 {
        self.m.moves()
    }

    /// The unifier's problem waits. A pair guards the run in progress.
    pub fn park(&mut self, problem: Problem, on: &[On], why: Blocked) {
        let run = if problem.guards() { self.w.run } else { NO_RUN };
        let job = self.post(Work::Unify(problem), run, on, why);
        // no stage is left to it, so all that it names wakes it
        if let (Stage::Last, Problem::Pair(p)) = (self.w.stage, problem) {
            let mut all = Vec::new();
            ([p.a, p.b].into_iter().chain(p.ty)).for_each(|v| self.open_in_value(v, &mut all));
            self.wake_by(job, &all);
        }
    }

    /// The problem is run when what has been woken has run.
    pub fn park_soon(&mut self, problem: Problem) {
        // (while nothing moves it may come back without end, and each job is kept)
        let ([then, times], now) = (self.w.soon, self.m.moves());
        self.w.soon = [
            now,
            if then == now {
                times.saturating_add(1)
            } else {
                0
            },
        ];
        if self.w.soon[1] > 64 {
            self.m.meter.tick_steps(size_of::<Job>() as u64);
            self.m.holds_beside(2 * size_of::<Job>());
        }
        let job = self.post(Work::Unify(problem), self.w.run, &[], Blocked::FlexFlex);
        self.w.jobs[job as usize].queued = true;
        self.w.woken.push_back(job);
    }

    /// A comparison that is run again does not post an equation that already waits for it.
    pub(crate) fn park_levels(&mut self, a: Level, b: Level, on: &[On]) {
        let key = ([a, b].map(|l| self.m.solved_level(l)), self.w.asked.posted);
        let (w, again) = (&self.w, key.1 != NONE);
        let waits = |&k: &u32| {
            let it = &w.jobs[k as usize];
            matches!(it.work, Work::Levels(..)) && it.tried <= w.stage
        };
        if !w.equations.get(&key).is_some_and(waits) {
            let job = self.post(Work::Levels(a, b), NO_RUN, on, Blocked::LevelNonUnitary);
            self.w.equations.extend(again.then_some((key, job)));
        }
    }

    fn post(&mut self, work: Work, run: Run, on: &[On], why: Blocked) -> u32 {
        let w = &mut self.w;
        if let Some(site) = w.asked.site.take() {
            w.asked.id = w.sites.len() as u32;
            w.sites.push(site);
            w.texts.push(self.told.in_hand);
        }
        let frozen = |&it: &On| match it {
            On::Blank(b) => self.m.is_frozen(b),
            On::Level(p) => self.m.level_is_frozen(p),
        };
        if w.choices.get(w.chosen as usize).is_some_and(|it| it.1)
            && matches!(why, Blocked::NotInvertible | Blocked::LevelNonUnitary)
            && on.iter().any(frozen)
            && let Some(site) = w.sites.get(w.asked.id as usize)
        {
            self.told.chosen_at.insert(site.at);
        }
        let job = w.jobs.len() as u32;
        let due = match work {
            Work::Term(_) => Stage::Walk as usize,
            Work::Levels(..) if w.stage == Stage::Walk => Stage::Horizon as usize,
            Work::Levels(..) | Work::Unit(_) => STAGES.len() + 1,
            _ => w.stage as usize + 1,
        };
        w.live += u32::from(!matches!(work, Work::Unit(_)));
        let row = &mut w.runs[run.0 as usize];
        row.waiting += 1;
        let from = w.ons.len() as u32;
        w.ons.extend(on);
        w.jobs.push(Job {
            work,
            run,
            site: w.asked.id,
            posted: w.asked.posted.min(job),
            next: replace(&mut row.jobs, job),
            on: (from, w.ons.len() as u32),
            why,
            queued: false,
            repeated: w.asked.repeated,
            resumed: w.resuming,
            tried: w.stage,
            chosen: w.chosen,
        });
        w.due[due].push(job);
        // (what was solved after the walk had noted it wakes no one any more)
        let gone = |&it: &On| match it {
            On::Blank(b) => self.m.solution(b).is_some(),
            On::Level(p) => !self.m.level_is_open(p),
        };
        if due != Stage::Walk as usize && on.iter().any(gone) {
            w.jobs[job as usize].queued = true;
            w.woken.push_back(job);
        }
        self.wake_by(job, on);
        job
    }

    /// All that the comparison in hand has waited for, each once.
    pub fn has_waited_for(&self) -> Vec<BlankId> {
        let (w, mut all) = (&self.w, Vec::new());
        for job in w.jobs.iter().filter(|job| job.site == w.asked.id) {
            for on in &w.ons[job.on.0 as usize..job.on.1 as usize] {
                match *on {
                    On::Blank(b) if !all.contains(&b) => all.push(b),
                    _ => {}
                }
            }
        }
        all
    }

    fn wake_by(&mut self, job: u32, on: &[On]) {
        for &it in on {
            let list = match it {
                On::Blank(b) => &mut self.m.row_mut(b).waiting,
                On::Level(p) => &mut self.w.level_origins[(p - FIRST_BLANK) as usize].2,
            };
            self.w.links.push((job, *list));
            *list = self.w.links.len() as u32 - 1;
        }
    }

    fn wake(&mut self, mut list: u32, by: News) {
        let (renamed, w) = (self.only_renames(by), &mut self.w);
        let mut found = Vec::new();
        while list != NONE {
            let (link, job) = (list, w.links[list as usize].0);
            list = w.links[list as usize].1;
            let it = &mut w.jobs[job as usize];
            let on = &mut w.ons[it.on.0 as usize..it.on.1 as usize];
            if let (Some([old, new @ On::Level(p)]), true) = (renamed, it.tried < Stage::Last)
                && matches!(it.work, Work::Levels(..) | Work::Unify(_))
                && (on.iter()).all(|&it| matches!(it, On::Level(_)) && it != new)
            {
                (on.iter_mut()).for_each(|it| *it = if *it == old { new } else { *it });
                let its = &mut w.level_origins[(p - FIRST_BLANK) as usize].2;
                w.links[link as usize].1 = replace(its, link);
            } else if !matches!(it.work, Work::Done) && !replace(&mut it.queued, true) {
                found.push((it.posted, job));
            }
        }
        found.sort_unstable();
        for (_, job) in found {
            match w.jobs[job as usize].work {
                Work::Term(_) => w.woken_terms.push_back(job),
                Work::Unit(_) => w.due[Stage::One as usize].push(job),
                _ => w.woken.push_back(job),
            }
        }
    }

    fn note_where_solved(&mut self) {
        let posted = || self.w.sites.get(self.w.asked.id as usize);
        let site = || self.w.asked.site.as_ref().or_else(posted);
        let site = (self.wording || self.sketch).then(site);
        if let Some(at) = site.flatten().map(|it| it.at) {
            for it in self.m.news_so_far() {
                if let News::Solved(b) = it {
                    self.told.solved_at.entry(b.0).or_insert(at);
                }
            }
        }
    }

    /// What `f` gives, and whether it has solved or pruned something that is older than the mark.
    fn watching<T>(&mut self, mark: Mark, f: impl FnOnce(&mut Self) -> T) -> (T, bool) {
        self.wake_solved();
        let outer = replace(&mut self.w.oldest, NONE);
        let from = replace(&mut self.w.watched_from, mark.jobs);
        let found = f(self);
        self.wake_solved();
        self.w.watched_from = from;
        let moved = self.has_moved_before(mark);
        self.w.oldest = self.w.oldest.min(outer);
        (found, moved)
    }

    /// The number under which the text of a call that begins at the mark is watched from now on.
    pub fn watch(&mut self, call: Mark) -> usize {
        self.w.watched.push((call, NONE, false));
        self.w.watched.len() - 1
    }

    /// Work that is posted from now on is not that text's.
    pub fn is_read_to_its_end(&mut self, watched: usize) {
        self.w.watched[watched].1 = self.w.jobs.len() as u32;
    }

    /// What `f` moves is no text's doing.
    pub(super) fn unwatched(&mut self, f: impl FnOnce(&mut Self)) {
        self.wake_solved();
        let oldest = self.w.oldest;
        f(self);
        self.wake_solved();
        self.w.oldest = oldest;
    }

    /// What `f` moves counts as moved by that text.
    pub fn watch_too<T>(&mut self, watched: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let (found, moved) = self.watching(self.w.watched[watched].0, f);
        self.w.watched[watched].2 |= moved;
        found
    }

    /// The text, or what waited in it, has solved or pruned something that is older than its call.
    pub fn has_moved_outside(&self, watched: usize) -> bool {
        self.w.watched[watched].2
    }

    /// The same, asked by work of that text.
    pub fn moves_outside(&mut self, watched: usize) -> bool {
        self.wake_solved();
        self.has_moved_outside(watched) || self.has_moved_before(self.w.watched[watched].0)
    }

    /// Returns what `check_ends` is given.
    #[inline]
    pub fn check_begins(&mut self) -> (Option<u32>, usize) {
        let ([blanks, levels], outer) = (self.m.blanks_made(), self.w.checks.len());
        self.w.checks.push(Began {
            blanks,
            levels,
            moved: self.w.moved.len() as u32,
            jobs: self.w.jobs.len() as u32,
            made: (self.holes_met() + self.how_many_lifted()) as u32,
        });
        (self.now.began.replace(blanks), outer)
    }

    #[inline]
    pub fn check_ends(&mut self, (began, outer): (Option<u32>, usize)) {
        self.now.began = began;
        self.w.checks.truncate(outer);
    }

    /// Each check around that is younger than the blank has solved something older than itself, left a comparison, or
    /// made a hole or a definition (s4 §4.5).
    pub fn no_check_can_wait(&mut self, b: BlankId) -> bool {
        self.wake_solved();
        let around = self.w.checks[self.now.outside as usize..].iter();
        around.filter(|it| b.0 < it.blanks).all(|it| {
            let older = |&age: &u32| age < it.blanks + it.levels;
            let left = |job: &Job| matches!(job.work, Work::Unify(_) | Work::Levels(..));
            self.w.moved[it.moved as usize..].iter().any(older)
                || self.w.jobs[it.jobs as usize..].iter().any(left)
                || (self.holes_met() + self.how_many_lifted()) as u32 > it.made
        })
    }

    /// Whether something older than `mark` has been solved so far.
    pub fn has_moved_before(&self, mark: Mark) -> bool {
        self.w.oldest < mark.blanks + mark.levels
    }

    fn wake_solved(&mut self) {
        if replace(&mut self.w.heard, self.m.moves()) == self.w.heard {
            return;
        }
        self.note_where_solved();
        let mut news = take(&mut self.w.news);
        self.m.news(&mut news);
        for it in news.drain(..) {
            let age = self.m.age(match it {
                News::Solved(b) | News::Pruned(b) => Ok(b),
                News::Level(p) => Err(p),
            });
            self.w.oldest = self.w.oldest.min(age);
            self.w.moved.push(age);
            if let News::Solved(b) = it {
                assert!(
                    self.origin(b).what != BlankOrigin::Hole,
                    "a hole was solved"
                );
            }
            let list = match it {
                News::Solved(b) | News::Pruned(b) => &mut self.m.row_mut(b).waiting,
                News::Level(p) => &mut self.w.level_origins[(p - FIRST_BLANK) as usize].2,
            };
            let list = replace(list, NONE);
            if list != NONE {
                self.wake(list, it);
            }
        }
        self.w.news = news;
    }

    /// Runs the comparisons that solutions have woken. A walk may ask for it before it unfolds for want of a blank.
    pub fn run_woken(&mut self) -> Res {
        loop {
            self.wake_solved();
            #[cfg(antt_second_reading)]
            turn(Flip::Waits, self.w.woken.make_contiguous());
            let Some(job) = self.w.woken.pop_front() else {
                return Ok(());
            };
            let stage = self.w.jobs[job as usize].tried.min(self.w.stage);
            self.take_up(job, stage, When::Ready)?;
        }
    }

    pub(crate) fn pairs_that_wait_on(&self, b: BlankId) -> Vec<unify::Pair> {
        let waits =
            |it: &Job| self.w.ons[it.on.0 as usize..it.on.1 as usize].contains(&On::Blank(b));
        let pair = |it: &Job| match it.work {
            Work::Unify(Problem::Pair(pair)) if waits(it) => Some(pair),
            _ => None,
        };
        self.w.jobs.iter().filter_map(pair).collect()
    }

    /// `run_woken` up to the first comparison that fails, also in the run for words.
    pub fn woken_hold(&mut self) -> Res {
        let tries = self.w.tries;
        self.w.tries = if tries == 1 { 1 } else { 2 };
        let held = self.run_woken();
        self.w.tries = tries;
        held
    }

    /// Runs all that solutions have woken; inside a walk, nothing.
    pub fn settle(&mut self) -> Res {
        if self.w.walks > 0 {
            return Ok(());
        }
        loop {
            self.run_woken()?;
            #[cfg(antt_second_reading)]
            turn(Flip::Waits, self.w.woken_terms.make_contiguous());
            let Some(job) = self.w.woken_terms.pop_front() else {
                return Ok(());
            };
            self.take_up(job, Stage::Walk, When::Ready)?;
        }
    }

    fn run_watched(&mut self, job: u32, stage: Stage, when: When) -> Res {
        self.m.meter.walk(self.w.watched.len() as u64);
        let (w, it) = (&self.w, &self.w.jobs[job as usize]);
        let of = |k: &usize| !w.watched[*k].2 && w.is_of(it, w.watched[*k].0, w.watched[*k].1);
        let mut done = None;
        let calls = Vec::from_iter((0..w.watched.len()).filter(of));
        if let Some(&k) = calls.last() {
            let run = |el: &mut Self| {
                let done = el.run_job(job, stage, when);
                el.wake_solved();
                for k in calls {
                    el.w.watched[k].2 |= el.has_moved_before(el.w.watched[k].0);
                }
                done
            };
            done = Some(self.watching(self.w.watched[k].0, run).0);
        }
        done.unwrap_or_else(|| self.run_job(job, stage, when))
    }

    /// What other text moves is not the watched text's.
    fn take_up(&mut self, job: u32, stage: Stage, when: When) -> Res {
        if let (When::Last, Work::Term(it)) = (when, &self.w.jobs[job as usize].work)
            && (Speaks::ByItsMatch..=Speaks::Refuses).contains(&it.speaks)
        {
            self.unifier.spoke = self.w.jobs.len() as u32;
        }
        if self.w.jobs[job as usize].posted >= self.w.watched_from {
            return self.run_watched(job, stage, when);
        }
        self.wake_solved();
        let before = (self.w.oldest, take(&mut self.w.watched_from));
        let done = self.run_watched(job, stage, when);
        self.wake_solved();
        (self.w.oldest, self.w.watched_from) = before;
        done
    }

    fn run_job(&mut self, job: u32, stage: Stage, when: When) -> Res {
        self.m.meter.probe();
        let it = &mut self.w.jobs[job as usize];
        let (work, run) = (replace(&mut it.work, Work::Done), it.run);
        if let Work::Done = work {
            return Ok(());
        }
        let (resumed, chosen, site) = (it.resumed, it.chosen, None);
        let asked = Account {
            site,
            id: it.site,
            posted: it.posted,
            repeated: it.repeated,
        };
        let w = &mut self.w;
        w.live -= u32::from(!matches!(work, Work::Unit(_)));
        let outer = (replace(&mut w.asked, asked), w.run, w.stage, w.resuming);
        (w.run, w.stage, w.resuming) = (run, stage, resumed);
        let choice = self.come_of(chosen);
        let w = &mut self.w;
        let text = w.texts.get(w.asked.id as usize).copied().flatten();
        let in_hand = replace(&mut self.told.in_hand, text);
        let done = match work {
            Work::Done => unreachable!(),
            Work::Unify(problem) => {
                let (&Site { cx, at, .. }, comparing) = (self.site(), self.told.comparing);
                let again = self.told.again.replace((cx, at));
                if let Problem::Pair(part) = problem {
                    let p = match part.more {
                        0 => part,
                        _ => unify::as_it_was_asked(self, part),
                    };
                    let types = p.ty.is_none() && p.depth == cx.depth();
                    (self.told.comparing).get_or_insert((cx, at, types, [p.a, p.b]));
                }
                let began = self.m.meter.steps();
                let found = self.walking(|el| unify::resume(el, problem));
                self.did(Doing::Retrying, None, began, None);
                let failed = found.map(|found| match found {
                    Compared::Differs(why) => Some(self.failed_late(problem, why)),
                    _ => None,
                });
                (self.told.again, self.told.comparing) = (again, comparing);
                failed
            }
            Work::Levels(a, b) => Ok(match self.levels_equal(a, b) {
                Compared::Differs(_) => Some(self.levels_failed_late(a, b)),
                _ => None,
            }),
            Work::Unit(b) => {
                self.its_one_element(b);
                Ok(None)
            }
            Work::Term(later) => self.go_on(*later, when).map(|()| None),
        };
        let w = &mut self.w;
        (w.asked, w.run, w.stage, w.resuming) = outer;
        self.told.in_hand = in_hand;
        // (what a tactic's choice lets through decides nothing older)
        let held = matches!(done, Ok(None));
        let chose = (self.w.choices.get(chosen as usize)).is_some_and(|it| it.1);
        if held && chose {
            self.one_less(run);
        }
        self.come_back(choice);
        if held && !chose {
            self.one_less(run);
        }
        match done
            .map_err(|no| no.in_text(text))?
            .map(|no| no.in_text(text))
        {
            None => {}
            // (its run lets nothing through, so the text can be read on for a fault of its own)
            Some(failed) if self.wording && self.w.tries == 0 => self.w.failed.push(failed),
            Some(failed) => return Err(failed),
        }
        Ok(())
    }

    /// A job of the run waits no more.
    fn one_less(&mut self, run: Run) {
        let row = &mut self.w.runs[run.0 as usize];
        row.waiting -= 1;
        if let Some((b, out)) = row.stood.filter(|_| row.waiting == 0)
            && self.is_open(b)
            && !self.m.is_frozen(b)
        {
            self.fill(b, out);
        }
    }

    fn reads(&self) -> Reads {
        self.w.runs[self.w.run.0 as usize].reads
    }

    /// Whether a comparison that the kernel repeats may be left to it, as far as nothing in it is open.
    pub fn may_leave(&self) -> bool {
        let may = self.leaves && self.reads() == Reads::Nothing && self.w.tries != 1;
        #[cfg(antt_second_reading)]
        let may = may && !antt_matches::flip::acts(Flip::Leave);
        may
    }

    /// In a declared type annotations are not put, and are asked about at the types that were found here. A form in the lists of a
    /// row's call may never be lifted.
    pub fn is_all_put(&self, cx: Cx) -> bool {
        !self.in_a_row(cx) && !self.ambient(cx).declared_type
    }

    /// Whether the pair that is being taken up again may be left to the kernel.
    pub fn may_leave_again(&self) -> bool {
        self.w.asked.repeated && self.may_leave()
    }

    /// Nothing is open but what stands for the terms that had waited and in whose text this is read.
    pub fn nothing_else_is_open(&self) -> bool {
        let out = |&k: &u32| Some(self.w.resumed.get(k as usize)?.1);
        let around = std::iter::successors(Some(self.w.resuming), out);
        let around = around.filter_map(|k| self.w.stands_for_it.get(k as usize).copied());
        let own = around.filter(|&b| self.is_open(b) && self.role(b) == Role::StandIn);
        self.nothing_open() || self.m.open_blanks() == [Set::from_iter(own).len() as u32, 0]
    }

    /// No blank and no level of the group is open.
    pub fn nothing_open(&self) -> bool {
        self.m.open_blanks() == [0; 2]
    }

    /// Whether a check must have a run of its own, though its caller does not evaluate the term.
    pub(crate) fn each_part_is_read(&self) -> bool {
        self.reads() == Reads::EachPart
    }

    fn in_a_run<T>(
        &mut self,
        reads: Reads,
        f: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<(T, Option<Run>)> {
        let outer = self.open_run(reads);
        let found = f(self);
        let waits = self.close_run(outer);
        Ok((found?, waits))
    }

    fn open_run(&mut self, reads: Reads) -> Run {
        let run = Run(self.w.runs.len() as u32);
        self.w.runs.push(RunRow {
            reads,
            waiting: 0,
            jobs: NONE,
            stood: None,
        });
        replace(&mut self.w.run, run)
    }

    /// Opens a run for the comparisons up to `close_run`, and returns the run around.
    pub fn open_a_guard(&mut self) -> Run {
        self.open_run(Reads::EachPart)
    }

    /// The run, if something in it waits.
    pub fn close_run(&mut self, outer: Run) -> Option<Run> {
        let run = replace(&mut self.w.run, outer);
        let waits = self.w.runs[run.0 as usize].waiting > 0;
        if self.w.runs[run.0 as usize].jobs == NONE && self.w.runs.len() == run.0 as usize + 1 {
            self.w.runs.pop();
        }
        waits.then_some(run)
    }

    /// Returns the term of type `ty` that `f` builds, with its value, or a stand-in if a comparison that `f` posted still waits.
    pub fn guarded(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        f: impl FnOnce(&mut Self) -> Res<Out>,
    ) -> Res<Out> {
        let out = self.guarded_part(cx, ty, at, f)?;
        Ok(self.valued(cx, out))
    }

    /// `guarded`, without the value.
    pub fn guarded_part(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        f: impl FnOnce(&mut Self) -> Res<Out>,
    ) -> Res<Out> {
        let (out, waits) = self.in_a_run(Reads::EachPart, f)?;
        Ok(self.stood_for(cx, ty, at, out, waits))
    }

    /// `guarded_part`, of a term whose type `f` finds.
    pub fn guarded_synth(
        &mut self,
        cx: Cx,
        at: Place,
        f: impl FnOnce(&mut Self) -> Res<(Out, Val)>,
    ) -> Res<(Out, Val)> {
        let ((out, ty), waits) = self.in_a_run(Reads::EachPart, f)?;
        Ok((self.stood_for(cx, ty, at, out, waits), ty))
    }

    pub fn stood_for(&mut self, cx: Cx, ty: Val, at: Place, out: Out, waits: Option<Run>) -> Out {
        let Some(run) = waits else {
            return out;
        };
        let (out, (b, stand_in)) = (self.valued(cx, out), self.stand_in(cx, ty, at));
        self.stands_until(b, run, out);
        stand_in
    }

    /// The blank stands for the term until the run's comparisons have held.
    fn stands_until(&mut self, b: BlankId, run: Run, out: Out) {
        self.origin_mut(b).by = By::Run(run);
        self.w.runs[run.0 as usize].stood = Some((b, out));
    }

    /// `f` builds what is evaluated as it stands, as a type is: each check in it is guarded by itself.
    pub fn part_by_part<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        match self.reads() {
            Reads::EachPart => f(self),
            _ => Ok(self.in_a_run(Reads::EachPart, f)?.0),
        }
    }

    /// `f` builds what only the kernel reads: a definition's body. Comparisons with nothing open are left to it, unless this run words a
    /// refusal.
    pub fn unread<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        Ok(self.in_a_run(Reads::Nothing, f)?.0)
    }

    /// `f`'s comparisons in a run of their own. Beside its result: where the first was asked that waits when all means are spent, and for
    /// what it waits.
    pub fn all_held<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<(T, Option<(Place, Option<On>)>)> {
        let mark = self.mark();
        let (found, waits) = self.in_a_run(Reads::EachPart, f)?;
        if waits.is_some() {
            self.horizon(mark, Ends::TheText)?;
        }
        let first = waits.and_then(|run| self.jobs_of(run).min_by_key(|job| job.posted));
        let told = |job: &Job| {
            let on = self.w.ons[job.on.0 as usize..job.on.1 as usize].first();
            (self.w.sites[job.site as usize].at, on.copied())
        };
        Ok((found, first.map(told)))
    }

    fn jobs_of(&self, run: Run) -> impl Iterator<Item = &Job> {
        let at = |k: u32| self.w.jobs.get(k as usize);
        let all =
            std::iter::successors(
                at(self.w.runs[run.0 as usize].jobs),
                move |job| at(job.next),
            );
        all.filter(|job| !matches!(job.work, Work::Done))
    }

    /// Its last word is what its open type must be.
    pub fn tells_its_type(&self, g: BlankId) -> bool {
        let By::Job(job) = self.origin(g).by else {
            return false;
        };
        matches!(&self.w.jobs[job as usize].work, Work::Term(it) if it.speaks == Speaks::OfItsType && !it.mute)
    }

    /// The term for which a stand-in stands, if it has been built.
    pub fn behind(&self, g: BlankId) -> Option<Tm> {
        self.built_behind(g).map(|it| it.tm)
    }

    pub(crate) fn first_narrowing(&mut self, g: BlankId) -> bool {
        !replace(&mut self.origin_mut(g).narrowed, true)
    }

    /// With its value, which is not computed with.
    pub(crate) fn built_behind(&self, g: BlankId) -> Option<Out> {
        match self.origin(g).by {
            By::Run(run) => self.w.runs[run.0 as usize].stood.map(|it| it.1),
            _ => None,
        }
    }

    /// What waits for the blank: comparisons and terms, each with what stands for the term that is held up.
    pub(crate) fn waiting_for(&self, it: On) -> Vec<(Option<Problem>, Option<BlankId>)> {
        let link = |k: u32| self.w.links.get(k as usize);
        let first = match it {
            On::Blank(b) => self.m.row(b).waiting,
            On::Level(p) => self.w.level_origins[(p - FIRST_BLANK) as usize].2,
        };
        let (all, wanted) = (std::iter::successors(link(first), |it| link(it.1)), it);
        let on = |job: &Job| &self.w.ons[job.on.0 as usize..job.on.1 as usize];
        let each = |it: &(u32, u32)| match &self.w.jobs[it.0 as usize] {
            job if !on(job).contains(&wanted) => None,
            Job {
                work: Work::Unify(problem),
                run,
                ..
            } => Some((
                Some(*problem),
                self.w.runs[run.0 as usize].stood.map(|it| it.0),
            )),
            Job {
                work: Work::Term(later),
                ..
            } => Some((None, Some(later.stand_in))),
            _ => None,
        };
        all.filter_map(each).collect()
    }

    /// A term or a look-up waits to fill it.
    pub fn will_be_filled(&self, g: BlankId) -> bool {
        !matches!(self.origin(g).by, By::Nothing)
    }

    /// The comparisons for which it waits.
    pub fn pending(&self, g: BlankId) -> Vec<(Problem, &Site)> {
        let By::Run(run) = self.origin(g).by else {
            return Vec::new();
        };
        let each = |job: &Job| match job.work {
            Work::Unify(problem) => Some((problem, &self.w.sites[job.site as usize])),
            _ => None,
        };
        self.jobs_of(run).filter_map(each).collect()
    }

    /// One of the comparisons for which it waited has failed.
    pub fn has_failed(&self, g: BlankId) -> bool {
        let By::Run(run) = self.origin(g).by else {
            return false;
        };
        self.w.runs[run.0 as usize].waiting as usize > self.jobs_of(run).count()
    }

    /// What a stand-in waits for directly. None: anything, since something of it has been woken and has not run.
    pub fn waits_for(&self, g: BlankId) -> Option<Vec<On>> {
        let (mut all, w) = (Vec::new(), &self.w);
        let mut add = |job: &Job| {
            all.extend(&w.ons[job.on.0 as usize..job.on.1 as usize]);
            !job.queued
        };
        let known = match self.origin(g).by {
            By::Run(run) => self.jobs_of(run).all(add),
            By::Job(job) => {
                !matches!(w.jobs[job as usize].work, Work::Done) && add(&w.jobs[job as usize])
            }
            By::Nothing => true,
        };
        known.then_some(all)
    }

    pub fn open_in(&mut self, until: &Until) -> Option<On> {
        match until {
            Until::Head(v) => {
                let v = self.m.former(*v);
                self.m.blocker(v).map(On::Blank)
            }
            Until::Asked(ask) => ask(self),
            Until::Solved(On::Blank(b)) => self.is_open(*b).then_some(On::Blank(*b)),
            Until::Solved(On::Level(p)) => self.m.level_is_open(*p).then_some(On::Level(*p)),
        }
    }

    /// An open blank or level that the value names.
    pub fn first_open(&mut self, v: Val) -> Option<On> {
        (self.m.first_open(v)).map(|it| it.map_or_else(On::Level, On::Blank))
    }

    /// A term of type `ty` cannot be built yet: returns a stand-in, and `go` builds the term later, in `cx`.
    /// The rule asks before it has done anything that `go` would do again.
    pub fn wait(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        until: Until,
        speaks: Speaks,
        go: impl FnOnce(&mut El<'_, '_>, When) -> Res<Out> + 'static,
    ) -> Res<Out> {
        self.wait_seeing(cx, ty, at, (until, None), speaks, go)
    }

    /// `wait`, of a term that goes by more than it waits for now.
    pub fn wait_seeing(
        &mut self,
        cx: Cx,
        ty: Val,
        at: Place,
        (until, sees): (Until, Option<Sees>),
        speaks: Speaks,
        go: impl FnOnce(&mut El<'_, '_>, When) -> Res<Out> + 'static,
    ) -> Res<Out> {
        let Some(on) = self.open_in(&until) else {
            return go(self, When::Ready);
        };
        let (b, out) = self.stand_in(cx, ty, at);
        let unread = self.reads() == Reads::Nothing;
        let text = (self.told.in_hand).filter(|_| self.ambient(cx).compared > 0);
        let go = Box::new(move |el: &mut El<'_, '_>, when| {
            let before = text.and_then(|e| Some((e, el.open_before_a_late_text(cx, e)?)));
            let out = go(el, when)?;
            before.map_or(Ok(()), |(e, it)| el.no_subject_has_left(cx, e, it))?;
            el.still_serves(b, out)?;
            Ok(Some(out))
        });
        let (later, outer) = self.later_on(cx, b, until, (speaks, unread), go);
        self.post_later(Later { sees, ..later }, on);
        self.w.asked = outer;
        self.waits_unread(cx, out)?;
        Ok(out)
    }

    /// The term that is to fill the blank, on whose account the posting now goes.
    fn later_on(
        &mut self,
        cx: Cx,
        stand_in: BlankId,
        until: Until,
        (speaks, unread): (Speaks, bool),
        go: Go,
    ) -> (Later, Account) {
        let (at, late, now) = (self.origin(stand_in).at, Late::Types, self.now);
        let asked = Account::new(Some(Site::new(cx, at, late)), false);
        let later = Later {
            stand_in,
            until,
            sees: None,
            speaks,
            mute: false,
            overdue: None,
            unread,
            now,
            go,
        };
        (later, replace(&mut self.w.asked, asked))
    }

    /// `go` is to fill the `Instance` blank `b` later. If a comparison solves `b` meanwhile, `go` compares what it finds with the solution.
    pub fn wait_to_fill(
        &mut self,
        cx: Cx,
        b: BlankId,
        (until, speaks): (Until, Speaks),
        go: impl FnOnce(&mut El<'_, '_>, When) -> Res<Option<Out>> + 'static,
    ) -> Res {
        let (later, outer) = self.later_on(cx, b, until, (speaks, false), Box::new(go));
        let done = self.go_on(later, When::Ready);
        self.w.asked = outer;
        done
    }

    fn post_later(&mut self, later: Later, on: On) {
        let (b, why) = (later.stand_in, Blocked::TypeNotKnown);
        let job = self.post(Work::Term(Box::new(later)), NO_RUN, &[on], why);
        self.origin_mut(b).by = By::Job(job);
    }

    fn go_on(&mut self, later: Later, when: When) -> Res {
        let open = self.open_in(&later.until);
        if let (Some(on), When::Ready) = (open, when) {
            self.post_later(
                Later {
                    mute: false,
                    ..later
                },
                on,
            );
            return Ok(());
        }
        if self.is_open(later.stand_in) && self.m.is_frozen(later.stand_in) {
            // (something older names it, which the choice may not decide)
            let (on, speaks) = (On::Blank(later.stand_in), Speaks::Never);
            self.post_later(Later { speaks, ..later }, on);
            return Ok(());
        }
        if let (None, Some(at)) = (open, later.overdue) {
            let it = CannotInfer::TermForTheKernelMentionsSomethingOpen {
                what: ForTheKernel::TypeInABranch,
                open: crate::told::meta(On::Blank(later.stand_in)),
                through: None,
            };
            return Err(it.at(at));
        }
        let when = if open.is_none() { When::Ready } else { when };
        let (cx, walks) = (self.site().cx, take(&mut self.w.walks));
        let (outside, now) = (self.w.checks.len() as u32, self.now);
        self.now = Now {
            outside,
            branch: None,
            ..later.now
        };
        self.check_begins();
        let w = &mut self.w;
        let (posted, resuming) = (replace(&mut w.asked.posted, NONE), w.resuming);
        if posted != NONE {
            w.resumed.push((posted, resuming));
            w.stands_for_it.push(later.stand_in);
            w.resuming = w.resumed.len() as u32 - 1;
        }
        let reads = if later.unread {
            Reads::Nothing
        } else {
            Reads::EachPart
        };
        let levels = self.mark().levels;
        // (the copies of a text in the branches of a face go on in the order of the branches)
        let split = self.first_branch(cx).is_some();
        let mut behind = if split {
            take(&mut self.w.woken_terms)
        } else {
            VecDeque::new()
        };
        let ended = self.now.ends != 0 && !self.lifts.unended.contains(&self.now.ends);
        let found = self.in_a_run(reads, |el| match ended {
            true => el.until_it_ends(|el| (later.go)(el, when)),
            false => (later.go)(el, when),
        });
        if split {
            behind.append(&mut self.w.woken_terms);
            self.w.woken_terms = behind;
        }
        (self.w.walks, self.w.resuming, self.now) = (walks, resuming, now);
        self.w.checks.truncate(outside as usize);
        if self.ambient(cx).copied != 0 {
            self.stay_in_their_copy(cx, levels);
        }
        let (Some(out), waits) = found? else {
            return Ok(());
        };
        if self.leads_to(out.tm, later.stand_in) {
            let at = self.origin(later.stand_in).at;
            return Err(CannotInfer::TypeDependsOnTheTermItself.at(at));
        }
        let out = self.valued(cx, out);
        match waits.filter(|_| !later.unread) {
            _ if !self.is_open(later.stand_in) => {}
            None => self.fill(later.stand_in, out),
            Some(run) => self.stands_until(later.stand_in, run, out),
        }
        Ok(())
    }
}
