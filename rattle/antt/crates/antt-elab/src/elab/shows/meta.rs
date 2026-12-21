// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blanks and level blanks that the core has told of: what each stands for, its closed type, its solution, and what waits for it.

pub(crate) use crate::elab::meta::*;
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use crate::values::lets::Lets;
use antt_terms::level::{Level, LevelParam};
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{DefId, Ix, LevelArgs, MetaId, Terms, Tm, TmId};

/// A level in surface spelling over the declaration's level parameter names ("0", "ℓ",
/// "(ℓ ⊔ (ℓ' + 1))"), from the kernel's normal form.
fn level_text(l: &Level, names: &[String]) -> String {
    let (n, ps) = l.summands();
    let mut parts: Vec<String> = ps
        .iter()
        .map(|(a, k)| {
            let nm = names
                .get(a.0 as usize)
                .cloned()
                .unwrap_or_else(|| format!("ℓ{}", a.0));
            if *k == 0 { nm } else { format!("({nm} + {k})") }
        })
        .collect();
    let top = ps.iter().map(|(_, k)| *k).max();
    if parts.is_empty() || top.is_some_and(|t| n > t) {
        parts.push(n.to_string());
    }
    if parts.len() == 1 {
        parts.pop().unwrap()
    } else {
        format!("({})", parts.join(" ⊔ "))
    }
}

/// A set of term nodes already visited, for walks of a term's GRAPH (hashed by the kernel's fixed,
/// cheap hasher: the keys are its own ids).
type NodeSet = Set<TmId>;

/// A visited-node set borrowed from [`MetaCxt::node_set`]: an ordinary [`NodeSet`] to its user
/// (`insert`, `contains`, `extend` through `Deref`), handed out empty and, when dropped, emptied
/// — keeping its table — and put back for the next walk, unless it grew past
/// [`POOLED_SET_MAX_CAPACITY`].
pub(crate) struct PooledNodeSet<'a> {
    set: Option<NodeSet>,
    pool: &'a std::cell::RefCell<Vec<NodeSet>>,
}

impl std::ops::Deref for PooledNodeSet<'_> {
    type Target = NodeSet;
    fn deref(&self) -> &NodeSet {
        self.set.as_ref().expect("present until dropped")
    }
}

impl std::ops::DerefMut for PooledNodeSet<'_> {
    fn deref_mut(&mut self) -> &mut NodeSet {
        self.set.as_mut().expect("present until dropped")
    }
}

/// A set grown past this many slots is not kept: clearing a hash set costs its capacity, not
/// its contents, so one big walk's set would tax every small walk after it, and the saving is
/// all in the first doublings anyway.
const POOLED_SET_MAX_CAPACITY: usize = 4096;

fn recycle(pool: &std::cell::RefCell<Vec<NodeSet>>, mut set: NodeSet) {
    if set.capacity() <= POOLED_SET_MAX_CAPACITY {
        set.clear();
        pool.borrow_mut().push(set);
    }
}

impl Drop for PooledNodeSet<'_> {
    fn drop(&mut self) {
        if let Some(set) = self.set.take() {
            recycle(self.pool, set);
        }
    }
}

use super::Cx;
use super::determined::How;
use super::unify::{Constraint, ConstraintState};
use crate::span::Span;

/// Why a constraint waits (spec §5.3 "refused/blocked, each with the reason"); printed by the
/// report at the horizon.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockReason {
    /// it meets a hole's placeholder, which is never solved: recorded for the goal's report and
    /// otherwise ignored (spec §5.2)
    Hole,
    /// the flexible side's spine is not distinct variables (after forcing)
    NotAPattern,
    /// a variable of the spine occurs twice; pruning is not attempted (step 5)
    NonLinear,
    /// a face of the metavariable's own cube does not determine its interior (principle 5)
    UnderFace(String),
    /// more is unfolded here than where the metavariable was made (inside an `unfold … in` that it was made outside of, spec
    /// §4.15): what holds here need not hold where it stands
    UnfoldedSince,
    /// the right-hand side mentions the metavariable being solved, under an elimination stuck on
    /// another unsolved metavariable (a rigid occurrence is a failure, not this)
    Occurs,
    /// the right-hand side mentions a variable outside the spine, under an elimination stuck on
    /// another unsolved metavariable (a rigid occurrence is a failure, not this)
    Scope,
    /// the right-hand side mentions a variable outside the spine, rigidly on the read-back term,
    /// but only beneath a position conversion does not read (a type there has one element up to η)
    /// or is not yet known to read (a type or a native call there waits on an unsolved metavariable),
    /// or in a cofibration whose truth does not depend on it: not a
    /// failure — a value may exist — and nothing to solve by (§5.3)
    ScopeUnread,
    /// likewise for an occurrence of the metavariable being solved
    OccursUnread,
    PruningTypeIllFormed,
    /// `⊔` over a level metavariable, an inequation, or an offset only a later solution can raise
    LevelNonUnitary,
    /// two flexible sides, neither solvable now
    FlexFlex,
    /// a side is, or the solution would reach through, a term that waits for its type
    /// ([`Origin::Guarded`]): re-run when that term is let through
    TermWaits,
    /// values compared at a type that is itself metavariable-headed (or cannot compute until a
    /// metavariable is solved), so no η rule applies yet
    TypeNotKnown,
    /// a side is an elimination or composition that cannot compute until a metavariable it is
    /// stuck on is solved — `out_s`/`vproj`/`cap`/`tcoe` of a metavariable-headed value, `coe`
    /// along a metavariable-headed line or of a metavariable-headed value at a data sort, a
    /// structural `hcom` at such a type or, at a data sort, with such a cap or tube — and the two
    /// sides are not equal as they stand (§5.9)
    StuckElimination,
    /// an elimination of the metavariable the unifier does not invert (an eliminator frame, unless
    /// `unify::invert` finds the solution forced; a proof application, a projection it could not η-split the metavariable for — one after an
    /// extension application, or at a type not yet a record), or a candidate whose boundary/type
    /// only the kernel could vouch for while it still mentions unsolved metavariables
    NotInvertible,
    /// it comes of a tactic's choice, which decides nothing outside the call
    Chosen,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MetaStatus {
    Unsolved {
        blocked: Vec<ConstraintId>,
    },
    Solved,
    /// made by a try of a check that was then dropped, and still open at that moment. No term, type,
    /// solution or constraint that is kept names it. Nothing solves it, and it does not count as open
    Dropped,
}

/// Where in its declaration's trees the elaborator stood when it made something ([`MetaCxt::now`]). A place does not say that of what a host built,
/// which stands wherever the host put it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MadeIn {
    /// the arena in hand, by its number ([`crate::ast::Ast::tree`])
    pub tree: u32,
    /// in the header of a `module _` round the declaration, whose telescope each declaration's task elaborates: as a context of its own,
    /// or, for a data or record declaration, as its leading parameters
    pub header: bool,
}

/// One metavariable (spec §5.1): it stands for a CLOSED term, abstracted over its
/// creation context (pruned for a definition or a hole), and occurs applied to those variables.
pub struct MetaEntry {
    ty_tm: TmId,
    /// the spine's length: Γ's bound (not `let`-defined) entries that were kept, plus one (the
    /// proof `*`) when created under a non-trivial branch
    pub arity: u32,
    /// how many of the spine's first entries are known to be Γ's first variables, each at its own level: past them
    /// an entry of Γ was left out, the entry is a proof `*`, or nothing was noted (a pruned metavariable: 0)
    pub leading: u32,
    /// what was assumed where it was made
    pub theory: Theory,
    pub origin: Origin,
    pub status: MetaStatus,
    /// the solution, closed ([`Self::solution`])
    solution: Option<TmId>,
    /// where in the source the comparison that solved it was made, when one was recorded
    /// ([`MetaCxt::note_solved_at`]): for a message that shows a placeholder's decided value
    pub solved_at: Option<Span>,
    /// where the elaborator stood when it was made; for one that was pruned or split off another, where that one was made
    pub made_in: MadeIn,
    /// of a blank's metavariable as [`MetaCxt::fresh`] makes it: [`MadeAt`]
    pub made_at: Option<Box<MadeAt>>,
}

impl MetaEntry {
    /// The closed type `Π Γ. A`, the source of truth for the telescope's binder sorts. It can be a small graph that unfolds to
    /// a huge tree: whatever walks it counts its steps or remembers the nodes that it has met.
    pub fn ty_tm(&self) -> TmId {
        self.ty_tm
    }

    /// The closed solution.
    pub fn solution(&self) -> Option<TmId> {
        self.solution
    }

    /// [`MetaEntry::leading`] and [`MadeAt::at`] once the telescope's entries `gone` are removed.
    pub(super) fn but_for(&self, gone: &[u32]) -> (u32, Vec<u32>) {
        let levels = (self.made_at.iter()).flat_map(|made| (0..).zip(made.at.iter().copied()));
        let levels = Vec::from_iter(levels.filter(|it| !gone.contains(&it.0)).map(|it| it.1));
        let leading = match gone.is_empty() {
            true => self.leading,
            false => (0..).zip(&levels).take_while(|(l, at)| l == *at).count() as u32,
        };
        (leading, levels)
    }
}

/// The type of what goes where a metavariable stands, as it is shown, and a sentence on the variables in it that the text there cannot write, if there are any
/// ([`MetaCxt::unsolved`]).
pub(super) type Slot = (crate::report::Shown, Option<String>);

/// The place at which a blank's metavariable was made: what the text there can write ([`Cx::reach`]), how many variables the context had, and which of them each entry of the
/// telescope is. If the blank stays unsolved, the lines that tell of it name the telescope's variables as the text at the blank does. A metavariable that
/// is pruned or split off such a one counts as made at the same place. For each entry that is kept here a closed type or the blank's term has a node in the term arena, so the arena's
/// limit bounds this list too.
pub struct MadeAt {
    pub(crate) reach: super::Reach,
    /// [`Cx::place_in_a_leaf`]
    pub(crate) written: Option<super::WrittenAt>,
    pub(crate) depth: u32,
    /// for each entry of the telescope: the level of the context's variable, or [`MadeAt::A_PROOF`]
    pub(crate) at: std::rc::Rc<[u32]>,
}

impl MadeAt {
    /// the entry is a proof `*`, which no term shows by a name
    pub(crate) const A_PROOF: u32 = u32::MAX;
}

/// Where an omitted level argument came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LevelOrigin {
    pub head: String,
    /// the item that `head` names, where it names one
    pub item: Option<HeadItem>,
    pub param: String,
    pub site: Span,
    /// for the universe level of a constituent of the type a type metavariable was refined to
    /// ([`Origin::Refined`]): that metavariable — the level is reported as a part of it, decided
    /// where it is (`head` then describes the constituent, `param` is unused)
    pub refined_from: Option<MetaId>,
    /// for a level of the type a CONSTRUCTOR stated for itself where no type was expected
    /// ([`Origin::ConType`]): that constructor — there is no level-argument list to write for it
    /// (a constructor takes none), so it is reported with the remedy of its other parts
    pub stated_by: Option<String>,
    /// for the level of the universe at which a hole stands for a type (spec §4.7): that hole. The level is decided where the hole is
    /// filled, and it is no obligation of its own (`head` and `param` are unused). Not for a level of a type that a hole was refined
    /// to: that is `refined_from`, which waits for a hole by the rule for every level
    pub of_the_hole: Option<MetaId>,
    /// the level is written as a blank, `_` (`head` is empty), or it is the universe level of a type that is written as a blank (`head` says
    /// so). There is no list of level arguments to write for it. `param` is unused
    pub written_as_a_blank: bool,
}

/// What [`MetaCxt::first_undetermined_in`] finds open in a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Undetermined {
    Meta(MetaId),
    Level(LevelParam),
}

/// A level metavariable for a legend ([`MetaCxt::level_meta_legend`]): its name as printed
/// (`?ℓN`), what it stands for ("the level argument {ℓ} of `f`"), and where it was introduced.
pub struct LevelLegend {
    pub name: String,
    pub whose: String,
    pub site: Span,
}

/// How a text printed as recorded names a level metavariable
/// ([`MetaCxt::level_names_as_solved`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LevelShown {
    /// its own `?ℓN`: it is unsolved, or solved to a compound level (`ℓ ⊔ ?ℓ2`, `?ℓ0 + 1`), whose
    /// text cannot be a name: the printer writes a name inside `name + n` and `a ⊔ name`
    Itself,
    /// the constant it was solved to
    Constant(u64),
    /// the one level parameter, or other level metavariable still open, it was solved to
    Other(LevelParam),
}

/// What belongs to a hole, each with the place of its hole: metavariables, and level metavariables by
/// their places in the list of those.
#[derive(Clone, Default)]
pub(super) struct OfHoles {
    pub(super) metas: Map<MetaId, Span>,
    pub(super) levels: Map<usize, Span>,
}

impl BlockReason {
    /// The report's name for it (spec §7.2 `stuck`).
    pub fn stuck(&self) -> crate::report::Stuck {
        use crate::report::Stuck;
        match self {
            BlockReason::Hole => Stuck::Hole,
            BlockReason::NotAPattern => Stuck::NonPatternSpine,
            BlockReason::NonLinear => Stuck::NonLinear,
            BlockReason::UnderFace(f) => Stuck::UnderFace(f.clone()),
            BlockReason::UnfoldedSince => Stuck::UnfoldedSince,
            BlockReason::Occurs => Stuck::Occurs,
            BlockReason::Scope => Stuck::Scope,
            BlockReason::ScopeUnread => Stuck::ScopeUnread,
            BlockReason::OccursUnread => Stuck::OccursUnread,
            BlockReason::PruningTypeIllFormed => Stuck::PruneIllTyped,
            BlockReason::LevelNonUnitary => Stuck::LevelNonUnitary,
            BlockReason::FlexFlex => Stuck::FlexFlex,
            BlockReason::TermWaits => Stuck::TermWaits,
            BlockReason::TypeNotKnown => Stuck::TypeNotKnown,
            BlockReason::StuckElimination => Stuck::StuckElimination,
            BlockReason::NotInvertible => Stuck::NotInvertible,
            BlockReason::Chosen => Stuck::Deferred,
        }
    }
}

/// One term that waits for its type, or did ([`Origin::Guarded`]), for the note that says what its
/// metavariable stands for ([`MetaCxt::stand_ins`]).
pub struct StandIn {
    pub id: MetaId,
    pub span: Span,
    pub text: String,
    pub state: StandInState,
}

/// How a term that was set aside stands when its declaration's elaboration ends.
pub enum StandInState {
    /// It waits. `root`: a blank, an implicit argument or a hole that it waits for, directly or
    /// through `through` other terms that wait. That is what the user can act on.
    Waits { root: MetaId, through: u32 },
    /// It waits for universe levels alone.
    WaitsForLevels,
    /// It waits, and nothing that it waits for can be named: the elaboration ended before its
    /// comparisons were run again; or it waits only for terms that wait for one another.
    Left,
    /// A comparison that it waited for has failed: it is never let through.
    Failed,
    /// Every comparison has held, and the metavariable is solved by the term.
    LetThrough,
}

/// What is left of one `check`'s comparisons.
#[derive(Default)]
struct Waits {
    /// every constraint that was posted with this run's number, re-run since or not
    posted: Vec<ConstraintId>,
    /// one of them has failed: the term is never let through
    failed: bool,
    /// the metavariables that stand for terms that wait for this run's comparisons ([`Origin::Guarded`]), each with its term closed
    /// over its context; all are solved when the last comparison holds
    stands: Vec<(MetaId, TmId)>,
}

/// More level metavariables than a declaration can have: each takes tens of bytes, so this many would take over a hundred gigabytes. A level
/// metavariable is a level parameter past the declaration's own. The elaborator asks the kernel for judgments on terms that mention
/// them, so its kernel contexts have spare level parameters in scope past the declaration's own,
/// or those judgments would fail the level-scope check. An admitted term mentions none: zonking
/// substitutes them, and admission checks against the declaration's own count.
pub const LEVEL_METAS_MOST: u32 = 1 << 31;

/// The name by which a text can write an entry of a context, if any, and that name's binder.
pub(crate) type Writable = Option<(antt_terms::syntax::Name, crate::ast::BinderId)>;

/// The per-declaration metavariable context. `MetaId(i)` is `entries[i]`; a level
/// metavariable is a level PARAMETER past the declaration's own (`LevelParam(n + k)` is
/// `levels[k]`), so the kernel evaluates and compares it as a rigid atom with no change and
/// zonking substitutes it.
pub struct MetaCxt {
    entries: Vec<MetaEntry>,
    /// the holes of the text of the top-level group, in the order of their places ([`Self::numbering_after`])
    holes: HolesOfTheText,
    /// by which numbers the entries are shown: kept up as they are made ([`Self::number_the_last`])
    numbers: antt_text::print::MetaNumbers,
    /// where the elaborator stands: it says so as it goes ([`super::Elab::in_arena`], [`super::Elab::back_to`];
    /// a `mutual` block's task, between its members)
    pub(crate) now: MadeIn,
    /// For a term that [`Self::holds_any_metavariable`] has been asked about, its answer.
    any_metavariable_held: std::cell::RefCell<Map<TmId, bool>>,
    /// where the comparisons not known to hold are left when this context is dropped; `None` when nobody asked
    still_waiting: Option<StillWaiting>,
    /// what would fit is to be told
    pub(crate) tells_what_fits: bool,
    /// the entry for what the core could not hand over
    pub(super) left_out: Option<MetaId>,
    /// the entries that are definitions made in the task ([`Origin::is_definition`]), in the order in which they were made: what a fresh
    /// metavariable's telescope keeps folded ([`Self::fresh`])
    defined_order: Vec<MetaId>,
    /// how many metavariables are [`MetaStatus::Dropped`]
    dropped: usize,
    pub constraints: Vec<Constraint>,
    /// how many `check`s have been entered
    checks: u32,
    /// per `check` whose comparisons left something waiting: what waits ([`Waits`])
    waits: Map<Guard, Waits>,
    /// the places of the clauses, and of the cases of local forms, whose bodies have been read in a sketch ([`Self::a_clause_is_read`])
    clauses_read: Vec<Span>,
    /// Where [`Self::first_undetermined_in`] meets the metavariable `?g` of a term that waits, it
    /// answers with the blank or hole that the term waits for. It puts `?g` here, because `?g` is
    /// what the text in question SHOWS, and a sentence about that text must name what its
    /// reader sees (`Elab::finish_nf_jobs`, which clears this before it asks).
    pub came_through: std::cell::Cell<Option<MetaId>>,
    /// how many constraints have been posted or re-blocked in place ([`MetaCxt::stamp`])
    posts: u64,
    /// the declaration's own level parameters
    decl_levels: u32,
    /// per level metavariable: its origin, its solution once found, the constraints waiting on it
    levels: Vec<(LevelOrigin, Option<Level>, Vec<ConstraintId>)>,
    /// by the place of a head, the level arguments that it leaves out
    pub(super) level_lists: Map<Span, Vec<Level>>,
    /// by the place of a constructor that has left a parameter of a block open, the name of its type, and its own if it is written by its whole path
    pub(super) of_a_block: Map<Span, (String, Option<String>)>,
    /// the places of constructors that stand as functions at an open type
    pub(super) as_a_function: Set<Span>,
    /// visited-node sets for the term-graph walks below and the unifier's `mentions` scans,
    /// kept between walks instead of made and grown anew for each ([`MetaCxt::node_set`]): a
    /// declaration runs thousands of such walks, and growing a fresh hash set through its first
    /// doublings was half of what they cost (13 M insertions on a math library,
    /// half their instructions in regrowth). A small stack, because walks nest (a scan
    /// reads a metavariable's type facts, which walks that type); a set one large walk grew past
    /// `POOLED_SET_MAX_CAPACITY` is dropped rather than kept, since clearing costs capacity.
    /// Scratch space only: a set leaves and returns empty, so nothing a walk answers depends on
    /// it
    node_sets: std::cell::RefCell<Vec<NodeSet>>,
    /// how many level metavariables are solved: the "generation" a substituted term is valid
    /// for (level solutions are never retracted, so substitution at an equal count is the same
    /// function)
    levels_solved: u32,
    /// the written placeholders (`_`) a comparison has solved, in the order solved: while there
    /// is none, no message looks for one ([`Self::decided_placeholders_in`])
    placeholders_decided: Vec<MetaId>,
    /// the metavariables solved so far in the order they were solved, and the level
    /// metavariables likewise.
    /// They hold EVERY solution ever made and are never trimmed: [`Self::unsolved_count`] reads
    /// their lengths, and a wrong count can move a verdict. That each holds
    /// what is solved, once, and nothing else is asserted where the context ends ([`Self::assert_the_logs_are_in_step`]).
    solved_order: Vec<MetaId>,
    levels_solved_order: Vec<LevelParam>,
    /// the level metavariables' printed names `?ℓk`, made once each (`level_names` is asked for at
    /// every kernel question and formatted every name anew)
    level_meta_names: std::cell::RefCell<Vec<std::sync::Arc<str>>>,
    /// where the thread's stack ends ([`Self::probe_stack`])
    pub(super) stack: antt_terms::StackBudget,
    /// the definitions for which a native extension answers at literals
    native_ops: Vec<DefId>,
    /// the proof fields of the data types that carry literals
    proof_fields: Vec<(antt_terms::syntax::DataId, u32, u32)>,
}

/// Panics unless `log` names each index at which `solved` is true once, and no other index. `name` writes an index as messages do.
fn assert_in_step(
    what: &str,
    name: impl Fn(usize) -> String,
    solved: impl ExactSizeIterator<Item = bool>,
    log: impl Iterator<Item = usize>,
) {
    let mut logged = vec![0_u32; solved.len()];
    log.for_each(|k| logged[k] += 1);
    for (k, (solved, logged)) in solved.zip(logged).enumerate() {
        assert!(
            logged == u32::from(solved),
            "the log of solved {what} is out of step with them: {} is {}, and the log names it {logged} time(s)",
            name(k),
            if solved { "solved" } else { "open" }
        );
    }
}

impl Drop for MetaCxt {
    /// Where the context ends in the ordinary way, asserts that the logs of solutions are in step with the
    /// metavariables.
    fn drop(&mut self) {
        if !std::thread::panicking() {
            self.assert_the_logs_are_in_step();
        }
    }
}

impl MetaCxt {
    /// `holes`: the holes of the text of the top-level group that this task elaborates a part of. They have the first numbers in what is shown, and every other metavariable a
    /// number past theirs (`antt_text::print::MetaNumbers`).
    pub(crate) fn numbering_after(mut self, holes: HolesOfTheText) -> Self {
        assert!(
            self.entries.is_empty(),
            "the numbering is told before any metavariable is made"
        );
        self.numbers = antt_text::print::MetaNumbers::over(holes.len() as u32);
        self.holes = holes;
        self
    }

    /// The number of the hole at `span` of the text, which is its goal's; `None`: the text has no hole there.
    pub(crate) fn number_of_the_hole_at(&self, span: Span) -> Option<u32> {
        (self.holes)
            .binary_search_by_key(&(span.start, span.end), |(at, _)| (at.start, at.end))
            .ok()
            .map(|rank| rank as u32)
    }

    pub(super) fn has_a_hole_within(&self, span: Span) -> bool {
        let first = (self.holes).partition_point(|(at, _)| at.start < span.start);
        self.holes
            .get(first)
            .is_some_and(|(at, _)| span.covers(*at))
    }

    /// An entry has just been made. If it stands for a hole of the text, that is noted.
    fn number_the_last(&mut self) {
        let m = self.entries.len() as u32 - 1;
        if let Origin::Hole { span } = self.entries[m as usize].origin
            && let Some(number) = self.number_of_the_hole_at(span)
        {
            self.numbers.stands_for_a_hole(m, number);
        }
    }

    /// `m`, if it is the last that was made, stands for what `twin` stands for, and is shown as that.
    pub(super) fn is_shown_as(&self, m: MetaId, twin: MetaId) {
        if m.0 as usize + 1 == self.entries.len() && !self.is_hole(m) {
            self.numbers.stands_for_a_hole(m.0, self.number(twin));
        }
    }

    /// By which numbers the metavariables are shown. What is handed out goes on learning of the holes that this task comes to.
    pub(crate) fn numbers(&self) -> antt_text::print::MetaNumbers {
        self.numbers.clone()
    }

    /// `m` as it is shown: `?3`.
    pub(crate) fn shown(&self, m: MetaId) -> String {
        self.numbers.shown(m.0)
    }

    /// The number under which `m` is shown.
    pub(crate) fn number(&self, m: MetaId) -> u32 {
        self.numbers.of(m.0)
    }

    /// `stack`: the calling thread's budget. Panics if it was measured on another thread. A term too deep
    /// for it is refused by unwinding, which only a kernel task's boundary catches, so make the context
    /// inside a task.
    pub fn new(decl_levels: u32, stack: antt_terms::StackBudget) -> Self {
        stack.check_thread();
        MetaCxt {
            entries: Vec::new(),
            holes: Default::default(),
            numbers: Default::default(),
            now: MadeIn::default(),
            any_metavariable_held: Default::default(),
            defined_order: Vec::new(),
            dropped: 0,
            constraints: Vec::new(),
            checks: 0,
            waits: Map::default(),
            clauses_read: Vec::new(),
            came_through: std::cell::Cell::new(None),
            posts: 0,
            decl_levels,
            levels: Vec::new(),
            still_waiting: None,
            tells_what_fits: false,
            level_lists: Map::default(),
            of_a_block: Map::default(),
            as_a_function: Set::default(),
            left_out: None,
            node_sets: std::cell::RefCell::new(Vec::new()),
            levels_solved: 0,
            placeholders_decided: Vec::new(),
            solved_order: Vec::new(),
            levels_solved_order: Vec::new(),
            level_meta_names: std::cell::RefCell::new(Vec::new()),
            stack,
            native_ops: Vec::new(),
            proof_fields: Vec::new(),
        }
    }

    /// …of an elaborator that begins in the arena of this number ([`MetaCxt::now`]).
    pub(crate) fn standing_in(mut self, tree: u32) -> Self {
        self.now.tree = tree;
        self
    }

    /// Says which definitions are native operations, and which fields
    /// proof fields. Without this call: none.
    pub(crate) fn with_native_ops(mut self, (ops, proof_fields): super::seen::OfNatives) -> Self {
        (self.native_ops, self.proof_fields) = (ops, proof_fields);
        self
    }

    /// The native operations and the proof fields.
    pub(crate) fn natives(&self) -> super::Natives<'_> {
        super::Natives {
            ops: &self.native_ops,
            proof_fields: &self.proof_fields,
        }
    }

    /// For a recursion over a term where no store is in hand: below the budget's floor the task is
    /// refused at the stack limit, as by `Tables::probe_stack`, but with no step or byte figure. A term
    /// read back from a computed spine can be deeper than anything evaluated or elaborated to make it.
    #[inline(always)]
    pub(crate) fn probe_stack(&self) {
        if self.stack.exhausted() {
            stack_exhausted(self.stack);
        }
    }

    /// Adds `terms` to what [`WhatWaits::fits`] holds of the blank `m`. It is called at each horizon, so a list may hold a term twice.
    pub(crate) fn it_fits(&self, m: MetaId, terms: Vec<String>) {
        let mut fits = self.still_waiting.as_ref().map(|s| s.fits.borrow_mut());
        if let Some(Some(fits)) = fits.as_deref_mut() {
            let origin = &self.entry(m).origin;
            match fits.iter_mut().find(|fit| fit.2 == m) {
                Some(fit) => fit.3.extend(terms),
                None => fits.push((origin.site(), origin.describe(), m, terms)),
            }
        }
    }

    /// Whether `m` is solved, and by nothing that is open.
    pub(super) fn is_solved_outright(&self, ts: &Terms, m: MetaId) -> bool {
        let mut open = Vec::new();
        self.open_in(ts, ts.add(Tm::Meta(m)), &mut open, &mut Vec::new());
        open.is_empty()
    }

    /// An empty visited-node set for one walk of a term graph, from the scratch stack
    /// (`node_sets`): returned to it, emptied but keeping its room, when the guard drops. Walks
    /// may nest; each gets its own.
    pub(crate) fn node_set(&self) -> PooledNodeSet<'_> {
        let set = self.node_sets.borrow_mut().pop().unwrap_or_default();
        debug_assert!(set.is_empty(), "a pooled node set comes back empty");
        PooledNodeSet {
            set: Some(set),
            pool: &self.node_sets,
        }
    }

    /// Whether a metavariable or a level metavariable stands anywhere in `t`, solved or not. The answer is kept for the task: a node never
    /// changes under its id, and no term holds a level metavariable's number before that level metavariable is made.
    pub(crate) fn holds_any_metavariable(&self, ts: &Terms, t: TmId) -> bool {
        if let Some(&held) = self.any_metavariable_held.borrow().get(&t) {
            debug_assert_eq!(
                held,
                self.any_metavariable_stands_in(ts, t),
                "a fault in antt: MetaCxt::holds_any_metavariable kept an answer for {t:?}, and a fresh walk says otherwise: a node changed under \
                 its id, or a term held a level metavariable's number before it was made. Please report this message to antt's maintainers."
            );
            return held;
        }
        let held = self.any_metavariable_stands_in(ts, t);
        self.any_metavariable_held.borrow_mut().insert(t, held);
        held
    }

    /// [`Self::holds_any_metavariable`], by a walk of `t`'s graph.
    fn any_metavariable_stands_in(&self, ts: &Terms, t: TmId) -> bool {
        let level = |l: Level| l.summands().1.iter().any(|&(p, _)| self.is_level_meta(p));
        let (mut stack, mut seen) = (vec![t], self.node_set());
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let here = match ts.get(t) {
                Tm::Meta(_) => true,
                Tm::Type(l) => level(ts.get_level(l)),
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => (0..ls.len()).any(|i| level(ts.level_arg(ls, i))),
                _ => false,
            };
            if here {
                return true;
            }
            ts.each_child(t, &mut |c| stack.push(c));
        }
        false
    }

    pub fn entry(&self, m: MetaId) -> &MetaEntry {
        let m = self.left_out.filter(|_| m == LEFT_OUT).unwrap_or(m);
        &self.entries[m.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_solved(&self, m: MetaId) -> bool {
        matches!(self.entry(m).status, MetaStatus::Solved)
    }

    /// Whether `m` may still be solved: it is neither solved nor dropped. A loop over ALL the metavariables that looks for the open ones
    /// asks this, not `!is_solved`, which is true of a dropped one too.
    pub fn is_open(&self, m: MetaId) -> bool {
        matches!(self.entry(m).status, MetaStatus::Unsolved { .. })
    }

    /// Record that the comparison made at `site` solved `m` (a second call for `m` changes nothing).
    pub fn note_solved_at(&mut self, m: MetaId, site: Span) {
        let e = &mut self.entries[m.0 as usize];
        if e.solved_at.is_none() {
            e.solved_at = Some(site);
            if matches!(e.origin, Origin::Placeholder { .. }) {
                self.placeholders_decided.push(m);
            }
        }
    }

    /// The written placeholders a comparison has solved so far: what a
    /// read-back keeps folded so that [`Self::decided_placeholders_in`] finds them.
    pub fn decided_placeholders(&self) -> &[MetaId] {
        &self.placeholders_decided
    }

    /// Appends to `found`, skipping any already in it, each of [`Self::decided_placeholders`]
    /// that `t` names, in the term's child order, and then those that their solutions name in
    /// turn (`c := d` at one place, `d := suc zero` at another: both sites explain the value).
    /// `t` is a read-back that kept these, alone among solved metavariables, as metavariables.
    pub fn decided_placeholders_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>) {
        let mut seen = self.node_set();
        let mut next = found.len();
        let mut todo = vec![t];
        loop {
            while let Some(t) = todo.pop() {
                if !seen.insert(t) {
                    continue;
                }
                // (exactly the members of `placeholders_decided`, read off the entry)
                if let Tm::Meta(m) = ts.get(t)
                    && matches!(self.entry(m).origin, Origin::Placeholder { .. })
                    && self.entry(m).solved_at.is_some()
                    && !found.contains(&m)
                {
                    found.push(m);
                }
                let mut kids = Vec::new();
                ts.each_child(t, &mut |c| kids.push(c));
                todo.extend(kids.into_iter().rev());
            }
            // (a solution was recorded before any later placeholder was solved, so it still names
            // those as metavariables)
            let Some(&m) = found.get(next) else { break };
            next += 1;
            todo.extend(self.entry(m).solution());
        }
    }

    /// `m`, whose origin says so ([`Origin::is_definition`]), is noted as a definition made in the task.
    fn is_a_definition_from_now(&mut self, m: MetaId) {
        self.defined_order.push(m);
    }

    /// Spec §5.2: a fresh `?m : Π Δ. A` in `cx`, where the telescope Δ is the context's BOUND
    /// entries (not its `let`s) interleaved with the branch's hypotheses as proof binders,
    /// returning `m` and the TERM `?m x̄` applied to Δ's variables (and proofs) in order.
    pub fn fresh(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Val,
        origin: Origin,
    ) -> (MetaId, TmId) {
        let blank = matches!(
            origin,
            Origin::Placeholder { .. } | Origin::Implicit { .. } | Origin::Field { .. }
        );
        let (ts, mut closed) = (st.ts, close_over(cx, st, ty, &self.defined_order));
        if let Some(kept) = (cx.but_left_behind()).and_then(|seed| closed.kept(ts, &seed, &[])) {
            closed = closed.only(ts, &kept);
        }
        let m = self.push_closed(cx, st, &closed, origin);
        let (applied, at): (_, std::rc::Rc<[u32]>) =
            (closed.applied(ts, m), closed.levels().into());
        if blank {
            self.entries[m.0 as usize].made_at = Some(Box::new(MadeAt {
                reach: cx.reach(),
                written: cx.place_in_a_leaf(),
                depth: cx.lvl().0,
                at,
            }));
        }
        (m, applied)
    }

    /// Enters what was closed over `cx`, as a metavariable solved on the spot. Returns the metavariable and how to
    /// re-apply it to its telescope from any context extending `cx` ([`Spine`]).
    pub fn define_closed(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        definition: ClosedDefinition,
        origin: Origin,
    ) -> Lifted {
        debug_assert!(origin.is_definition());
        let ClosedDefinition { closed, body } = definition;
        let m = self.push_closed(cx, st, &closed, origin);
        self.is_a_definition_from_now(m);
        self.solve(st, m, body);
        Lifted {
            meta: m,
            spine: Spine(closed.at),
        }
    }

    /// How many metavariables and level metavariables have been solved.
    pub(super) fn solved_so_far(&self) -> usize {
        self.solved_order.len() + self.levels_solved_order.len()
    }

    /// Whether anything is unsolved, holes among it.
    pub fn anything_open(&self) -> bool {
        self.unsolved_count() > 0
    }

    /// The entry for a metavariable of closed type `closed.ty_tm`, unsolved.
    fn push_closed(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        closed: &Closed,
        origin: Origin,
    ) -> MetaId {
        let m = MetaId(self.entries.len() as u32);
        let its_own = |(l, at): &(u32, &SpineAt)| **at == SpineAt::Var(*l);
        st.declare(m, closed.ty_tm);
        self.entries.push(MetaEntry {
            ty_tm: closed.ty_tm,
            arity: closed.arity as u32,
            leading: (0..).zip(&closed.at).take_while(its_own).count() as u32,
            theory: cx.k.theory().clone(),
            origin,
            status: MetaStatus::Unsolved {
                blocked: Vec::new(),
            },
            solution: None,
            solved_at: None,
            made_in: self.now,
            made_at: None,
        });
        self.number_the_last();
        m
    }

    /// A hole. `seed`: the levels that its telescope keeps, beside what its type or `boundary` names.
    pub fn hole(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (ty, boundary): (Val, &[Val]),
        span: Span,
        seed: &[bool],
    ) -> TmId {
        let (ts, mut closed) = (st.ts, close_over(cx, st, ty, &self.defined_order));
        let named = boundary
            .iter()
            .map(|&v| close_over(cx, st, v, &self.defined_order).codomain(ts));
        if let Some(kept) = closed.kept(ts, seed, &Vec::from_iter(named)) {
            closed = closed.only(ts, &kept);
        }
        let m = self.push_closed(cx, st, &closed, Origin::Hole { span });
        closed.applied(ts, m)
    }

    /// `solution`: a closed term, a λ for each entry of the telescope.
    pub fn solve(&mut self, st: &mut Reader<'_, '_>, m: MetaId, solution: TmId) {
        st.solve(m, solution);
        let e = &mut self.entries[m.0 as usize];
        self.dropped -= usize::from(matches!(e.status, MetaStatus::Dropped));
        e.status = MetaStatus::Solved;
        if e.solution.replace(solution).is_none() {
            self.solved_order.push(m);
        }
    }

    /// The metavariable that `e` was pruned or split off, through however many steps; `e` itself, if it was made for a place of its own.
    pub(crate) fn root_of<'s>(&'s self, mut e: &'s MetaEntry) -> &'s MetaEntry {
        while let Origin::Pruned { from, .. }
        | Origin::Refined { from, .. }
        | Origin::Projected { from, .. } = &e.origin
        {
            e = self.entry(*from);
        }
        e
    }

    // ---- terms that wait for their types (spec §5.3) ----

    /// A run of its own that is no `check` of a written term: one `fit`'s comparison of two types, or a composition's agreement
    /// comparisons.
    pub fn new_check(&mut self) -> Guard {
        self.checks += 1;
        Guard(self.checks)
    }

    // ---- constraints ----

    /// Stamps `c`, lists it for the `check` whose term waits for it, and adds it to the list of constraints.
    pub fn push_constraint(&mut self, mut c: Constraint) -> ConstraintId {
        let id =
            ConstraintId(u32::try_from(self.constraints.len()).expect("constraint count fits u32"));
        c.posted = self.stamp();
        if let Some(g) = c.guard {
            self.waits.entry(g).or_default().posted.push(id);
        }
        self.constraints.push(c);
        id
    }

    /// The next count of constraints posted or re-blocked ([`Constraint::posted`]).
    pub fn stamp(&mut self) -> u64 {
        self.posts += 1;
        self.posts
    }

    /// `cs` in the order they were posted or last re-blocked.
    fn in_posting_order(&self, mut cs: Vec<ConstraintId>) -> Vec<ConstraintId> {
        cs.sort_by_key(|c| self.constraints[c.0 as usize].posted);
        cs
    }

    pub fn constraint(&self, c: ConstraintId) -> &Constraint {
        &self.constraints[c.0 as usize]
    }

    /// Store a postponed constraint and register it with every metavariable and level
    /// metavariable it waits on (`push_constraint` + `block_newest` + `block_levels_newest`).
    pub fn postpone(
        &mut self,
        c: Constraint,
        on: &[MetaId],
        on_levels: &[LevelParam],
    ) -> ConstraintId {
        let id = self.push_constraint(c);
        self.block_newest(id, on);
        self.block_levels_newest(id, on_levels);
        id
    }

    /// Whether a level metavariable of the declaration is unsolved. While none is, no level equation waits: one waits only for such a
    /// metavariable. It walks nothing.
    pub fn a_level_is_open(&self) -> bool {
        self.levels.len() > self.levels_solved_order.len()
    }

    /// Whether no metavariable or level metavariable is unsolved, holes included. It walks nothing.
    pub(super) fn all_is_solved(&self) -> bool {
        self.unsolved_count() == 0
    }

    /// How many metavariables and level metavariables are unsolved (holes included). It walks
    /// nothing.
    fn unsolved_count(&self) -> usize {
        // (every solution is logged once, where it is made: `solve`, `solve_level`)
        let open = self.entries.len() - self.solved_order.len() - self.dropped;
        let open_levels = self.levels.len() - self.levels_solved_order.len();
        open + open_levels
    }

    /// Each log holds what is solved, once, and nothing else: what [`Self::unsolved_count`] rests on. Run once, where the
    /// context ends, in every build. No solution is taken back and neither a log nor a list is ever cut, so a
    /// breach at any moment before still shows here. (A check at each asking would take time by the square of the metavariables, which no step counts.)
    fn assert_the_logs_are_in_step(&self) {
        let solved = |e: &MetaEntry| matches!(e.status, MetaStatus::Solved);
        assert_in_step(
            "metavariables",
            |k| format!("?{k}"),
            self.entries.iter().map(solved),
            self.solved_order.iter().map(|m| m.0 as usize),
        );
        assert_in_step(
            "level metavariables",
            |k| format!("?ℓ{}", k as u32 + self.decl_levels),
            self.levels.iter().map(|(_, s, _)| s.is_some()),
            (self.levels_solved_order.iter()).map(|p| (p.0 - self.decl_levels) as usize),
        );
    }

    pub fn is_hole(&self, m: MetaId) -> bool {
        matches!(self.entry(m).origin, Origin::Hole { .. })
    }

    /// What no comparison solves or narrows, because it is given from elsewhere: a term that waits for its type
    /// ([`Origin::Guarded`]).
    pub fn is_awaited(&self, m: MetaId) -> bool {
        matches!(self.entry(m).origin, Origin::Guarded { .. })
    }

    /// Whether `m` stands for a term that waits for its type ([`Origin::Guarded`]), solved or not.
    pub fn waits_for_its_type(&self, m: MetaId) -> bool {
        matches!(self.entry(m).origin, Origin::Guarded { .. })
    }

    /// Every term of this declaration that waits for its type, and with `let_through_too` those that
    /// did and have been let through, in the order in which they were set aside. No step is
    /// counted: it goes twice through the declaration's metavariables, and at most twice through
    /// the constraints that were posted for terms which still wait.
    pub fn stand_ins(&self, let_through_too: bool) -> Vec<StandIn> {
        let roots = self.roots_of_what_waits();
        let mut out = Vec::new();
        for (i, e) in self.entries.iter().enumerate() {
            let Origin::Guarded { span, text, .. } = &e.origin else {
                continue;
            };
            let id = MetaId(i as u32);
            if matches!(e.status, MetaStatus::Dropped) {
                continue;
            }
            let state = if self.is_solved(id) {
                if !let_through_too {
                    continue;
                }
                StandInState::LetThrough
            } else if matches!(&e.origin, Origin::Guarded { run, .. } if self.waits.get(run).is_some_and(|w| w.failed))
            {
                StandInState::Failed
            } else if let Some(&(root, through)) = roots.get(&id) {
                StandInState::Waits { root, through }
            } else if (self.still_waited_for_by(id))
                .any(|(_, ls)| ls.iter().any(|p| self.level_solution(*p).is_none()))
            {
                StandInState::WaitsForLevels
            } else {
                StandInState::Left
            };
            out.push(StandIn {
                id,
                span: *span,
                text: text.clone(),
                state,
            });
        }
        out
    }

    /// For each unsolved term that waits: a blank, else a hole, that it waits for, itself or through
    /// other terms that wait, and through how few of those. Worked out BACKWARD from the blanks and
    /// holes, breadth first: a term that waits for one directly has it at no remove; then whatever
    /// waits for a term that has its answer takes the same, one further. So each "waits for" is
    /// gone along once, however long the chain; a ring of terms that wait for one another does no
    /// harm; and one that is in no answer waits for nothing that can be named.
    fn roots_of_what_waits(&self) -> Map<MetaId, (MetaId, u32)> {
        let mut roots: Map<MetaId, (MetaId, u32)> = Map::default();
        let mut waited_for_by: Map<MetaId, Vec<MetaId>> = Map::default();
        let mut next = std::collections::VecDeque::new();
        for (i, e) in self.entries.iter().enumerate() {
            let g = MetaId(i as u32);
            if !matches!(e.origin, Origin::Guarded { .. }) || !self.is_open(g) {
                continue;
            }
            let (mut blank, mut hole) = (None, None);
            for (on, _) in self.still_waited_for_by(g) {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                    if self.waits_for_its_type(b) {
                        waited_for_by.entry(b).or_default().push(g);
                    } else if self.is_hole(b) {
                        hole.get_or_insert(b);
                    } else {
                        blank.get_or_insert(b);
                    }
                }
            }
            if let Some(root) = blank.or(hole) {
                roots.insert(g, (root, 0));
                next.push_back(g);
            }
        }
        while let Some(g) = next.pop_front() {
            let (root, through) = *roots.get(&g).expect("it was given one when it was queued");
            for &h in waited_for_by.get(&g).map_or(&[][..], Vec::as_slice) {
                if !roots.contains_key(&h) {
                    roots.insert(h, (root, through + 1));
                    next.push_back(h);
                }
            }
        }
        roots
    }

    /// The unsolved metavariables and holes that the term behind `m` waits for ([`Origin::Guarded`]),
    /// through other such terms, in the order met. Empty if `m` stands for no term, or is solved.
    pub fn waits_on(&self, m: MetaId) -> Vec<MetaId> {
        let (mut found, mut todo) = (Vec::new(), vec![m]);
        let mut seen: Set<MetaId> = Set::default();
        while let Some(g) = todo.pop() {
            if self.is_solved(g) || !seen.insert(g) {
                continue;
            }
            for (on, _) in self.still_waited_for_by(g) {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                    if self.waits_for_its_type(b) {
                        todo.push(b);
                    } else if seen.insert(b) {
                        found.push(b);
                    }
                }
            }
        }
        found
    }

    /// What each constraint that the term behind `g` still waits for is blocked on: metavariables,
    /// level metavariables. Nothing if `g` stands for no term. (Read off the run's own list: to go
    /// through the declaration's constraints for each stand-in made the horizon's listing cubic
    /// in a chain of them.)
    fn still_waited_for_by(
        &self,
        g: MetaId,
    ) -> impl Iterator<Item = (&Vec<MetaId>, &Vec<LevelParam>)> {
        let posted = match self.entry(g).origin {
            Origin::Guarded { run, .. } => self.waits.get(&run).map(|w| w.posted.as_slice()),
            _ => None,
        };
        (posted.unwrap_or_default().iter()).filter_map(|id| {
            match &self.constraints[id.0 as usize].state {
                ConstraintState::Blocked { on, on_levels, .. } => Some((on, on_levels)),
                ConstraintState::Failed => None,
            }
        })
    }

    /// The declaration's level names, each as it is written ([`crate::names::written`]), followed by
    /// its level metavariables' (`?ℓk`), for printing (each `?ℓk` made once and shared from then on).
    pub fn level_names(&self, decl: &[String]) -> Vec<std::sync::Arc<str>> {
        let mut made = self.level_meta_names.borrow_mut();
        for k in made.len()..self.levels.len() {
            made.push(std::sync::Arc::from(format!("?ℓ{k}").as_str()));
        }
        decl.iter()
            .map(|s| std::sync::Arc::from(&*crate::names::written(s)))
            .chain(made[..self.levels.len()].iter().cloned())
            .collect()
    }

    /// [`Self::level_names`] for a text printed AS RECORDED, its levels not substituted: a level
    /// metavariable solved since to a constant, a level parameter or another open level
    /// metavariable gets that as its name; one solved to a compound level keeps its own
    /// ([`Self::level_shown`]). Builds a new table on each call, so use it for messages only.
    pub fn level_names_as_solved(&self, decl: &[String]) -> Vec<std::sync::Arc<str>> {
        debug_assert_eq!(decl.len(), self.decl_levels as usize);
        let mut names = self.level_names(decl);
        for k in 0..self.levels.len() {
            let own = decl.len() + k;
            match self.level_shown(LevelParam(own as u32)) {
                LevelShown::Itself => {}
                LevelShown::Constant(c) => {
                    names[own] = std::sync::Arc::from(c.to_string().as_str())
                }
                LevelShown::Other(q) => {
                    if let Some(other) = names.get(q.0 as usize).cloned() {
                        names[own] = other;
                    }
                }
            }
        }
        names
    }

    /// What the level metavariable `p` is printed as by [`Self::level_names_as_solved`].
    pub fn level_shown(&self, p: LevelParam) -> LevelShown {
        if !self.is_level_meta(p) || self.level_solution(p).is_none() {
            return LevelShown::Itself;
        }
        match self.zonk_level(&Level::param(p, 0)).summands() {
            (c, []) => LevelShown::Constant(c),
            (0, [(q, 0)]) => LevelShown::Other(*q),
            _ => LevelShown::Itself,
        }
    }

    /// Record that the constraint `c`, posted LAST, waits on the unsolved among `on`. The caller
    /// registers `c` before any OTHER constraint is registered with any list (a re-blocked older
    /// one included), so a waiting list that already has `c` (an earlier repeat in `on`, or this
    /// posting's own registration a moment ago) has it as its last entry: no list is searched.
    pub(crate) fn block_newest(&mut self, c: ConstraintId, on: &[MetaId]) {
        debug_assert_eq!(
            c.0 as usize + 1,
            self.constraints.len(),
            "a constraint registered as the newest is not the last posted"
        );
        for m in on {
            if let MetaStatus::Unsolved { blocked } = &mut self.entries[m.0 as usize].status
                && blocked.last() != Some(&c)
            {
                debug_assert!(
                    !blocked.contains(&c),
                    "?{}'s waiting list has the newest constraint before its end",
                    m.0
                );
                blocked.push(c);
            }
        }
    }

    /// [`Self::block_newest`] for level metavariables.
    pub(crate) fn block_levels_newest(&mut self, c: ConstraintId, on: &[LevelParam]) {
        debug_assert_eq!(
            c.0 as usize + 1,
            self.constraints.len(),
            "a constraint registered as the newest is not the last posted"
        );
        for p in on {
            let blocked = &mut self.levels[(p.0 - self.decl_levels) as usize].2;
            if blocked.last() != Some(&c) {
                debug_assert!(
                    !blocked.contains(&c),
                    "?ℓ{}'s waiting list has the newest constraint before its end",
                    p.0
                );
                blocked.push(c);
            }
        }
    }

    // ---- level metavariables (spec §5.5) ----

    /// A fresh level metavariable.
    pub fn fresh_level(&mut self, origin: LevelOrigin) -> LevelParam {
        let made = u32::try_from(self.levels.len()).expect("level metavariable count fits u32");
        assert!(
            made < LEVEL_METAS_MOST,
            "level metavariables stay below those that stand for a lemma's level parameters"
        );
        self.levels.push((origin, None, Vec::new()));
        LevelParam(self.decl_levels + made)
    }

    /// `p` is the level of the universe at which `m` stands for a type.
    pub(super) fn level_is_of(&mut self, p: LevelParam, m: MetaId, (hole, written): (bool, bool)) {
        let what = self.entry(m).origin.describe();
        let origin = &mut self.levels[(p.0 - self.decl_levels) as usize].0;
        match (hole, written) {
            (true, _) => origin.of_the_hole = Some(m),
            (_, true) => {}
            _ => (origin.refined_from, origin.head) = (Some(m), what),
        }
    }

    /// `p` is a level of the data type to which `from`, which is `what`, was refined.
    pub(super) fn level_is_of_a_refined(&mut self, p: LevelParam, from: MetaId, what: &str) {
        let it = &mut self.levels[(p.0 - self.decl_levels) as usize].0;
        let [of, param] = [&it.head, &it.param].map(|it| crate::names::shown(it).into_owned());
        it.head =
            format!("the `{of}` that {what} was refined to, at its level parameter `{param}`");
        (it.refined_from, it.stated_by, it.item) = (Some(from), None, None);
    }

    /// The stand-in `m`, for the term `behind`, waits for `c`.
    pub(super) fn is_guarded_by(&mut self, m: MetaId, c: ConstraintId, behind: TmId) {
        let Origin::Guarded { run, .. } = self.entry(m).origin else {
            return;
        };
        self.constraints[c.0 as usize].guard = Some(run);
        let w = self.waits.entry(run).or_default();
        w.posted.push(c);
        if w.stands.is_empty() {
            w.stands.push((m, behind));
        }
    }

    pub(super) fn has_failed(&mut self, m: MetaId) {
        if let Origin::Guarded { run, .. } = self.entry(m).origin {
            self.waits.entry(run).or_default().failed = true;
        }
    }

    /// No report lists `m` as open.
    pub(super) fn is_not_owed(&mut self, m: MetaId) {
        let status = &mut self.entries[m.0 as usize].status;
        if let MetaStatus::Unsolved { .. } = status {
            *status = MetaStatus::Dropped;
            self.dropped += 1;
        }
    }

    pub fn is_level_meta(&self, p: LevelParam) -> bool {
        p.0 >= self.decl_levels && ((p.0 - self.decl_levels) as usize) < self.levels.len()
    }

    pub fn level_solution(&self, p: LevelParam) -> Option<&Level> {
        self.levels
            .get((p.0 - self.decl_levels) as usize)
            .and_then(|(_, s, _)| s.as_ref())
    }

    /// Solve the level metavariable `p := l`.
    pub fn solve_level(&mut self, p: LevelParam, l: Level) {
        if self.levels[(p.0 - self.decl_levels) as usize]
            .1
            .replace(l)
            .is_none()
        {
            self.levels_solved += 1;
            self.levels_solved_order.push(p);
        }
    }

    /// Appends to `found`, skipping any already in it, each unsolved metavariable of `t`, in the
    /// term's child order. These are all the `?N` a message that prints `t` can show, in close to
    /// the order it shows them but not always exactly: for one, the printer writes an `hcom`'s
    /// cap, its fourth child, after its tubes.
    pub fn unsolved_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>) {
        let mut todo = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Tm::Meta(m) = ts.get(t)
                && m != LEFT_OUT
                && !self.is_solved(m)
                && !found.contains(&m)
            {
                found.push(m);
            }
            let mut kids = Vec::new();
            ts.each_child(t, &mut |c| kids.push(c));
            todo.extend(kids.into_iter().rev());
        }
    }

    /// [`Self::unsolved_in`] for LEVEL metavariables: appends to `found`, skipping any already in
    /// it, each one still open in the levels `t` writes (a universe's, a level argument's) once
    /// the solved ones are substituted, as the display substitutes them ([`Self::zonk_level`]:
    /// `?ℓ1 := ?ℓ0` shows, and lists, `?ℓ0`), in the term's child order.
    pub fn unsolved_levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>) {
        self.levels_in(ts, t, found, false);
    }

    /// The level metavariables a print of `t` as recorded shows ([`Self::level_names_as_solved`]):
    /// each one `t` writes that is open or was solved to a compound level; one solved to another
    /// open one is listed as that other. Appended to `found` in child order, skipping repeats.
    pub fn written_levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>) {
        self.levels_in(ts, t, found, true);
    }

    /// The walk [`Self::unsolved_levels_in`] and [`Self::written_levels_in`] share: each level the
    /// term writes is read as [`Self::level_shown`] shows it, or with the solved ones substituted.
    fn levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>, as_written: bool) {
        let mut note = |l: &Level| {
            if as_written {
                for &(p, _) in l.summands().1.iter() {
                    let written = match self.level_shown(p) {
                        LevelShown::Itself => p,
                        LevelShown::Other(q) => q,
                        LevelShown::Constant(_) => continue,
                    };
                    if self.is_level_meta(written) && !found.contains(&written) {
                        found.push(written);
                    }
                }
                return;
            }
            for &(p, _) in self.zonk_level(l).summands().1.iter() {
                if self.is_level_meta(p) && self.level_solution(p).is_none() && !found.contains(&p)
                {
                    found.push(p);
                }
            }
        };
        let mut todo = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match ts.get(t) {
                Tm::Type(l) => note(&ts.get_level(l)),
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => {
                    for i in 0..ls.len() {
                        note(&ts.level_arg(ls, i));
                    }
                }
                _ => {}
            }
            let mut kids = Vec::new();
            ts.each_child(t, &mut |c| kids.push(c));
            todo.extend(kids.into_iter().rev());
        }
    }

    /// [`Self::first_undetermined_in`] as a message names it: "?3 (the implicit argument {A} of
    /// `f`)", "?ℓ0 (the level argument {ℓ} of `f`)".
    pub fn undetermined_in(&self, ts: &Terms, t: TmId, holes_too: bool) -> Option<String> {
        (self.first_undetermined_in(ts, t, holes_too)).map(|u| match u {
            Undetermined::Meta(m) => {
                format!("{} ({})", self.shown(m), self.entry(m).origin.describe())
            }
            Undetermined::Level(p) => self.describe_level_meta(p),
        })
    }

    /// The first unsolved metavariable or level metavariable that `t` mentions, a solved one read
    /// through to its solution; a hole counts only when `holes_too`. For a term that waits for its
    /// type ([`Origin::Guarded`]): what it waits for ([`Self::waits_on`]), a metavariable before a hole.
    ///
    /// A LEVEL is looked at as it is written, with nothing substituted: one that is solved to another that is open counts as determined. So this is for a
    /// term whose levels are zonked. [`Self::first_undetermined_in_what_is_not_zonked`] reads them through.
    pub fn first_undetermined_in(
        &self,
        ts: &Terms,
        t: TmId,
        holes_too: bool,
    ) -> Option<Undetermined> {
        self.first_undetermined(ts, t, holes_too, Some(false), &|_| false)
    }

    /// [`Self::first_undetermined_in`] for a term that has not been zonked, such as a value just read back: a solved level metavariable is read through to
    /// its solution too.
    pub fn first_undetermined_in_what_is_not_zonked(
        &self,
        ts: &Terms,
        t: TmId,
        holes_too: bool,
    ) -> Option<Undetermined> {
        self.first_undetermined(ts, t, holes_too, Some(true), &|_| false)
    }

    /// Whether [`Self::first_undetermined_in_what_is_not_zonked`] finds something, a hole too, outside the parts that are `closed`.
    pub(crate) fn something_is_open_but_in(
        &self,
        ts: &Terms,
        t: TmId,
        closed: &dyn Fn(TmId) -> bool,
    ) -> bool {
        (self.first_undetermined(ts, t, true, Some(true), closed)).is_some()
    }

    fn first_undetermined(
        &self,
        ts: &Terms,
        t: TmId,
        holes_too: bool,
        levels_through: Option<bool>,
        closed: &dyn Fn(TmId) -> bool,
    ) -> Option<Undetermined> {
        let open_in = |l: Level| match levels_through? {
            true => self.open_level_in(&self.zonk_level(&l)),
            false => self.open_level_in(&l),
        };
        // (a walk of the term GRAPH, each node once: `t` may be a zonk's output, whose shared
        // subterms unfold to a tree exponentially larger than what the zonk built and counted)
        let mut stack = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = stack.pop() {
            if closed(t) || !seen.insert(t) {
                continue;
            }
            match ts.get(t) {
                Tm::Meta(LEFT_OUT) => {}
                Tm::Meta(m) => {
                    let e = self.entry(m);
                    match (&e.origin, e.solution()) {
                        (Origin::Hole { .. }, _) if !holes_too => {}
                        // a solved one left folded (a lifted `where`-bound function, say) is as
                        // determined as its solution
                        (_, Some(solution)) => stack.push(solution),
                        (Origin::Guarded { .. }, None) => {
                            let on = self.waits_on(m);
                            let blank = on.iter().find(|b| !self.is_hole(**b));
                            match blank.or(on.first().filter(|_| holes_too)) {
                                Some(&b) => {
                                    self.came_through.set(Some(m));
                                    return Some(Undetermined::Meta(b));
                                }
                                None if on.is_empty() => return Some(Undetermined::Meta(m)),
                                None => {}
                            }
                        }
                        (_, None) => return Some(Undetermined::Meta(m)),
                    }
                    continue;
                }
                Tm::Type(l) => {
                    if let Some(p) = open_in(ts.get_level(l)) {
                        return Some(Undetermined::Level(p));
                    }
                }
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => {
                    for i in 0..ls.len() {
                        if let Some(p) = open_in(ts.level_arg(ls, i)) {
                            return Some(Undetermined::Level(p));
                        }
                    }
                }
                _ => {}
            }
            ts.each_child(t, &mut |c| stack.push(c));
        }
        None
    }

    /// "?ℓN (the level argument {ℓ} of `f`)" for a level metavariable of this declaration.
    pub(crate) fn describe_level_meta(&self, p: LevelParam) -> String {
        let l = self.level_meta_legend(p);
        format!("{} ({})", l.name, l.whose)
    }

    /// Where the level metavariable `p` of this declaration came from.
    pub fn level_origin(&self, p: LevelParam) -> &LevelOrigin {
        &self.levels[(p.0 - self.decl_levels) as usize].0
    }

    /// A level metavariable of this declaration as a message's legend says it.
    pub fn level_meta_legend(&self, p: LevelParam) -> LevelLegend {
        self.level_meta_legend_under(p, None)
    }

    /// [`Self::level_meta_legend`]; `written`: how the text writes the item whose level argument it is.
    pub(crate) fn level_meta_legend_under(
        &self,
        p: LevelParam,
        written: Option<String>,
    ) -> LevelLegend {
        let o = &self.levels[(p.0 - self.decl_levels) as usize].0;
        let name = format!("?ℓ{}", p.0 - self.decl_levels);
        let whose = if o.written_as_a_blank && o.head.is_empty() {
            "a level that is written as a blank".to_string()
        } else if o.of_the_hole.is_some() {
            "the universe level of the type that goes in this hole".to_string()
        } else if o.refined_from.is_some() {
            format!("the universe level of {}", o.head)
        } else if o.param.is_empty() {
            // (of a form that takes no level argument: `head` says what it is)
            format!("the universe level of {}", o.head)
        } else if let Some(con) = &o.stated_by {
            format!(
                "the universe level `{}` of `{}` in the type that constructor `{con}` states for itself",
                crate::names::shown(&o.param),
                crate::names::shown(&o.head),
                con = crate::names::shown(&con)
            )
        } else {
            format!(
                "the level argument {} of `{}`",
                crate::names::braced(&o.param),
                written.unwrap_or_else(|| crate::names::shown(&o.head).to_string())
            )
        };
        LevelLegend {
            name,
            whose,
            site: o.site,
        }
    }

    /// The first unsolved level metavariable among `l`'s own summands (no substitution), if any.
    pub(super) fn open_level_in(&self, l: &Level) -> Option<LevelParam> {
        l.summands()
            .1
            .iter()
            .map(|&(p, _)| p)
            .find(|&p| self.is_level_meta(p) && self.level_solution(p).is_none())
    }

    // ---- the horizon (spec §5.7) ----

    /// The body of the clause, or of a local form's case, at this place has been read.
    pub(super) fn a_clause_is_read(&mut self, span: Span) {
        self.clauses_read.push(span);
    }

    /// For each hole, by where it is written: the places of the source texts whose comparisons still
    /// wait in the waiting list (`blocked`) of its metavariable (spec §5.2), and of the terms that are stood for while those comparisons wait
    /// (the comparison's own place can be the hole itself: a composition's is its tube, a case's its body), unordered, with repeats. And so on
    /// through those terms: what waits for a term that waits for the hole waits for the hole. A hole that is elaborated
    /// more than once (once in each branch of a cofibration) has the places of all its metavariables.
    ///
    /// A comparison need not wait in the list of each hole that it hangs on. The face check of a case that matches further compares a stuck eliminator, with the
    /// holes in its methods, with a neighbor's case that is stood for: it waits for that term alone. So two more things count. What waits for a term that is stood for
    /// waits for each hole that stands IN that term. And a comparison that waits is listed under each hole that is written in its own place.
    ///
    /// The place of such a face check is the case's FIRST clause, and the case's own term is stood for while the check waits. Under a hole that stands in that term the check is
    /// listed by the clause in which the hole is written ([`Self::a_clause_is_read`]), and it is listed under every such hole.
    pub(super) fn waiting_for_holes(&self, ts: &Terms) -> Map<Span, Vec<Span>> {
        let mut out: Map<Span, Vec<Span>> = Map::default();
        // for an open metavariable, the terms that are stood for in which it stands
        let mut stands_in: Map<MetaId, Vec<MetaId>> = Map::default();
        for (m, e) in self.entries.iter().enumerate() {
            let (MetaStatus::Unsolved { .. }, Origin::Guarded { run, .. }) = (&e.status, &e.origin)
            else {
                continue;
            };
            let m = MetaId(m as u32);
            let term = self
                .waits
                .get(run)
                .and_then(|w| w.stands.iter().find(|s| s.0 == m));
            let (mut found, mut levels) = (Vec::new(), Vec::new());
            if let Some(&(_, term)) = term {
                // (not in the type that it states)
                let term = if let Tm::The(_, it) = ts.get(term) {
                    it
                } else {
                    term
                };
                self.open_in(ts, term, &mut found, &mut levels);
            }
            for inner in found {
                stands_in.entry(inner).or_default().push(m);
            }
        }
        for (hole, e) in self.entries.iter().enumerate() {
            let Origin::Hole { span } = &e.origin else {
                continue;
            };
            let sites = out.entry(*span).or_default();
            let holds = |c: &Span| c.start <= span.start && span.end <= c.end;
            // the terms that are stood for in which the hole stands, however deep
            let (mut inside, mut outward) = (Set::<MetaId>::default(), vec![MetaId(hole as u32)]);
            while let Some(m) = outward.pop() {
                for outer in stands_in.get(&m).into_iter().flatten() {
                    if inside.insert(*outer) {
                        outward.push(*outer);
                    }
                }
            }
            let listed_at = |m: Option<MetaId>, c: &Constraint, at: Span| {
                let stood_for = c.guard.and_then(|g| self.waits.get(&g));
                let mut its_own = stood_for.iter().flat_map(|w| &w.stands).map(|s| s.0);
                let of_its_case = match m {
                    Some(m) => inside.contains(&m),
                    None if c.demanded.contains(&MetaId(hole as u32)) => false,
                    None => its_own.any(|m| inside.contains(&m)),
                };
                // (the clause beside `at`: the widest that holds the hole and not `at`; a case of a local form in it is narrower)
                let beside = |c: &Span| holds(c) && !(c.start <= at.start && at.end <= c.end);
                if !of_its_case || holds(&at) {
                    return at;
                }
                let own = (self.clauses_read.iter().copied().filter(beside))
                    .max_by_key(|c| c.end - c.start);
                own.unwrap_or(at)
            };
            let (mut todo, mut seen) = (vec![MetaId(hole as u32)], Set::<MetaId>::default());
            while let Some(m) = todo.pop() {
                let MetaStatus::Unsolved { blocked } = &self.entry(m).status else {
                    continue;
                };
                if !seen.insert(m) {
                    continue;
                }
                todo.extend(stands_in.get(&m).into_iter().flatten());
                let waiting = blocked.iter().map(|c| self.constraint(*c));
                for c in waiting.filter(|c| c.is_waiting()) {
                    let stood_for = c.guard.and_then(|g| self.waits.get(&g));
                    sites.push(listed_at(None, c, c.site));
                    for (m, _) in stood_for.iter().flat_map(|w| &w.stands) {
                        if let Origin::Guarded { span, .. } = &self.entry(*m).origin {
                            sites.push(listed_at(Some(*m), c, *span));
                            todo.push(*m);
                        }
                    }
                }
            }
            for c in self.constraints.iter().filter(|c| c.is_waiting()) {
                let at = listed_at(None, c, c.site);
                if holds(&at) {
                    sites.push(at);
                }
            }
        }
        out
    }

    /// Appends to `levels` each unsolved level metavariable of `l`, through the solutions of the solved ones, by its place in [`Self::levels`].
    fn open_in_level(&self, l: &Level, levels: &mut Vec<usize>) {
        for &(p, _) in self.zonk_level(l).summands().1 {
            let k = (p.0.wrapping_sub(self.decl_levels)) as usize;
            if self.is_level_meta(p) && !levels.contains(&k) {
                levels.push(k);
            }
        }
    }

    /// Appends to `found` each unsolved metavariable that `t` reaches, through the solutions of the solved ones, and to `levels` each unsolved level
    /// metavariable that the nodes on the way write, likewise, by its place in [`Self::levels`]. (A walk of the term GRAPH, each node
    /// once, as in [`Self::first_undetermined_in`]: written out, shared solutions can be a tree exponentially larger.)
    fn open_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>, levels: &mut Vec<usize>) {
        let mut note = |l: Level| self.open_in_level(&l, levels);
        let mut todo = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match ts.get(t) {
                Tm::Meta(antt_terms::quote::LEFT_OUT) => {}
                Tm::Meta(m) => {
                    match self.entry(m).solution() {
                        Some(solution) => todo.push(solution),
                        None if m != LEFT_OUT && !found.contains(&m) => found.push(m),
                        None => {}
                    }
                    continue;
                }
                Tm::Type(l) => note(ts.get_level(l)),
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => (0..ls.len()).for_each(|i| note(ts.level_arg(ls, i))),
                _ => {}
            }
            ts.each_child(t, &mut |c| todo.push(c));
        }
    }

    /// Every metavariable and level metavariable still unsolved (holes apart — they are goals),
    /// for the report: `show_ty` prints a metavariable's closed type, `show_slot` the type UNDER
    /// its telescope (what goes where the metavariable stands, by the telescope's names), with a sentence on the variables in it that the text there cannot write, if there are any; `describe` renders a blocked constraint. Empty means the declaration's terms can be zonked and given to the
    /// kernel. (All three renderers are handed the task's store: printing a type zonks it, and
    /// reading a constraint's sides back runs on it.) One of `of_holes` goes to `under_goals` with its hole's place,
    /// and is not returned; `those_alone`: no other is told. `decl_levels`: the declaration's level names.
    pub(super) fn unsolved(
        &self,
        st: &mut Reader<'_, '_>,
        (of_holes, those_alone): (&OfHoles, bool),
        under_goals: &mut Vec<(Span, Unsolved)>,
        decl_levels: &[String],
        show_ty: &mut dyn FnMut(&mut Reader<'_, '_>, &MetaEntry) -> crate::report::Shown,
        show_slot: &mut dyn FnMut(&mut Reader<'_, '_>, &MetaEntry) -> Slot,
        describe: &mut Describes<'_>,
        head_to_write: &dyn Fn(&Origin) -> Option<String>,
        item_to_write: &dyn Fn(HeadItem) -> Option<String>,
    ) -> Vec<Unsolved> {
        use crate::report::{Edit, Obligation, Origin as ROrigin, OriginKind, Shown};
        // an obligation's origin for the report; a pruned or split metavariable is decided where
        // the one it came from is
        fn root<'a>(mc: &'a MetaCxt, mut o: &'a Origin) -> &'a Origin {
            while let Origin::Pruned { from, .. }
            | Origin::Refined { from, .. }
            | Origin::Projected { from, .. } = o
            {
                o = &mc.entry(*from).origin;
            }
            o
        }
        let describe_origin =
            |o: &Origin| o.reported_under(&self.numbers, head_to_write(o).as_deref());
        // the edit that decides it, read off the (root) origin: the named-argument form at the
        // application for an omitted implicit or field, the term itself at a `_`
        let decided_by = |o: &Origin, slot_type: Shown| -> Vec<Edit> {
            match o {
                Origin::Placeholder { span } => vec![Edit {
                    edit: "▢".to_string(),
                    at: *span,
                    slot_type,
                }],
                Origin::Implicit {
                    head,
                    binder,
                    site,
                    applied,
                    ..
                } => vec![Edit {
                    edit: applied.edit(head, head_to_write(o).as_deref(), binder, "▢"),
                    at: *site,
                    slot_type,
                }],
                Origin::Field {
                    con,
                    field,
                    site,
                    after_fields,
                    ..
                } => vec![Edit {
                    // (`…`: the explicit fields that come before it — written there already, or
                    // still to be given when the constructor is applied to fewer)
                    edit: {
                        let con = match head_to_write(o) {
                            Some(ready) => ready.into(),
                            None => crate::names::written(con),
                        };
                        let group = field.given("▢");
                        if *after_fields {
                            format!("{con} … {group}")
                        } else {
                            format!("{con} {group}")
                        }
                    },
                    at: *site,
                    slot_type,
                }],
                Origin::Hole { .. }
                | Origin::Guarded { .. }
                | Origin::Pruned { .. }
                | Origin::Refined { .. }
                | Origin::ConType { .. }
                | Origin::Projected { .. }
                | Origin::Lifted { .. } => Vec::new(),
            }
        };
        // A term that still waits for its type waits, as a rule, on a metavariable that is listed
        // here, or on a hole, which is a goal: it is not listed.
        // One that waits on nothing but other such terms is listed, so
        // that none reaches the kernel unsaid.
        // (marked where that is so of the term itself, then spread to those that wait for it)
        let mut said_otherwise: Set<MetaId> = Set::default();
        let mut waited_for_by: Map<MetaId, Vec<MetaId>> = Map::default();
        let mut spread = Vec::new();
        for (i, e) in self.entries.iter().enumerate() {
            let (MetaStatus::Unsolved { .. }, Origin::Guarded { .. }) = (&e.status, &e.origin)
            else {
                continue;
            };
            st.step();
            let g = MetaId(i as u32);
            let mut said = false;
            for (on, on_levels) in self.still_waited_for_by(g) {
                said |= !on_levels.is_empty();
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                    if self.waits_for_its_type(b) {
                        waited_for_by.entry(b).or_default().push(g);
                    } else {
                        said = true;
                    }
                }
            }
            if said && said_otherwise.insert(g) {
                spread.push(g);
            }
        }
        while let Some(b) = spread.pop() {
            for &g in waited_for_by.get(&b).into_iter().flatten() {
                if said_otherwise.insert(g) {
                    spread.push(g);
                }
            }
        }
        let mut out = Vec::new();
        for (i, e) in self.entries.iter().enumerate() {
            let MetaStatus::Unsolved { blocked } = &e.status else {
                continue;
            };
            let guarded = matches!(e.origin, Origin::Guarded { .. });
            if matches!(e.origin, Origin::Hole { .. })
                || guarded && said_otherwise.contains(&MetaId(i as u32))
                || those_alone && !of_holes.metas.contains_key(&MetaId(i as u32))
            {
                continue;
            }
            let hole = of_holes.metas.get(&MetaId(i as u32)).copied();
            let constraints: Vec<crate::report::ConstraintRef> = self
                .in_posting_order(blocked.clone())
                .iter()
                .filter(|c| self.constraints[c.0 as usize].is_waiting())
                .map(|c| describe(st, &self.constraints[c.0 as usize], hole))
                .collect();
            // spec §5.4: a result-determined implicit left unsolved — say so, with the edit (the
            // second remedy only helps where the application's type is synthesized: it may stand
            // in a checked position already, whose expected type did not supply it)
            let of_a_block = (self.of_a_block.get(&e.origin.site()))
                .filter(|_| matches!(e.origin, Origin::Refined { .. } | Origin::ConType { .. }));
            let chosen = |c: &ConstraintId| {
                matches!(
                    self.constraints[c.0 as usize].state,
                    super::unify::ConstraintState::Blocked {
                        reason: BlockReason::Chosen,
                        ..
                    }
                )
            };
            let note = match root(self, &e.origin) {
                _ if blocked.iter().any(chosen) => Some(
                    "what a tactic has chosen, and what comes of that, decides no blank outside its call: write this one".into(),
                ),
                _ if let Some((_, Some(con))) = of_a_block => Some(format!(
                    "by its whole path a constructor has none of its block's parameters, and no type that is expected tells this one: for the block's own write the bare name `{con}`, for another bind the term with a typed `let`"
                )),
                _ if let Some((of, _)) = of_a_block => Some(format!(
                    "a constructor takes the parameters of its block from the type that is expected, and none is known here: write the type, `{of}`, where it is left out, or bind the constructor with a typed `let`"
                )),
                Origin::Implicit {
                    head,
                    binder,
                    how: Some(How::ByResult),
                    ..
                } => Some(format!(
                    "`{binder}` is determined only by the result type of `{head}`, so it is inferred where the application — to its declared arguments and no more — is checked against an expected type that supplies it, not where its type is synthesized: give it as `{group}`, or, if the application's type is only synthesized where it stands, put the application in a checked position",
                    group = binder.given("…"),
                    binder = binder.shown(),
                    head = crate::names::shown(&head)
                )),
                Origin::Implicit {
                    head,
                    binder,
                    how: None,
                    ..
                } if !binder.instance => Some(format!(
                    "the signature of `{head}` does not determine `{binder}`, so a use may have to write it",
                    binder = binder.shown(),
                    head = crate::names::shown(&head)
                )),
                Origin::ConType { con, site, .. } if self.as_a_function.contains(site) => Some(format!(
                    "constructor `{}` is short of arguments where no type is known: write its function type, at the blank or implicit argument that takes it, or in a typed `let`",
                    crate::names::shown(&con)
                )),
                // (a constructor's type parameters have no argument syntax of their own)
                Origin::ConType { con, .. } => Some(format!(
                    "constructor `{con}` stated its own type here, where no determined type was expected, and nothing decided this part of it: put `{con} …` where its data type is known — the body of a definition that has a signature, an argument of known type, a typed `let`",
                    con = crate::names::shown(&con)
                )),
                Origin::Guarded { .. } => Some("antt cannot check this term's type without the term's own value: a `_` or an omitted argument in that type was set to this term, or to a term that waits for it. Write that `_` or argument out.".to_string()),
                _ => None,
            };
            let ty = show_ty(st, e);
            let r = root(self, &e.origin);
            // the slot's type: the root metavariable's, under its telescope — what goes where it
            // stands, over the variables in scope there
            let mut of_a_field = false;
            let root_entry = {
                let mut m = MetaId(i as u32);
                while let Origin::Pruned { from, .. }
                | Origin::Refined { from, .. }
                | Origin::Projected { from, .. } = &self.entry(m).origin
                {
                    of_a_field |= matches!(self.entry(m).origin, Origin::Projected { .. });
                    m = *from;
                }
                self.entry(m)
            };
            let note = note.or_else(|| of_a_field.then(|| "antt decides the fields of a record or a tuple one by one, and nothing here decides this one. Write the whole record or tuple, or in a proof try `search L`, where `L` is the lemma that you are calling".to_string()));
            let (slot_type, out_of_scope) = show_slot(st, root_entry);
            let note = match (note, out_of_scope) {
                (Some(note), Some(more)) => Some(format!("{note}; {more}")),
                (note, more) => note.or(more),
            };
            let obligation = Obligation {
                id: self.shown(MetaId(i as u32)),
                span: e.origin.site(),
                origin: describe_origin(&e.origin),
                ty,
                constraints,
                decided_by: decided_by(r, slot_type),
                note,
            };
            match of_holes.metas.get(&MetaId(i as u32)) {
                Some(hole) => under_goals.push((*hole, obligation)),
                None => out.push(obligation),
            }
        }
        for (k, (o, s, blocked)) in self.levels.iter().enumerate() {
            // (the level at which a hole stands for a type belongs to the goal)
            if s.is_none()
                && o.of_the_hole.is_none()
                && (!those_alone || of_holes.levels.contains_key(&k))
            {
                // (one that belongs to a hole waits for it, as a blank does)
                let mut file = |obligation: Obligation| match of_holes.levels.get(&k) {
                    Some(hole) => under_goals.push((*hole, obligation)),
                    None => out.push(obligation),
                };
                let constraints = self
                    .in_posting_order(blocked.clone())
                    .iter()
                    .filter(|c| self.constraints[c.0 as usize].is_waiting())
                    .map(|c| describe(st, &self.constraints[c.0 as usize], None))
                    .collect();
                // the universe level of the type a constructor stated for itself: no list to write
                if let Some(con) = &o.stated_by {
                    file(Obligation {
                        id: format!("?ℓ{k}"),
                        span: o.site,
                        origin: ROrigin {
                            kind: OriginKind::Level,
                            head: Some(con.clone()),
                            binder: Some(o.param.clone()),
                            from: None,
                            site: o.site,
                            describe: format!(
                                "the universe level `{}` of `{}` in the type that constructor `{con}` states for itself here",
                                crate::names::shown(&o.param),
                                crate::names::shown(&o.head),
                                con = crate::names::shown(&con)
                            ),
                        },
                        ty: Shown::text("Level"),
                        constraints,
                        decided_by: Vec::new(),
                        note: Some(format!(
                            "constructor `{con}` stated its own type here, where no determined type was expected, and nothing decided its universe level: put `{con} …` where its data type is known — the body of a definition that has a signature, an argument of known type, a typed `let`",
                            con = crate::names::shown(&con)
                        )),
                    });
                    continue;
                }
                // the universe level of a part of a refined type metavariable: a part of that one,
                // decided where it is — there is no level-argument list to write for it
                if let Some(from) = o.refined_from {
                    let r = root(self, &self.entry(from).origin);
                    let root_entry = {
                        let mut m = from;
                        while let Origin::Pruned { from, .. }
                        | Origin::Refined { from, .. }
                        | Origin::Projected { from, .. } = &self.entry(m).origin
                        {
                            m = *from;
                        }
                        self.entry(m)
                    };
                    let (slot_type, _) = show_slot(st, root_entry);
                    file(Obligation {
                        id: format!("?ℓ{k}"),
                        span: o.site,
                        origin: ROrigin {
                            kind: OriginKind::Level,
                            head: None,
                            binder: None,
                            from: Some(self.shown(from)),
                            site: o.site,
                            describe: format!("the universe level of {}", o.head),
                        },
                        ty: Shown::text("Level"),
                        constraints,
                        decided_by: decided_by(r, slot_type),
                        note: None,
                    });
                    continue;
                }
                // (of a form that takes no level argument, so there is no list to write: `head` says what it is)
                if o.param.is_empty() {
                    let (describe, note) = match (o.written_as_a_blank, o.head.is_empty()) {
                        (true, true) => (
                            "a level that is written as a blank".to_string(),
                            "nothing decides it: write the level",
                        ),
                        (true, false) => (
                            format!("the universe level of {}", o.head),
                            "it is decided by the type that fills the blank: write that type",
                        ),
                        (false, _) => (
                            format!("the universe level of {}", o.head),
                            "it is decided by the level arguments of what is written there: write those, or an `elim`'s motive, `elim e as (λ _. Type ℓ) [ … ]`",
                        ),
                    };
                    file(Obligation {
                        id: format!("?ℓ{k}"),
                        span: o.site,
                        origin: ROrigin {
                            kind: OriginKind::Level,
                            head: None,
                            binder: None,
                            from: None,
                            site: o.site,
                            describe,
                        },
                        ty: Shown::text("Level"),
                        constraints,
                        decided_by: Vec::new(),
                        note: Some(note.to_string()),
                    });
                    continue;
                }
                // (the head as it is written there: the sentence, the edit and the note name it alike)
                let head = (o.item.and_then(item_to_write))
                    .unwrap_or_else(|| crate::names::written(&o.head).into_owned());
                file(Obligation {
                    id: format!("?ℓ{k}"),
                    span: o.site,
                    origin: ROrigin {
                        kind: OriginKind::Level,
                        head: Some(o.head.clone()),
                        binder: Some(o.param.clone()),
                        from: None,
                        site: o.site,
                        describe: format!(
                            "the level argument {} of `{head}`",
                            crate::names::braced(&o.param),
                        ),
                    },
                    ty: Shown::text("Level"),
                    constraints,
                    // level arguments are written all or none, positionally, after the head
                    // (spec §4.2): the edit is the whole list, the note says which slot this is
                    decided_by: vec![Edit {
                        edit: format!(
                            "{head} {}",
                            crate::names::braces(self.level_list_of(k, decl_levels))
                        ),
                        at: o.site,
                        slot_type: Shown::text("Level"),
                    }],
                    note: Some(format!(
                        "level arguments are written all or none, in braces after `{head}`, in the order of its level parameters; `{}` is the one undetermined here",
                        crate::names::shown(&o.param)
                    )),
                });
            }
        }
        out
    }

    /// The list of level arguments to write after the head that the `k`-th level metavariable, an omitted level argument, belongs to: each
    /// of that use's omitted level arguments, in the order of the head's level parameters, as it was solved, or `▢` if it is still
    /// open or its solution holds one that is. One use's metavariables are made side by side, the first parameter's first. A text
    /// that is read twice (a try that was dropped, the branches of a disjunction) leaves a run for each reading, with the same head
    /// and place, and the runs may abut: so the block around `k` is cut where its first parameter comes again, and the list is the
    /// piece that holds `k`.
    fn level_list_of(&self, k: usize, decl_levels: &[String]) -> String {
        let names: Vec<String> = decl_levels
            .iter()
            .map(|n| crate::names::written(n).into_owned())
            .collect();
        let o = &self.levels[k].0;
        let text = |solved: Option<&Level>| {
            let solved = solved.map(|l| self.zonk_level(l));
            match solved.filter(|l| l.summands().1.iter().all(|(p, _)| !self.is_level_meta(*p))) {
                Some(l) => level_text(&l, &names),
                None => "▢".to_string(),
            }
        };
        if let Some(all) = self.level_lists.get(&o.site) {
            return Vec::from_iter(all.iter().map(|l| text(Some(l)))).join(", ");
        }
        let together = |i: &usize| {
            let p = &self.levels[*i].0;
            (&p.head, p.site) == (&o.head, o.site)
                && (p.refined_from, &p.stated_by, p.of_the_hole) == (None, &None, None)
        };
        let begin = (0..k).rev().take_while(together).last().unwrap_or(k);
        let end = (k..self.levels.len()).take_while(together).count() + k;
        let block = &self.levels[begin..end];
        let again = |(p, ..): &(LevelOrigin, _, _)| p.param == block[0].0.param;
        let run = (block.iter().skip(1).position(again)).map_or(block.len(), |i| i + 1);
        let shown = block
            .chunks(run)
            .nth((k - begin) / run)
            .into_iter()
            .flatten();
        let shown = shown.map(|(_, solved, _)| text(solved.as_ref()));
        shown.collect::<Vec<_>>().join(", ")
    }

    /// A ceiling on the size, as a tree, of [`Self::zonk_to_show`] of `t`. The zonk walks a shared part once for each mention, so that size, and not
    /// the graph's, is what it costs. A solved metavariable counts as its solution, times the size of each argument, which the solution may
    /// repeat. This walks the graph, each node once, and counts no step. `sizes` keeps the answers from call to call, each with whether
    /// the node is a spine on a solved metavariable, and holds good while nothing is solved; it grows by `crate::hash::room_in_map`.
    pub(crate) fn zonked_size(
        &self,
        ts: &Terms,
        sizes: &mut Map<TmId, (u64, bool)>,
        t: TmId,
    ) -> u64 {
        (self.zonked_size_within(ts, sizes, t, usize::MAX)).expect("no bound was set")
    }

    /// [`Self::zonked_size`] with a bound: it gives up, with `None`, rather than take up more than `most` nodes, counting those already in
    /// `sizes`. The walk takes time and memory in proportion to the graph, no step counts it, and a graph can hold tens of millions of nodes.
    pub(crate) fn zonked_size_within(
        &self,
        ts: &Terms,
        sizes: &mut Map<TmId, (u64, bool)>,
        t: TmId,
        most: usize,
    ) -> Option<u64> {
        // (a work list: a term read back from a computed value can be deeper than the stack. `true`: its parts have their sizes)
        let mut work = vec![(t, false)];
        // (how many nodes wait on the list for their parts' sizes: a deep term has most of its nodes there, and few in `sizes`)
        let mut waiting = 0;
        while let Some((node, parts_done)) = work.pop() {
            if sizes.contains_key(&node) {
                continue;
            }
            let mut parts = Vec::new();
            ts.each_child(node, &mut |c| parts.push(c));
            if let Tm::Meta(m) = ts.get(node) {
                parts.extend(self.entry(m).solution());
            }
            if !parts_done {
                if sizes.len() + waiting >= most {
                    return None;
                }
                waiting += 1;
                work.push((node, true));
                work.extend(parts.into_iter().map(|part| (part, false)));
                continue;
            }
            waiting -= 1;
            let of = |part: TmId| sizes.get(&part).copied().unwrap_or((0, false));
            let sum = (parts.iter()).fold(1u64, |sum, part| sum.saturating_add(of(*part).0));
            let size = match ts.get(node) {
                Tm::Meta(_) => (sum, !parts.is_empty()),
                // (the solution with every node replaced by the argument, at worst; then the argument itself, and this node)
                Tm::App(f, a) if of(f).1 => {
                    let repeated = of(f).0.saturating_mul(of(a).0.max(1));
                    (repeated.saturating_add(of(a).0).saturating_add(1), true)
                }
                Tm::Proj(head, _) | Tm::OutS(head) => (sum, of(head).1),
                Tm::ExtApp(args) => (sum, of(ts.arg(args, 0)).1),
                _ => (sum, false),
            };
            crate::hash::room_in_map(sizes);
            sizes.insert(node, size);
        }
        Some(sizes.get(&t).map_or(0, |size| size.0))
    }

    /// Spec §5.7's zonk: every application `?m a₁ … aₖ` of a solved metavariable (k its arity: the elaborator writes the full
    /// spine, except that the clause compiler may write a solved `?m` bare, which becomes `λ x̄. t` whole) becomes the
    /// β-reduct of its closed solution `λ x̄. t` at those arguments, computed on terms
    /// (`termmap::instantiate`; EZ's `zonk`), the arguments and `t` themselves zonked — the
    /// eliminations above it (applications, projections, extension applications, `out_s`)
    /// reduced while the reduct is a λ / a record literal / a dimension abstraction / an `in_s`,
    /// none of which the checker infers under an elimination; and
    /// every solved level metavariable is substituted in `Type ℓ` and in level-argument lists.
    /// No type annotation is introduced (a metavariable's closed type, read back from a value,
    /// is not always a term the checker re-infers — a codomain under a disjunctive hypothesis
    /// reads back as a split), and nothing is unfolded. Unsolved metavariables are left as they
    /// are (the caller has reported them). Counted against the task's step budget, a step per
    /// node visited (`termmap`): the zonk of a chain of solutions is as large as its unfolding.
    /// The term is only shown, and is written as a graph ([`Zonked`]).
    pub fn zonk_to_show(&self, ts: &Terms, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
        if self.levels_solved_order.is_empty() && self.solved_order.is_empty() {
            return t;
        }
        self.zonk_in(ts, st, t, &mut Zonked::default())
    }

    /// [`Self::zonk_to_show`] of a term that a refusal of the kernel shows. The kernel is asked about terms in which solved metavariables stay folded, a `where` function's
    /// among them, and writes them as it finds them: `P (?0 k)` for `P (w k)`, which antt reads as a blank. A reader is to see the solutions, as in every other
    /// message. Not counted in the task's steps: whoever words a refusal holds no store. Putting arguments into solutions makes new nodes, so the walk has a bound of its own,
    /// what a message's term may cost to read back ([`super::SHOWN_STEPS`]). Past it the solved levels alone are written, and the metavariables stay.
    pub(crate) fn zonk_to_show_what_the_kernel_shows(&self, ts: &Terms, t: TmId) -> TmId {
        if self.levels_solved_order.is_empty() && self.solved_order.is_empty() {
            return t;
        }
        let written_out = super::termmap::visiting_at_most(self.stack, super::SHOWN_STEPS, |s| {
            let mut cache = Zonked {
                a_spine_may_be_cut: true,
                ..Zonked::default()
            };
            self.zonk_in(ts, s, t, &mut cache)
        });
        written_out.unwrap_or_else(|| self.zonk_levels_to_show(ts, t))
    }

    /// Zonks the levels of a type of a goal's record, or of a term that a refusal of the kernel shows, where no more can be done for it ([`Self::zonk_to_show_what_the_kernel_shows`]). The kernel reads
    /// a solved level metavariable through, but writes it as it finds it, and a reader is to see the solution. Not counted in steps: the walk has a memo, so it is bounded by
    /// the nodes that exist.
    pub(super) fn zonk_levels_to_show(&self, ts: &Terms, t: TmId) -> TmId {
        self.zonk_levels_counted_by(ts, &mut super::termmap::Uncounted::in_a_task(self.stack), t)
    }

    fn zonk_levels_counted_by<S: super::termmap::Steps>(
        &self,
        ts: &Terms,
        s: &mut S,
        t: TmId,
    ) -> TmId {
        if self.levels_solved_order.is_empty() {
            return t;
        }
        super::termmap::map_term(
            ts,
            s,
            t,
            Some(&mut super::termmap::NodeMemo::default()),
            &mut |ts, _, node| match ts.get(node) {
                Tm::Type(l) => {
                    let lv = ts.get_level(l);
                    let z = self.zonk_level(&lv);
                    (z != lv).then(|| ts.add(Tm::Type(ts.level(z))))
                }
                _ => None,
            },
            &mut |ts, args| self.zonk_level_args(ts, args),
        )
    }

    fn zonk_in<S: super::termmap::Steps>(
        &self,
        ts: &Terms,
        st: &mut S,
        t: TmId,
        cache: &mut Zonked,
    ) -> TmId {
        // (it recurses only at a metavariable, and checks the stack there: most calls meet none)
        let any_level = !self.levels_solved_order.is_empty();
        // Elimination nodes known to stand on a head that is NOT a metavariable, so that the walk to the head is made once per spine:
        // the function part of the last one, which `map_term` enters first; and all those met, since `memo` cuts the walk short.
        let mut rigid_next = None;
        let mut rigid_spine = self.node_set();
        let eliminated_by = |t: &TmId| match ts.get(*t) {
            Tm::App(u, _) | Tm::Proj(u, _) | Tm::OutS(u) => Some(u),
            Tm::ExtApp(args) => Some(ts.arg(args, 0)),
            _ => None,
        };
        let mut memo = super::termmap::NodeMemo::default();
        super::termmap::map_term(
            ts,
            st,
            t,
            Some(&mut memo),
            &mut |ts, st, node| match ts.get(node) {
                Tm::App(..) | Tm::Proj(..) | Tm::ExtApp(..) | Tm::OutS(..) | Tm::Meta(_) => {
                    let down = || std::iter::successors(Some(node), eliminated_by);
                    let rigid = |t: &TmId| rigid_next == Some(*t) || rigid_spine.contains(t);
                    let last = down().take_while(|t| !rigid(t)).enumerate().last();
                    let on_a_metavariable = |it: &(_, _)| matches!(ts.get(it.1), Tm::Meta(_));
                    let Some((length, _)) = last.filter(on_a_metavariable) else {
                        rigid_next = eliminated_by(&node);
                        if let Some((length, _)) = last {
                            rigid_spine.extend(down().take(length + 1));
                        }
                        return None;
                    };
                    // (from here on it goes back into `zonk_in`, once for each metavariable in another's
                    // arguments or solution)
                    st.probe();
                    // the spine — applications AND projections — down to its head
                    enum Fr {
                        App(TmId),
                        Proj(antt_terms::syntax::Name),
                        /// an extension (path) application: the whole `Args` (head, dimensions)
                        Ext(antt_terms::syntax::Args),
                        OutS,
                    }
                    let mut frames = Vec::with_capacity(length);
                    let mut spine: Vec<TmId> = Vec::with_capacity(length + 1);
                    let mut head = node;
                    loop {
                        spine.push(head);
                        match ts.get(head) {
                            Tm::App(f, a) => {
                                frames.push(Fr::App(a));
                                head = f;
                            }
                            Tm::Proj(u, f) => {
                                frames.push(Fr::Proj(f));
                                head = u;
                            }
                            Tm::ExtApp(args) => {
                                frames.push(Fr::Ext(args));
                                head = ts.arg(args, 0);
                            }
                            Tm::OutS(t) => {
                                frames.push(Fr::OutS);
                                head = t;
                            }
                            _ => break,
                        }
                    }
                    let Tm::Meta(m) = ts.get(head) else {
                        unreachable!("found above")
                    };
                    if !self.is_solved(m) {
                        // (applied to variables alone, as it is made, over its whole context: there is nothing in it to zonk)
                        let a_variable =
                            |fr: &Fr| matches!(fr, Fr::App(a) if matches!(ts.get(*a), Tm::Var(_)));
                        return frames.iter().all(a_variable).then_some(node);
                    }
                    frames.reverse();
                    // `?m` with no arguments is a closed term: the function that its solution is. The clause compiler writes a metavariable
                    // bare where its constant was an argument: a hole stays unsolved, a stand-in for a waiting
                    // term is solved by now. The asserts below still catch a spine that has some of its arguments but not all.
                    if frames.is_empty() && self.entry(m).arity > 0 {
                        return Some(self.zonked_solution(ts, st, m, cache));
                    }
                    // (a part of a spine, which the kernel shows: the head stays, over its arguments written out)
                    if cache.a_spine_may_be_cut && frames.len() < self.entry(m).arity as usize {
                        return frames.iter().try_fold(head, |f, fr| match fr {
                            Fr::App(a) => {
                                let a = self.zonk_in(ts, st, *a, cache);
                                Some(ts.add(Tm::App(f, a)))
                            }
                            Fr::Proj(_) | Fr::Ext(_) | Fr::OutS => None,
                        });
                    }
                    let e = self.entry(m);
                    let k = e.arity as usize;
                    // the own arguments: the first k frames, applications all (the elaborator
                    // emits the full spine before anything else can apply to it)
                    let own: Vec<TmId> = frames[..k.min(frames.len())]
                        .iter()
                        .map(|fr| match fr {
                            Fr::App(a) => self.zonk_in(ts, st, *a, cache),
                            Fr::Proj(_) | Fr::Ext(_) | Fr::OutS => {
                                panic!("?{} eliminated before its {k} own argument(s)", m.0)
                            }
                        })
                        .collect();
                    assert!(
                        own.len() == k,
                        "?{} applied to {} argument(s), fewer than its arity {k}",
                        m.0,
                        own.len()
                    );
                    let body = self.zonked_solution_body(ts, st, m, cache);
                    let put_in = cache.put_in.entry(PutIn::of(ts, &own)).or_default();
                    let r = super::termmap::instantiate_a_graph(ts, st, body, &own, put_in);
                    let beyond: Vec<Beyond> = (frames[k..].iter())
                        .map(|fr| match fr {
                            Fr::App(a) => Beyond::App(self.zonk_in(ts, st, *a, cache)),
                            Fr::Proj(f) => Beyond::Proj(*f),
                            Fr::Ext(args) => Beyond::Ext(
                                (ts.arg_vec(*args)[1..].iter())
                                    .map(|&d| self.zonk_in(ts, st, d, cache))
                                    .collect(),
                            ),
                            Fr::OutS => Beyond::OutS,
                        })
                        .collect();
                    Some(eliminated(ts, st, r, &beyond, 0))
                }
                Tm::Type(l) if any_level => {
                    let lv = ts.get_level(l);
                    let z = self.zonk_level(&lv);
                    (z != lv).then(|| ts.add(Tm::Type(ts.level(z))))
                }
                _ => None,
            },
            &mut |ts, args| any_level.then(|| self.zonk_level_args(ts, args)).flatten(),
        )
    }

    /// `args` with the solved level metavariables substituted; `None` if that changes nothing.
    fn zonk_level_args(&self, ts: &Terms, args: LevelArgs) -> Option<LevelArgs> {
        let solved = |p| self.is_level_meta(p) && self.level_solution(p).is_some();
        let names_one = |l: &Level| l.summands().1.iter().any(|it| solved(it.0));
        if !(0..args.len()).any(|i| ts.with_level(ts.level_arg_id(args, i), names_one)) {
            return None;
        }
        let old: Vec<Level> = (0..args.len()).map(|i| ts.level_arg(args, i)).collect();
        let new: Vec<Level> = old.iter().map(|l| self.zonk_level(l)).collect();
        (new != old).then(|| {
            let ids: Vec<_> = new.into_iter().map(|l| ts.level(l)).collect();
            ts.level_args(&ids)
        })
    }

    /// The solution `λ x̄. t` of `m` with its `arity` binders peeled: `t`, zonked once per metavariable in a zonk (a solution may mention
    /// metavariables solved later). A cycle among
    /// solutions — which the unifier's occurs check excludes — is reported as a panic, not a hang.
    fn zonked_solution_body<S: super::termmap::Steps>(
        &self,
        ts: &Terms,
        st: &mut S,
        m: MetaId,
        cache: &mut Zonked,
    ) -> TmId {
        if let Some(&t) = cache.bodies.get(&m) {
            assert!(
                ts.get(t) != Tm::Meta(m),
                "a cycle among metavariable solutions reached ?{}",
                m.0
            );
            return t;
        }
        // a provisional entry: meeting ?m again before it is finished is a cycle (the bare
        // `Tm::Meta(m)` is never ?m's zonked body otherwise — that would be the cycle ?m := ?m)
        let marker = ts.add(Tm::Meta(m));
        cache.bodies.insert(m, marker);
        let e = self.entry(m);
        let solution = e.solution().expect("solved");
        let mut body = self.zonk_in(ts, st, solution, cache);
        for _ in 0..e.arity {
            body = match ts.get(body) {
                Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) => b,
                other => panic!(
                    "?{}'s solution has fewer λs than its arity ({}): {other:?}",
                    m.0, e.arity
                ),
            };
        }
        cache.bodies.insert(m, body);
        body
    }

    /// The solution `λ x̄. t` of `m`, zonked, whole: [`Self::zonked_solution_body`] under its binders again.
    fn zonked_solution<S: super::termmap::Steps>(
        &self,
        ts: &Terms,
        st: &mut S,
        m: MetaId,
        cache: &mut Zonked,
    ) -> TmId {
        let body = self.zonked_solution_body(ts, st, m, cache);
        let e = self.entry(m);
        let mut binders = Vec::with_capacity(e.arity as usize);
        let mut under = e.solution().expect("solved");
        for _ in 0..e.arity {
            let binder = ts.get(under);
            let (Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b)) = binder else {
                panic!(
                    "?{}'s solution as recorded has fewer λs than its arity ({}): {binder:?}",
                    m.0, e.arity
                );
            };
            binders.push(binder);
            under = b;
        }
        binders.into_iter().rev().fold(body, |b, binder| {
            ts.add(match binder {
                Tm::Lam(x, _) => Tm::Lam(x, b),
                Tm::ILam(x, _) => Tm::ILam(x, b),
                Tm::CLam(x, _) => Tm::CLam(x, b),
                Tm::LamP(phi, _) => Tm::LamP(self.zonk_in(ts, st, phi, cache), b),
                _ => unreachable!("only λs were kept"),
            })
        })
    }

    /// `l` with solved level metavariables substituted (transitively).
    pub fn zonk_level(&self, l: &Level) -> Level {
        // (a chain of solutions adds up its offsets, which can pass what a term may write)
        let raised = |l: Level, n: u64| {
            let wide = || {
                let (constant, summands) = l.summands();
                let summands = Vec::from_iter(summands.iter().map(|&(p, k)| (p, k + n)));
                Level::from_summands(constant + n, &summands)
            };
            (u32::try_from(n).map_or_else(|_| wide(), |n| l.plus(n)))
                .expect("a substituted level stays below the arithmetic bound")
        };
        let solution = |p| {
            self.is_level_meta(p)
                .then(|| self.level_solution(p))
                .flatten()
        };
        // (a layer of solutions at a time: two solutions may name one more, and a normal form names it once)
        let mut now = l.clone();
        while now.summands().1.iter().any(|it| solution(it.0).is_some()) {
            let (constant, summands) = now.summands();
            let mut next = raised(Level::constant(0), constant);
            for &(p, n) in summands {
                let of = solution(p).cloned().unwrap_or_else(|| Level::param(p, 0));
                next.raise_to(&raised(of, n));
            }
            now = next;
        }
        now
    }
}

/// A type closed over a context's telescope Δ (spec §5.2): the closed term, the
/// telescope's size, and for each telescope entry what the context supplies there.
struct Closed {
    ty_tm: TmId,
    arity: usize,
    at: Vec<SpineAt>,
    /// the context's size
    depth: u32,
}

/// A definition closed over its support, for [`MetaCxt::define_closed`] to enter.
pub struct ClosedDefinition {
    closed: Closed,
    body: TmId,
}

impl ClosedDefinition {
    /// One that the core has closed, to be applied to `at` in a context of `depth` entries.
    pub(super) fn as_told([ty_tm, body]: [TmId; 2], at: Vec<SpineAt>, depth: u32) -> Self {
        let closed = Closed {
            ty_tm,
            arity: at.len(),
            at,
            depth,
        };
        ClosedDefinition { closed, body }
    }
}

impl Closed {
    /// `?m` applied to the telescope, in the context it was closed over.
    fn applied(&self, ts: &Terms, m: MetaId) -> TmId {
        let depth = self.depth;
        Spine(self.at.clone()).apply(ts, ts.add(Tm::Meta(m)), depth)
    }

    /// [`MadeAt::at`]
    fn levels(&self) -> Vec<u32> {
        let level = |at: &SpineAt| match at {
            SpineAt::Var(l) => *l,
            SpineAt::Prf => MadeAt::A_PROOF,
        };
        self.at.iter().map(level).collect()
    }

    /// The telescope's binder types, outermost first, and the type beneath them.
    fn peeled(&self, ts: &Terms) -> (Vec<(antt_terms::syntax::Name, TmId)>, TmId) {
        let mut doms = Vec::with_capacity(self.arity);
        let mut cod = self.ty_tm;
        for _ in 0..self.arity {
            let Tm::Pi(x, dom, rest) = ts.get(cod) else {
                unreachable!("a closed type has a Π per telescope entry")
            };
            doms.push((x, dom));
            cod = rest;
        }
        (doms, cod)
    }

    /// Which telescope positions stay when the context levels `seed` leaves out (a flag per
    /// level) go unless something kept mentions them: `seed`'s, every `𝕀`, `𝔽` and proof binder,
    /// and each binder the codomain, one of `more` (types beneath the same telescope) or a kept
    /// binder's type mentions. `None` when all stay. Decided on the terms: nothing is read back.
    fn kept(&self, ts: &Terms, seed: &[bool], more: &[TmId]) -> Option<Vec<bool>> {
        if seed.iter().all(|kept| *kept) {
            return None;
        }
        let (doms, cod) = self.peeled(ts);
        let n = self.arity as u32;
        // (a binder's type mentions only earlier positions: one pass from the last one down. Every
        // 𝕀 and 𝔽 binder stays: spine inversion finds the creation branch by a binder's place
        // among them, which is why [`Self::only`] keeps `idom`)
        let mut mentioned = vec![false; self.arity];
        for t in std::iter::once(&cod).chain(more) {
            super::derived::free_levels(ts, *t, n, &mut |k| mentioned[k as usize] = true);
        }
        let stays = |k: usize| match self.at[k] {
            SpineAt::Prf => true,
            SpineAt::Var(lvl) => {
                seed[lvl as usize] || matches!(ts.get(doms[k].1), Tm::IType | Tm::CofType)
            }
        };
        // (all before the first that can go stay, whatever they mention)
        let first = (0..self.arity).find(|k| !stays(*k))?;
        let mut kept = vec![true; self.arity];
        for k in (first..self.arity).rev() {
            let dom = doms[k].1;
            kept[k] = stays(k) || mentioned[k];
            if kept[k] && k > first {
                super::derived::free_levels(ts, dom, k as u32, &mut |j| {
                    mentioned[j as usize] = true
                });
            }
        }
        kept.contains(&false).then_some(kept)
    }

    /// This closed type over the telescope positions `kept` flags only ([`Self::kept`]'s: no kept
    /// binder's type and no codomain mentions a position left out).
    fn only(&self, ts: &Terms, kept: &[bool]) -> Closed {
        let (doms, cod) = self.peeled(ts);
        // old position ↦ new position
        let mut place = Vec::with_capacity(self.arity);
        let mut next = 0usize;
        for k in kept {
            place.push(next);
            next += usize::from(*k);
        }
        // `t`, beneath the first `src` old binders, moved beneath the first `dst` kept ones
        let moved = |t: TmId, src: usize, dst: usize| -> TmId {
            if src == dst {
                return t;
            }
            let r: Result<TmId, std::convert::Infallible> =
                ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
                    let old = src - 1 - i as usize;
                    assert!(kept[old], "a pruned closed type mentions a binder left out");
                    Ok(ts.add(Tm::Var(Ix((dst - 1 - place[old]) as u32 + under))))
                });
            match r {
                Ok(t) => t,
                Err(never) => match never {},
            }
        };
        let mut ty_tm = moved(cod, self.arity, next);
        for k in (0..self.arity).rev().filter(|k| kept[*k]) {
            let (x, dom) = doms[k];
            ty_tm = ts.add(Tm::Pi(x, moved(dom, k, place[k]), ty_tm));
        }
        Closed {
            ty_tm,
            arity: next,
            at: (self.at.iter().zip(kept))
                .filter_map(|(a, k)| k.then_some(*a))
                .collect(),
            depth: self.depth,
        }
    }
}

/// The first branch of a split whose face holds as it is written: `⊤`, `r = r`, or such faces under `∧`.
fn the_branch_that_holds(ts: &Terms, faces: antt_terms::syntax::Args) -> Option<TmId> {
    let holds = |face: TmId| {
        (antt_text::copy::conjuncts(ts, face).into_iter()).all(|it| match ts.get(it) {
            Tm::CofEq(r, s) => ts.get(r) == ts.get(s),
            it => it == Tm::CofTop,
        })
    };
    let faces = ts.arg_vec(faces);
    (faces.as_chunks().0.iter()).find_map(|&[face, branch]| holds(face).then_some(branch))
}

/// An elimination above a solved metavariable's own arguments, with its parts zonked.
enum Beyond {
    App(TmId),
    Proj(antt_terms::syntax::Name),
    /// the dimensions of an application at an extension type
    Ext(Vec<TmId>),
    OutS,
}

/// `r` under the eliminations `beyond`, whose parts stand `under` binders further out. These four are the eliminations of which the kernel INFERS the principal's type, and it infers none of
/// an introduction. So a λ is applied, a record literal projected, a dimension abstraction applied to as many dimensions and an `in_s` canceled; once stuck, the rest is applied as it is.
/// The eliminations go under the `let`s that lead `r` (a lifted `where` function has those of its context there), and into a split's branch that holds, or else into each, which copies them. (A redex that is
/// reduced here is one that the kernel never sees.)
fn eliminated<S: super::termmap::Steps>(
    ts: &Terms,
    st: &mut S,
    mut r: TmId,
    beyond: &[Beyond],
    under: u32,
) -> TmId {
    let mut lets: Vec<(antt_terms::syntax::Name, TmId, TmId)> = Vec::new();
    for (k, fr) in beyond.iter().enumerate() {
        while let Tm::Let(x, ty, def, b) = ts.get(r) {
            lets.push((x, ty, def));
            r = b;
        }
        let depth = under + lets.len() as u32;
        let weaken = |st: &mut S, a: TmId| super::termmap::shift(ts, st, a, depth);
        r = match (fr, ts.get(r)) {
            (_, Tm::Sys(faces)) if let Some(branch) = the_branch_that_holds(ts, faces) => {
                st.probe();
                r = eliminated(ts, st, branch, &beyond[k..], depth);
                break;
            }
            (_, Tm::Sys(faces)) => {
                st.probe();
                let mut faces = ts.arg_vec(faces);
                for branch in faces.iter_mut().skip(1).step_by(2) {
                    *branch = eliminated(ts, st, *branch, &beyond[k..], depth);
                }
                r = ts.add(Tm::Sys(ts.args(&faces)));
                break;
            }
            (Beyond::App(a), Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b)) => {
                let a = weaken(st, *a);
                super::termmap::subst0(ts, st, b, a)
            }
            (Beyond::App(a), _) => {
                let a = weaken(st, *a);
                ts.add(Tm::App(r, a))
            }
            (Beyond::Proj(f), Tm::Rec(fs)) => {
                match (0..fs.len()).find(|&i| ts.field(fs, i).0 == *f) {
                    Some(i) => ts.field(fs, i).1,
                    None => ts.add(Tm::Proj(r, *f)),
                }
            }
            (Beyond::Proj(f), _) => ts.add(Tm::Proj(r, *f)),
            (Beyond::Ext(dims), _) => {
                let dims: Vec<TmId> = dims.iter().map(|&d| weaken(st, d)).collect();
                let mut peeled = Some(r);
                for &d in &dims {
                    peeled = match peeled.map(|p| ts.get(p)) {
                        Some(Tm::ExtLam(_, b)) => Some(super::termmap::subst0(ts, st, b, d)),
                        _ => None,
                    };
                }
                peeled.unwrap_or_else(|| ts.add(Tm::ExtApp(ts.args(&[&[r], &dims[..]].concat()))))
            }
            (Beyond::OutS, Tm::InS(t)) => t,
            (Beyond::OutS, _) => ts.add(Tm::OutS(r)),
        };
    }
    (lets.into_iter().rev()).fold(r, |r, (x, ty, def)| ts.add(Tm::Let(x, ty, def, r)))
}

/// What one zonk has worked out so far. Its term is written as a graph: a node that is met again in one walk is answered as it was, and a node of a
/// solution's body has the same arguments put in once. So a chain of solutions each of which names the one before at three places costs what the graph holds.
#[derive(Default)]
struct Zonked {
    /// [`MetaCxt::zonked_solution_body`]
    bodies: Map<MetaId, TmId>,
    /// This zonk's term is one that the kernel shows in a refusal ([`MetaCxt::zonk_to_show_what_the_kernel_shows`]). That may be a part of a spine, `?2 a b c` out of
    /// `?2 a b c d e`: the function of an application that the kernel refuses. Everywhere else a solved metavariable stands at all its own arguments or at none, which is asserted.
    a_spine_may_be_cut: bool,
    /// what has been written for the nodes of solutions' bodies, by the arguments that were put in
    /// (`termmap::instantiate_a_graph`)
    put_in: Map<PutIn, super::termmap::Answered>,
}

/// The arguments that a solved metavariable is applied to, as a key: a variable by its index, anything else by its node. (The arena does not look for an equal node, and
/// the elaborator writes a variable anew at each place. Two equal arguments that are no variables, at two nodes, are two keys.)
#[derive(PartialEq, Eq, Hash)]
struct PutIn(Box<[Result<u32, TmId>]>);

impl PutIn {
    fn of(ts: &Terms, arguments: &[TmId]) -> PutIn {
        let key = |a: &TmId| match ts.get(*a) {
            Tm::Var(i) => Ok(i.0),
            _ => Err(*a),
        };
        PutIn(arguments.iter().map(key).collect())
    }
}

/// A metavariable that stands in `t`, if any does. Not counted in steps: asked of a term that two
/// counted passes have just built, whose nodes it visits once each.
pub(super) fn a_metavariable_in(ts: &Terms, t: TmId) -> Option<MetaId> {
    let (mut seen, mut work) = (Set::new(), vec![t]);
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Tm::Meta(m) = ts.get(t) {
            return Some(m);
        }
        ts.each_child(t, &mut |c| work.push(c));
    }
    None
}

/// The written `let`s that a reading names.
pub(crate) struct NamedLets {
    by_node: Lets,
    /// lowest first
    levels: Vec<u32>,
}

/// The steps that may go into bringing a `let`'s value to a head form, so that what begins with it is known.
const A_LETS_HEAD: u64 = 256;

fn list_a_let(st: &mut Reader<'_, '_>, lets: &mut Lets, (level, v): (u32, Val), parts: bool) {
    let computed = st.within(A_LETS_HEAD, |st| st.force(v)).is_some();
    st.list_a_let(lets, (level, v), [computed, parts, false]);
}

impl NamedLets {
    /// Those of `cx`'s written `let`s of whose levels `fit` says yes. `None` if there is none. With `in_a_goal`, a field of a `let`'s record, and what begins with a
    /// `let`'s value, are written from the `let`'s variable too.
    pub(crate) fn of_here(
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        fit: &dyn Fn(u32) -> bool,
        in_a_goal: bool,
    ) -> Option<NamedLets> {
        let (mut by_node, mut levels) = (Lets::default(), Vec::new());
        for (level, v) in cx.written_lets(st).into_iter().filter(|it| fit(it.0)) {
            list_a_let(st, &mut by_node, (level, v), in_a_goal);
            levels.push(level);
        }
        (!by_node.is_empty()).then_some(NamedLets { by_node, levels })
    }

    /// Whether the `let` at `level` is one of these.
    pub(crate) fn has(&self, level: u32) -> bool {
        self.levels.binary_search(&level).is_ok()
    }

    pub(crate) fn by_node(&self) -> &Lets {
        &self.by_node
    }
}

/// The written `let`s of one context after another, listed as [`NamedLets::of_here`] lists them for a goal. A hover's type is read at every node of a text, so the table is moved from
/// one context to the next, as the names are ([`super::LiveNames`]): to list the whole context for each would be quadratic in the nesting.
#[derive(Default)]
pub(crate) struct LiveLets {
    table: Lets,
    /// lowest first
    held: Vec<Defined>,
    pub(crate) as_written: LetsAsWritten,
    /// each move so far: how many of `held` stayed, and the one that came
    moves: Vec<(usize, Option<Defined>)>,
}

impl LiveLets {
    pub(crate) fn sharing(readings: &Readings) -> LiveLets {
        LiveLets {
            as_written: LetsAsWritten::sharing(readings),
            ..Default::default()
        }
    }

    /// Moves to the context `k`, whose written `let`s are `lets`, by level and definition, lowest first. The first `same` are known to stand as they stood at the last move.
    pub(crate) fn move_to(
        &mut self,
        k: &KCxt,
        st: &mut Reader<'_, '_>,
        lets: &[(u32, TmId)],
        same: usize,
    ) {
        let (all, same) = (lets.len(), same.min(self.held.len()));
        for (nth, &(level, definition)) in lets.iter().enumerate().skip(same) {
            let value = k.value(st, k.lvl().0 - 1 - level);
            if !(self.held.get(nth)).is_some_and(|it| (it.0, it.1) == (level, value)) {
                self.make(st, (nth, Some((level, value, definition))));
            }
        }
        if self.held.len() > all {
            self.make(st, (all, None));
        }
    }

    /// How many moves have been made.
    pub(crate) fn moves(&self) -> usize {
        self.moves.len()
    }

    /// Makes the moves that `first` made before it had made `moves`, from where this table stands: so it holds the `let`s of `k`, which `first` held then.
    pub(crate) fn follow(&mut self, first: &LiveLets, moves: usize, st: &mut Reader<'_, '_>) {
        for nth in self.moves.len()..moves {
            self.make(st, first.moves[nth]);
        }
    }

    /// The table; `None` if it lists nothing.
    pub(crate) fn table(&self) -> Option<&Lets> {
        (!self.table.is_empty()).then_some(&self.table)
    }

    /// The levels and the entries that are held.
    pub(crate) fn held(&self) -> impl Iterator<Item = (u32, Val)> {
        (self.held.iter()).map(|it| (it.0, it.1))
    }

    /// Keeps the first `stay` of `held`, then adds `comes`.
    fn make(&mut self, st: &mut Reader<'_, '_>, (stay, comes): (usize, Option<Defined>)) {
        self.moves.push((stay, comes));
        if let Some(first) = self.held.get(stay) {
            self.table.leave_from(first.0);
            self.as_written.keep(stay);
            self.held.truncate(stay);
        }
        if let Some(comes) = comes {
            self.held.push(comes);
            self.as_written.add(st.ts, comes, true);
            list_a_let(st, &mut self.table, (comes.0, comes.1), true);
        }
    }
}

/// The written `let`s of a context by their definitions, for naming a term that is one of those, to the letter. A value that came through a solved blank, or was read back and
/// evaluated again, is made of other nodes than the `let`'s, so [`NamedLets`] misses it. Nothing is evaluated here: so the answer holds under every face and in every case in which the text is read.
#[derive(Default)]
pub(crate) struct LetsAsWritten {
    /// lowest first, each with its definition's head ([`head_of`]) if the `let` may be named
    held: Vec<(Defined, Option<u64>)>,
    /// by head: how many of `held` have it, and the levels of those whose definitions are to be read
    by_head: Map<u64, (u32, Vec<u32>)>,
    readings: Readings,
    /// by [`Reading::digest`]: the levels of the `let`s that may be named for a term with this digest
    by_reading: Map<u64, Vec<u32>>,
    /// the same by level
    listed: Map<u32, u64>,
    /// by [`Reading::open`]: the levels that are to be read again once it is solved. (Another `let` may stand at one by then, which is then only looked at again.)
    read_again: Map<Undetermined, Vec<u32>>,
    /// how much of `solved_order` and `levels_solved_order` has been held against `read_again`
    solved: (usize, usize),
}

/// A `let`'s level, entry and definition.
type Defined = (u32, Val, TmId);

/// What has been read, for all the places of one declaration.
pub(crate) type Readings = std::rc::Rc<std::cell::RefCell<Map<Defined, Reading>>>;

/// A `let`'s definition with its solved blanks filled in, and without annotations.
#[derive(Clone, Copy)]
pub(crate) struct Reading {
    /// of that term with every `let` written out; of the `let` itself if the term is too large
    digest: u64,
    /// whether the term has a head ([`head_of`])
    has_a_head: bool,
    /// a blank in it that was open, but not a hole
    open: Option<Undetermined>,
}

/// Describes a waiting comparison. The span is the hole whose goal lists its blank, if any.
type Describes<'d> =
    dyn FnMut(&mut Reader<'_, '_>, &Constraint, Option<Span>) -> crate::report::ConstraintRef + 'd;

/// A 64-bit digest by SipHash. Two terms with one digest are taken for one, so this is not our tables' hasher, which gives a run of zeros one digest at any length.
pub(super) fn digest_of(it: impl std::hash::Hash) -> u64 {
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
    BuildHasherDefault::<DefaultHasher>::default().hash_one(it)
}

/// A digest of the head of `t` and of how many eliminations stand on it, if `t` has one type wherever it stands: a definition, a variable, an eliminator or a type former that is
/// applied or projected from, or a function, record or path type. `t` stands under `under` binders of a term over `depth` variables.
fn head_of(ts: &Terms, mut t: TmId, depth: u32, under: u32) -> Option<u64> {
    let mut frames = 0u32;
    loop {
        t = match ts.get(t) {
            Tm::App(of, _) | Tm::Proj(of, _) => of,
            Tm::ExtApp(run) => ts.arg(run, 0),
            Tm::The(_, it) if frames == 0 => {
                t = it;
                continue;
            }
            Tm::Var(i) if frames > 0 => {
                let level = super::termmap::level_if_free(depth, under, i)?;
                return Some(digest_of((0u8, level, frames)));
            }
            Tm::Def(d, _) if frames > 0 => return Some(digest_of((1u8, d, frames))),
            Tm::DataTy(s, _) if frames > 0 => return Some(digest_of((2u8, s, frames))),
            Tm::Elim(s, _) if frames > 0 => return Some(digest_of((3u8, s, frames))),
            Tm::RecordTy(r, _) if frames > 0 => return Some(digest_of((4u8, r, frames))),
            Tm::RecTy(fields) if frames == 0 => return Some(digest_of((5u8, fields.len()))),
            Tm::Pi(..) if frames == 0 => return Some(6),
            Tm::Ext(..) if frames == 0 => return Some(7),
            Tm::Lam(_, body) if frames == 0 => {
                let of_a_call = matches!(ts.get(body), Tm::App(..));
                let head = of_a_call.then(|| head_of(ts, body, depth, under + 1))??;
                return Some(digest_of((8u8, head)));
            }
            _ => return None,
        };
        frames += 1;
    }
}

/// `t` without its annotations and with its own `let`s written out, as a graph.
pub(super) fn plainly<S: super::termmap::Steps>(ts: &Terms, s: &mut S, t: TmId) -> TmId {
    use super::termmap::{map_nodes_of_a_graph, map_vars_of_a_graph, shift_a_graph};
    s.step();
    map_nodes_of_a_graph(ts, s, t, true, &mut |s, _, node| match ts.get(node) {
        Tm::The(_, it) => Some(plainly(ts, s, it)),
        Tm::Let(_, _, it, body) => {
            let put = map_vars_of_a_graph(ts, s, body, &mut |s, under, i| match i.0.cmp(&under) {
                std::cmp::Ordering::Less => None,
                std::cmp::Ordering::Equal => Some(shift_a_graph(ts, s, it, under)),
                std::cmp::Ordering::Greater => Some(ts.add(Tm::Var(Ix(i.0 - 1)))),
            });
            Some(plainly(ts, s, put))
        }
        _ => None,
    })
}

impl LetsAsWritten {
    fn sharing(readings: &Readings) -> LetsAsWritten {
        LetsAsWritten {
            readings: readings.clone(),
            ..Default::default()
        }
    }

    /// The written `let`s of `cx`, in one pass over the context. Only those may be named of whose levels `fit` says yes.
    pub(crate) fn of(
        cx: &Cx,
        st: &Reader<'_, '_>,
        metas: &MetaCxt,
        fit: &dyn Fn(u32) -> bool,
    ) -> LetsAsWritten {
        let mut these = LetsAsWritten::sharing(&cx.postponed.readings);
        these.solved = (metas.solved_order.len(), metas.levels_solved_order.len());
        let written = cx.as_elaborated();
        for (level, value) in cx.written_lets(st) {
            let definition = written[level as usize]
                .definition
                .expect("a written `let` has a definition");
            these.add(st.ts, (level, value, definition), fit(level));
        }
        these
    }

    fn add(&mut self, ts: &Terms, it: Defined, may_be_named: bool) {
        let (level, _, definition) = it;
        // (a λ that names its variable in a call has one type)
        let typed = || match ts.get(definition) {
            Tm::Lam(_, body) => antt_text::print::free_indices(ts, body).0.contains(&0),
            _ => true,
        };
        let head = head_of(ts, definition, level, 0).filter(|_| may_be_named && typed());
        self.held.push((it, head));
        if let Some(head) = head {
            let (all, unread) = self.by_head.entry(head).or_default();
            *all += 1;
            unread.push(level);
        }
    }

    /// Keeps the first `stay`.
    fn keep(&mut self, stay: usize) {
        for ((level, ..), head) in self.held.split_off(stay).into_iter().rev() {
            if let Some((all, unread)) = head.and_then(|head| self.by_head.get_mut(&head)) {
                *all -= 1;
                unread.retain(|l| *l < level);
            }
            self.unlist(level);
        }
    }

    /// `t`, a term over `depth` variables that was read back in this context, with each part that has a head and is the definition of a `let` written as that `let`'s variable, if
    /// `fit` says yes of its level. But not the rest of a function type after an arrow: `N → N → N` does not become `N → T`. No step is counted.
    pub(crate) fn named_in(
        &mut self,
        (ts, metas): (&Terms, &MetaCxt),
        st: &mut Reader<'_, '_>,
        (t, depth): (TmId, u32),
        fit: &dyn Fn(u32) -> bool,
    ) -> TmId {
        if self.held.is_empty() {
            return t;
        }
        let (solved, levels) = (&metas.solved_order, &metas.levels_solved_order);
        let terms = solved[self.solved.0..].iter();
        let since = (terms.map(|m| Undetermined::Meta(*m)))
            .chain((levels[self.solved.1..].iter()).map(|p| Undetermined::Level(*p)));
        for it in since {
            for level in self.read_again.remove(&it).into_iter().flatten() {
                if let Some(head) = self.at(level).and_then(|it| it.1) {
                    self.by_head.entry(head).or_default().1.push(level);
                }
            }
        }
        self.solved = (solved.len(), levels.len());
        let (mut digests, mut asked, mut rests) = (Map::default(), Set::new(), Set::new());
        super::termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |_, under, node| {
            if let Tm::Pi(_, _, rest) = ts.get(node) {
                rests.insert(rest);
                if rests.contains(&node) {
                    return None;
                }
            }
            let head = head_of(ts, node, depth, under)?;
            self.by_head.get(&head).filter(|it| it.0 > 0)?;
            if asked.is_empty() {
                let mut named = Vec::new();
                super::derived::free_levels(ts, t, depth, &mut |l| named.push(l));
                self.read((ts, metas), named);
            }
            if asked.insert(head) {
                self.list_those_with(head, (ts, metas));
            }
            let of = (node, under, depth);
            let digest = self.digest((ts, metas), of, &mut digests, &mut None);
            let alike = self.by_reading.get(&digest)?.iter();
            let x = alike.filter(|l| fit(**l)).min()?;
            Some(ts.add(Tm::Var(Ix(depth - 1 - x + under))))
        })
    }

    /// Reads the definitions that have this head, and lists their `let`s by how they read.
    fn list_those_with(&mut self, head: u64, by: (&Terms, &MetaCxt)) {
        let unread = self.by_head[&head].1.clone();
        self.read(by, unread.clone());
        self.by_head.entry(head).or_default().1.clear();
        for level in unread {
            let reading = self.reading(level).expect("it has just been read");
            self.unlist(level);
            if reading.has_a_head {
                (self.by_reading.entry(reading.digest).or_default()).push(level);
                self.listed.insert(level, reading.digest);
            }
            if let Some(open) = reading.open {
                self.read_again.entry(open).or_default().push(level);
            }
        }
    }

    fn unlist(&mut self, level: u32) {
        let digest = self.listed.remove(&level);
        if let Some(alike) = digest.and_then(|it| self.by_reading.get_mut(&it)) {
            alike.retain(|l| *l != level);
        }
    }

    fn at(&self, level: u32) -> Option<(Defined, Option<u64>)> {
        let nth = self.held.binary_search_by_key(&level, |it| it.0.0);
        nth.ok().map(|nth| self.held[nth])
    }

    fn reading(&self, level: u32) -> Option<Reading> {
        self.readings.borrow().get(&self.at(level)?.0).copied()
    }

    /// Reads the definitions of the `let`s at `todo`, each after those that it names, unless a reading stands: one was made, and no blank that was open in it has been solved.
    fn read(&self, (ts, metas): (&Terms, &MetaCxt), mut todo: Vec<u32>) {
        let mut terms: Map<u32, Option<TmId>> = Map::default();
        while let Some(&level) = todo.last() {
            let stands = |it: Reading| match it.open {
                None => true,
                Some(Undetermined::Meta(m)) => metas.is_open(m),
                Some(Undetermined::Level(p)) => metas.level_solution(p).is_none(),
            };
            let read = self.reading(level).is_some_and(stands);
            let Some((it, _)) = self.at(level).filter(|_| !read) else {
                todo.pop();
                continue;
            };
            let Some(&plain) = terms.get(&level) else {
                let filled = metas.zonk_to_show_what_the_kernel_shows(ts, it.2);
                let plain =
                    super::termmap::visiting_at_most(metas.stack, super::SHOWN_STEPS, |s| {
                        plainly(ts, s, filled)
                    });
                plain
                    .inspect(|t| super::derived::free_levels(ts, *t, level, &mut |l| todo.push(l)));
                terms.insert(level, plain);
                continue;
            };
            let mut open = None;
            let digest = plain.map_or(digest_of(it), |t| {
                let known = &mut Map::default();
                self.digest((ts, metas), (t, 0, level), known, &mut open)
            });
            let has_a_head = plain.is_some_and(|t| head_of(ts, t, level, 0).is_some());
            let reading = Reading {
                digest,
                has_a_head,
                open,
            };
            self.readings.borrow_mut().insert(it, reading);
        }
    }

    /// A digest of the tree of a node under so many binders of a term over `depth` variables, binders' names apart, in which a `let`'s variable counts as its definition. The `let`s that it
    /// names have been read. `open` is set if a blank is open in a node that is not yet `known`.
    fn digest(
        &self,
        (ts, metas): (&Terms, &MetaCxt),
        (node, under, depth): (TmId, u32, u32),
        known: &mut Map<(TmId, u32), u64>,
        open: &mut Option<Undetermined>,
    ) -> u64 {
        let of = (node, under);
        let mut work = vec![(of, false)];
        while let Some(((node, under), seen_to)) = work.pop() {
            if known.contains_key(&(node, under)) {
                continue;
            }
            let children = ts.children_under(node).into_iter();
            let children = children.map(|(child, binds)| (child, under + binds));
            if !seen_to {
                work.push(((node, under), true));
                work.extend(children.map(|child| (child, false)));
                continue;
            }
            let mut solved = |l| {
                let l = ts.with_level(l, |l| metas.zonk_level(l));
                *open = open.or(metas.open_level_in(&l).map(Undetermined::Level));
                ts.level(l)
            };
            let mut levels = |ls: LevelArgs| -> Vec<_> {
                (0..ls.len())
                    .map(|k| solved(ts.level_arg_id(ls, k)))
                    .collect()
            };
            let own = match ts.get(node) {
                Tm::Var(i) => match super::termmap::level_if_free(depth, under, i) {
                    Some(level) => {
                        let its = self.reading(level);
                        *open = open.or(its.and_then(|it| it.open));
                        let digest = its.map_or_else(|| digest_of(level), |it| it.digest);
                        known.insert((node, under), digest);
                        continue;
                    }
                    None => digest_of(i),
                },
                Tm::Def(d, ls) => digest_of((d, levels(ls))),
                Tm::DataTy(s, ls) | Tm::Elim(s, ls) => digest_of((s, levels(ls))),
                Tm::RecordTy(r, ls) => digest_of((r, levels(ls))),
                Tm::PathCon(c, ls) => digest_of((c, levels(ls))),
                Tm::Type(l) => digest_of(solved(l)),
                Tm::Con(c, _) => digest_of(c),
                Tm::Proj(_, f) => digest_of(f),
                Tm::RecTy(fs) | Tm::Rec(fs) => {
                    digest_of((0..fs.len()).map(|k| ts.field(fs, k).0).collect::<Vec<_>>())
                }
                Tm::Meta(m) => {
                    let waits = metas.is_open(m) && !metas.is_hole(m);
                    *open = open.or(waits.then_some(Undetermined::Meta(m)));
                    digest_of(m)
                }
                it @ (Tm::CofSym(_) | Tm::Lit(_)) => digest_of(it),
                _ => 0,
            };
            let parts: Vec<u64> = children.map(|child| known[&child]).collect();
            let kind = std::mem::discriminant(&ts.get(node));
            known.insert((node, under), digest_of((kind, own, parts)));
        }
        known[&of]
    }
}

impl MetaCxt {
    /// What would fit the blanks that are left open goes into `sink`, which outlives the task.
    pub fn keep_waiting_in(&mut self, sink: StillWaiting) {
        self.tells_what_fits = sink.fits.borrow().is_some();
        self.still_waiting = Some(sink);
    }
}

/// `ty` over the bound entries of `cx`, and a proof for each thing that is assumed. A `let` is read as its value; `definitions` stay folded.
fn close_over(cx: &Cx, st: &mut Reader<'_, '_>, ty: Val, definitions: &[MetaId]) -> Closed {
    let (ts, n) = (st.ts, cx.lvl().0);
    let (mut doms, mut at, mut places) = (Vec::new(), Vec::new(), vec![0; n as usize]);
    let steps = cx
        .binder_steps()
        .filter(|_| cx.assumed.iter().all(|it| it.1 == 0));
    // (each right after the last variable that it mentions)
    let mut faces = Vec::new();
    for &(face, over) in &cx.assumed {
        for it in antt_text::copy::conjuncts(ts, face).into_iter().rev() {
            let mut place = 0;
            super::derived::free_levels(ts, it, over, &mut |l| place = place.max(l + 1));
            faces.push((place, it, over));
        }
    }
    faces.sort_by_key(|it| it.0);
    let mut faces = faces.into_iter().peekable();
    let moved = |st: &mut Reader<'_, '_>, t, over: u32, places: &[u32], kept: usize| {
        super::termmap::map_vars_of_a_graph(ts, st, t, &mut |_, under, i| {
            let place = places[super::termmap::level_if_free(over, under, i)? as usize];
            Some(ts.add(Tm::Var(Ix((kept as u32).saturating_sub(place + 1) + under))))
        })
    };
    let read = |st: &mut Reader<'_, '_>, v, over| {
        let how = crate::values::read::How {
            solved_except: Some(definitions),
            ..Unfolding::Nothing.into()
        };
        st.quote_as_a_graph(Q::new(over), v, how)
    };
    for l in 0..=n {
        while let Some((_, it, over)) = faces.next_if(|it| it.0 == l) {
            let it = moved(st, it, over, &places, doms.len());
            doms.push((ts.name("ψ"), ts.add(Tm::PrfType(it))));
            at.push(SpineAt::Prf);
        }
        if l == n {
            break;
        }
        let step = steps.as_ref().map(|all| all[l as usize]);
        let known = step.and_then(|it| it.closed.get().copied());
        let entry = known.unwrap_or_else(|| match cx.k.definition(st, l) {
            Some(_) => ClosedEntry::Defined,
            None => {
                let it = cx.k.lookup(st, n - 1 - l).expect("an entry");
                let dom = read(st, it.ty, n);
                ClosedEntry::Bound(it.name, moved(st, dom, n, &places, doms.len()))
            }
        });
        step.inspect(|it| _ = it.closed.set(entry));
        if let ClosedEntry::Bound(name, dom) = entry {
            places[l as usize] = doms.len() as u32;
            at.push(match ts.get(dom) {
                Tm::PrfType(_) => SpineAt::Prf,
                _ => SpineAt::Var(l),
            });
            doms.push((name, dom));
        }
    }
    let (arity, cod) = (doms.len(), read(st, ty, n));
    let cod = moved(st, cod, n, &places, arity);
    Closed {
        ty_tm: (doms.iter().rev()).fold(cod, |t, &(x, dom)| ts.add(Tm::Pi(x, dom, t))),
        arity,
        at,
        depth: n,
    }
}

impl Closed {
    /// The type beneath the telescope.
    fn codomain(&self, ts: &Terms) -> TmId {
        self.peeled(ts).1
    }
}
