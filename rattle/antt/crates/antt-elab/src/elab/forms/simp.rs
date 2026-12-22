// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `simp` finds, as data and in words.

pub mod reify;

use super::*;

antt_elab::shaped! {
/// What the code of this file finds: what `search` finds, what `search` and `simp` find alike of an entry of their lists, what `simp` finds of its list, that what it is to rewrite is not
/// determined, that its rounds go on for ever, that they have rewritten nothing, and that the kernel refuses what they give. Whose call it was: [`antt_elab::matter::ByATactic::tactic`]. (What `simp` and `rw` find alike by this file's `closed`: [`super::Finding`].)
pub enum Finding of a tactic {
    /// `simp` rewrote nothing: at each place where an equation could be applied, the kernel refused what would be rewritten. The first such refusal is told. The error's place is the term that the kernel
    /// blames, or else the call.
    AppliesOnlyWhereTheKernelRefuses = "simp-applies-only-where-the-kernel-refuses" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
        /// the equations, each once
        could_apply: Vec<Entry>,
        rewrites: Rewritten,
        refusal: Box<KernelsRefusal>,
        line: Box<RefusedLine>,
    },
    /// `simp`: the type of an entry of the list ends in a path over a line of types that varies, and `simp` rewrites by a path whose two ends lie in one type. The error's place is the list.
    EntryLiesOverALineThatVaries = "simp-entry-lies-over-a-line-that-varies" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    /// `simp`: the type of an entry of the list ends in a path type that does not show both its ends. The error's place is the list.
    EntryShowsNotBothEnds = "simp-entry-shows-not-both-ends" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    /// `search`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    GoalIsNotDetermined = "search-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `assumption`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    AssumptionWaits = "assumption-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `assumption`: no listed term, no hypothesis and no field of one has the type of a part of the goal.
    NotAtHand = "assumption-not-at-hand" in NoProofFound, NothingFound {
        /// that part, under the variables that the goal binds around it
        left: ShownTerm,
        /// the next such parts, likewise
        also_left: Vec<ShownTerm>,
        /// whether more were found than are named
        and_more: bool,
        /// what the walk over the fields could not look into
        fields: NotLookedInto,
        /// the first part, if the call cannot build it from its fields
        shut: Option<Box<Shut>>,
    },
    /// `reify`: the goal, or the type of a variable that it names, is not determined yet. The elaborator's own refusal says which unknown is open.
    ReifyWaits = "reify-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `reify`: an entry of the list is no bare name of a constructor whose one field is a number, or the second such of one type. The error's place is the entry.
    NoConstructorForAtoms = "reify-no-constructor-for-atoms" in TacticRefused, EntryUnusable { entry: Quoted },
    /// `reify`: the goal is no record of data and of paths that tell each of them.
    OutsideWhatReifyTakes = "reify-goal-is-outside-its-fragment" in TacticRefused, CallIllFormed { why: Box<reify::Outside> },
    /// `reify`: the clauses of two constructors read a part of a path's right end, and neither is the more special.
    TwoClausesRead = "reify-two-clauses-read-a-term" in TacticRefused, CallIllFormed {
        both: Vec<NamedItem>,
        /// that part, unless it stands under a binder that it names
        term: Option<ShownTerm>,
    },
    /// `reify`: with what was found, the two ends of a path are not equal.
    PathDoesNotHold = "reify-path-does-not-hold" in NoProofFound, NothingFound { path: ShownTerm },
    /// `reify`: no clause reads a part of a path's right end, and it cannot be an atom.
    NothingReads = "reify-nothing-reads-a-term" in NoProofFound, NothingFound {
        term: ShownTerm,
        /// the type of expressions of which the list names no constructor; `None`: the values are given, and do not hold the term
        no_atoms_of: Option<ShownTerm>,
        /// the constructors whose clauses are not used
        not_used: Vec<NamedItem>,
        /// a constructor whose clause hands an expression to no evaluator that unfolds here
        not_evaluated: Option<NamedItem>,
        /// a look-up of atoms names a field of the goal, and is not stuck on it
        look_up_is_shut: bool,
    },
    /// `hlevel`: the goal is not determined yet. The elaborator's own refusal says which unknown is open.
    LevelIsNotDetermined = "hlevel-goal-is-not-determined" in RewriteUndetermined, NotDeterminedYet { refusal: HeldMessage },
    /// `hlevel`: the goal is no `IsProp T`, `IsSet T`, `Discrete T` or path, and no entry of the list ends as it does.
    GoalSaysNoLevel = "hlevel-goal-says-no-level" in TacticRefused, CallIllFormed { goal: ShownTerm },
    /// `hlevel`: no hypothesis, no entry of the list and no rule proves a part of the goal.
    NoEvidence = "hlevel-no-evidence" in NoProofFound, NothingFound {
        /// the statement that is left, under the variables that the goal binds around it
        left: ShownTerm,
        /// a rule has a premise on other terms than its goal's, and that was not at hand
        a_way_was_cut: bool,
        /// that rule, if it is an entry of the list; else it is a hypothesis
        at: Option<Box<Entry>>,
        /// `left` speaks, as it is written, of a data type that is declared with an index or a path constructor
        of_no_plain_type: bool,
    },
    /// `simp`: its rounds go on for ever, or are taken to (spec §4.13, "What goes on for ever"), by the equations that `how` names.
    GoesOnForEver = "simp-goes-on-for-ever" in RewriteUndetermined, EntryUnusable { how: Box<ForEver> },
    /// `simp`: the kernel refuses what a round of rewriting gives. The error's place is the term that the kernel blames, or else the call.
    KernelRefusesARound = "simp-kernel-refuses-a-round" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
        /// the equations that were applied in the round, each once
        by: Vec<Entry>,
        gives: Gives,
        refusal: Box<KernelsRefusal>,
        line: Box<RefusedLine>,
    },
    /// `simp`: no entry of the list is an equation: none has a type that ends in a path, or in a pair of converse functions. The error's place is the list.
    ListHasNoEquation = "simp-list-has-no-equation" in RewriteNeedsPath, CallIllFormed,
    /// `search`: the mark `←` stands on an entry whose type ends in no path. The error's place is the entry, or the name of the set that brought it. (No word shows the entry.)
    MarkOnWhatEndsInNoPath = "search-mark-on-what-ends-in-no-path" in RewriteNeedsPath, EntryUnusable { entry: Box<Entry> },
    /// `simp`: the mark `←` stands on an entry in whose type it reads no path and no pair of converse functions. The error's place is the entry, or the name of the set that brought it.
    MarkOnNoEquation = "simp-mark-on-no-equation" in RewriteNeedsPath, EntryUnusable {
        entry: Box<Entry>,
        /// none, if the type has levels of the entry's own
        its_type: Option<ShownTerm>,
    },
    /// `simp` rewrote nothing, though parts of what it was to rewrite look like instances of equations of the list: each such equation is told with why it was not applied.
    NoEquationApplies = "simp-no-equation-applies" in RewriteNoOccurrence, NothingFound { none: Box<NoneApplied> },
    /// `simp` rewrote nothing: no part of what it was to rewrite looks like an instance of an equation of the list.
    NoInstance = "simp-no-instance" in RewriteNoOccurrence, NothingFound { looked: Box<LookedIn> },
    /// `search` found no proof, and met no bound: a deeper search would find nothing either.
    NoProof = "search-no-proof" in NoProofFound, NothingFound { searched: Box<Searched> },
    /// `search` found no proof, and not every way was tried: it stopped at a bound.
    NoProofWithinItsBounds = "search-no-proof-within-its-bounds" in NoProofFound, BoundMet { met: Met, searched: Box<Searched> },
    /// `simp`: the side of an entry of the list that is to be found is a bare variable, one of the arguments that the entry leaves open, which everything fits: `simp` would apply it to its own result for
    /// ever. Two sorts of entry are passed over for it, and this is found of the first such only if the list then holds no equation: one with no mark `←` that `simp` may also fill an argument with, and one
    /// whose type ends in a pair of converse functions. Of any other it is found at once. The error's place is the list. Which side is to be found is not kept but as the mark in `entry.written`. (`rw` finds the
    /// like of its one equation: `rw-side-to-find-is-a-bare-variable`.)
    SideToFindIsABareVariable = "simp-side-to-find-is-a-bare-variable" in RewriteUndetermined, EntryUnusable { entry: Box<Entry>, entry_is: EntryIs },
    /// `simp`: what it is to rewrite is not determined yet. The elaborator's own refusal says which unknown is open.
    WhatItRewritesIsNotDetermined = "simp-what-it-rewrites-is-not-determined" in RewriteUndetermined, NotDeterminedYet { rewrites: Rewritten, refusal: HeldMessage },
}
}

antt_elab::shaped! {
/// What a round of `simp` gives.
pub enum Gives {
    /// a function from a proof of what is left to a proof of what stood, or back: a round of lemmas that end in `A ↔ B`
    AFunction,
    /// a line of types from what stood to what is left
    ALineOfTypes,
}
}

antt_elab::shaped! {
/// A line of types, or a function, that the kernel refused.
pub struct RefusedLine {
    /// its binder; none where it is shown whole
    pub beneath: Option<BinderOfALine>,
    /// its body, beneath the binder; or the whole of it
    pub shown: ShownTerm,
}
}

antt_elab::shaped! {
/// The binder of a [`RefusedLine`].
pub struct BinderOfALine {
    /// the name by which it is shown
    pub name: NamedItem,
    pub a_dimension: bool,
}
}

impl RefusedLine {
    /// Its binder after `over`, if it has one, and then what is shown.
    pub(crate) fn word(&self, over: &'static str, to: &mut Wording) {
        if let Some(binder) = &self.beneath {
            to.words(over);
            match binder.a_dimension {
                true => to.words("`(").name(&binder.name).words(" : 𝕀)`"),
                false => to.words("`").name(&binder.name).words("`"),
            };
        }
        to.words(": `").term(&self.shown).words("`");
    }
}

antt_elab::shaped! {
/// What an entry is whose side that is to be found is a bare variable ([`Finding::SideToFindIsABareVariable`]): what to do instead goes by it.
pub enum EntryIs {
    /// the bare name of a constructor, of a path
    AConstructor,
    /// the bare name of a definition, or any other term
    ADefinitionOrATerm,
    /// a lemma whose type ends in a pair of converse functions, `(A → B) × (B → A)`
    ConverseFunctions,
}
}

antt_elab::shaped! {
/// An entry of a tactic's list, or a member of a set that the list names. (Its place in the text is not kept. The tactics hold an entry's text and not its place once the list is read; and
/// a refusal that is about one entry stands at that entry.)
pub struct Entry {
    /// The entry as messages write it: its text in the list, with its mark, cut after 60 bytes. Of a set's member, which is written nowhere in the call: as the call could write it.
    pub written: Quoted,
    /// The declaration that the entry names, with its whole name and its module, if the entry is the bare name of a definition or of a constructor. `None` of any other term: an application, a
    /// variable, a `where`-bound function. It is spelled by the last part of its name, and whether a text can write that where the call stands is not asked: so `is_out_of_reach()` is never set.
    /// Go by `whole()`. The item may be private to another module, so a text that writes its whole name need not be admitted.
    pub item: Option<NamedItem>,
    /// The set that brought the entry, as its name is written in the list, cut after 60 bytes. `None` of an entry that the list writes itself, whether or not a set of the list holds it too.
    /// (A refusal that is made while the list is being read goes by what was read so far: there an entry has the set that brought it, though the list writes it further on. So it has in what `simp` finds of its
    /// list, since `simp` goes by the first mention of a name.)
    pub brought_by: Option<Quoted>,
}
}

antt_elab::shaped! {
/// The bound for which `search` did not try every way.
pub enum Met {
    /// a branch came to be as many lemmas deep as the call lets it ([`Searched::depth`]), with lemmas still to try
    Depth,
    /// the call's count was spent ([`Searched::fits`])
    Count {
        /// Where a search kept unknowns: what each way of closing a premise that holds one takes of the count. A lemma that fits takes 1.
        a_way_takes: Option<u32>,
    },
    /// neither `depth` nor `fits`: one of the later searches, the walk over the fields or a tactic that `search` asks broke off or was cut short ([`Searched::passes`] says which), or was left to a part's parts, or the call's `parts n` left a record whole
    OfALaterSearch,
    /// `grind`, which the call asked, ran on in one computation and was broken off
    ByGrind,
}
}

antt_elab::shaped! {
/// What `search` had come to when it found no proof.
pub struct Searched {
    pub goal: ShownTerm,
    /// how many lemmas deep a branch may go, in each of the searches: the call's `depth n`, or the default
    pub depth: u32,
    /// how many lemmas may fit, in each of the searches: the call's `fits n`, or the default
    pub fits: u32,
    /// the call has a list
    pub has_a_list: bool,
    /// The rules that fit the goal as it stands. A premise of each was left unproved; or, under a bound of 0, none was applied.
    pub fitting: Vec<Fitting>,
    /// those were sought, which the run for advice does
    pub sought_what_fits: bool,
    /// If none fits: the lemmas of the list that take arguments and end in the relation in which the goal ends, if they are at most three. (Not of a path.)
    pub end_alike: Vec<Entry>,
    /// the lemmas that the searches took only at listed terms, since such a term fits an argument of a record type (`omega` and `grind` get them whole)
    pub at_listed_terms: Vec<Entry>,
    /// of a goal that is itself a record or a pair: the fields of which no search found a proof, each looked for by itself
    pub fields_left_unproved: Vec<NamedItem>,
    /// the goal as it is shown shows a stuck eliminator as the call that the author wrote, where a tactic sees no call
    pub shows_a_call_that_was_read: bool,
    /// some lemma of the list is a bare name, so that one could give it its arguments
    pub lists_a_bare_name: bool,
    /// the goal, or the part of it that was left, is written as a function type, whose binders the searches have entered
    pub entered_the_goal: bool,
    /// the goal, or the part of it that was left, if the call cannot build it from its fields
    pub shut: Option<Shut>,
    /// what was tried after the first search, in the order in which it was tried
    pub passes: Vec<Pass>,
}
}

antt_elab::shaped! {
/// A rule that fits the goal of a `search`.
pub enum Fitting {
    /// a hypothesis that is a function
    Hypothesis { shown: ShownTerm },
    /// a lemma of the list or of one of its sets
    Lemma {
        entry: Entry,
        /// The lemma as a term where the call stands. `None` of a constructor, which is told as the list writes it and not as the function that it is taken for.
        shown: Option<ShownTerm>,
    },
    /// the constructor of the goal's own type, a record or a pair
    TheGoalsConstructor,
    /// the congruence of the constructor at both ends of the goal, a path
    TheConstructorsCongruence,
    /// the goal rewritten by the list's equations
    Rewriting,
}
}

antt_elab::shaped! {
/// How a search that may take only so many steps ended, if it found no proof.
pub enum Ended {
    /// it found nothing
    FoundNothing,
    /// it broke off after so many steps
    BrokeOff { after: u64 },
}
}

antt_elab::shaped! {
/// One thing that `search` tried after its first search had found nothing (spec §4.13, "`search`"), with what it came to. Each is tried only where it can add something, so a refusal lists few.
pub enum Pass {
    /// `grind`, asked because the list holds `omega`'s set
    Grind {
        /// its refusal, whole, with its own matter
        refusal: HeldMessage,
        /// the kernel has checked the values at which it says that the goal fails
        checked: bool,
    },
    /// a search in which a rule may keep an unknown: an argument that the goal does not show
    WithUnknowns,
    /// `omega`, asked at the call's own goal, since the list holds its set
    Omega { came_to: ByOmega },
    /// a search with the fields of the hypotheses and of the listed terms that are records
    WithFields {
        /// how many fields there are. With none, no search was made.
        tried: usize,
        /// It broke off after so many steps; or the search with fields and unknowns did.
        broke_off_after: Option<u64>,
        /// the first field that is a function and is not itself listed: such a one is no rule
        a_function: Option<ShownTerm>,
        not_looked_into: NotLookedInto,
    },
    /// a search with the matcher's second reading, which goes under binders; it takes no field
    UnderBinders { ended: Ended },
    /// a search with the fields and with unknowns. (If it broke off, [`Pass::WithFields`] says so.)
    WithFieldsAndUnknowns,
    /// a search in which a record or a pair is proved by its fields
    BuildingRecords { ended: Ended },
    /// a search with what the listed lemmas of one premise yield, run forward from the hypotheses, the listed terms and the fields
    Forward {
        /// how many facts they yielded
        yielded: usize,
        /// `None`: they yielded nothing, and no search was made
        ended: Option<Ended>,
        /// the walk that ran them forward stopped before it had run them all
        walk_stopped_at: Option<WalkStoppedAt>,
    },
    /// a fact that a lemma yielded forward was left out, since one look at it took too many steps
    AFactLeftOut {
        /// the first such lemma
        lemma: Entry,
    },
    /// a search in which each premise that shows an argument which the goal does not show is looked to in its turn
    EveryPremise { ended: Ended },
    /// a search in which a path between two applications of one constructor is proved by its arguments' paths
    Congruence { ended: Ended },
    /// a search in which a goal that nothing else proves is rewritten by the list's equations
    Rewriting {
        ended: Ended,
        /// the first few of the list's equations, each once
        equations: Vec<Entry>,
        /// how many more there are
        more_equations: usize,
        /// rewritings that were stopped, each kind once
        stopped: Vec<RewritingStopped>,
        /// the first few premises for want of which an equation that fits was not applied
        wanted: Vec<Wanted>,
        /// how many more there are
        more_wanted: usize,
        /// what the call's own goal was rewritten to
        rewritten_to: Option<ShownTerm>,
    },
    /// congruence closure, asked at the call's own goal
    Closure { came_to: ByTheClosure },
    /// a search for a proof of an empty type, from which any goal follows: made where something in reach is one or ends in one
    AnEmptyType { ended: Ended },
    /// each part of the goal, a record or a pair, searched for by itself, as the call's own goal is
    ItsParts { came_to: OfItsParts },
}
}

antt_elab::shaped! {
/// What came of searching for each part of a goal by itself, if that gave no proof.
pub enum OfItsParts {
    /// No proof was found of a part: the first such. Of its searches only this much is kept; `search` written at that part tells the rest.
    Left {
        /// the fields that lead from a proof of the goal to the part, from the outside in
        path: Vec<NamedItem>,
        /// the part's type
        part: ShownTerm,
        /// the bound that the part's searches met, if they met one
        met: Option<Met>,
        /// what `omega` came to at the part, if it was asked
        by_omega: Option<ByOmega>,
        /// what congruence closure came to at the part, if it was asked
        by_the_closure: Option<ByTheClosure>,
    },
    /// the steps that the parts may take together were spent
    BrokeOff {
        /// how many steps that is
        after: u64,
        /// the part that was not begun, by the fields that lead to it
        before: Vec<NamedItem>,
    },
}
}

antt_elab::shaped! {
/// What `omega` came to when `search` asked it.
pub enum ByOmega {
    /// the goal is none that it reads
    GoalIsNotRead,
    /// It found no proof. Its refusal, whole: with its own matter, an `omega::Finding`. The sentence quotes what it found, and not its advice.
    Refused { refusal: HeldMessage },
    /// it was given up after so many steps, which is what `search` gives it
    GivenUp { after: u64 },
    /// one computation in it ran on, so it was broken off
    RanToTheCeiling,
}
}

antt_elab::shaped! {
/// What congruence closure came to when `search` asked it.
pub enum ByTheClosure {
    /// The goal is no path between terms of one type, or something in it is open, or there is no equation. (No word says so.)
    NothingToGoBy,
    /// the goal's two sides are apart at the end
    DoesNotJoinTheSides {
        /// its small share of computing has left something out, so that `cc` would compute more, or the laws of constructors were broken off
        cut_short: bool,
    },
    /// the equations join the goal's sides, and the kernel takes no proof that is read off
    NoProofIsWellTyped,
}
}

antt_elab::shaped! {
/// Where the walk that runs lemmas forward stopped.
pub enum WalkStoppedAt {
    /// at the call's depth
    Depth,
    /// at its count of facts
    Count,
    /// at its count of steps
    Steps,
}
}

antt_elab::shaped! {
/// Where a `simp` that rewrote nothing has looked.
pub struct LookedIn {
    pub rewrites: Rewritten,
    /// the goal, or the hypothesis's type
    pub whole: ShownTerm,
    pub of_iff: OfIff,
}
}

antt_elab::shaped! {
/// How many of a list's equations end in `A ↔ B`. Those are tried at fewer places than the others.
pub enum OfIff {
    /// none does
    NoEquation,
    /// some do, and some do not
    SomeEquations,
    /// all do
    EveryEquation,
}
}

antt_elab::shaped! {
/// What a `simp` found where equations of its list may fit, and none was applied.
pub struct NoneApplied {
    pub looked: LookedIn,
    /// In the order in which they were met; never empty. An entry can stand here more than once: with another reason, or where it gives several equations.
    pub not_applied: Vec<NotApplied>,
    /// A definition or an axiom that the list names has fitted nothing as a lemma, and cannot be opened where the call stands either: the refusal to open it. (Told here only where an argument was not supplied. Else it is the call's refusal.)
    pub besides: Option<HeldMessage>,
}
}

antt_elab::shaped! {
/// An equation of the list that may fit a part, and was not applied.
pub struct NotApplied {
    pub entry: Entry,
    pub why: WhyNot,
}
}

antt_elab::shaped! {
/// Why an equation was not applied at a part that it may fit.
pub enum WhyNot {
    /// it would leave the part as it is written
    WouldLeaveItAsWritten,
    /// it permutes or repeats its variables, and would not make the term smaller
    WouldNotMakeItSmaller,
    /// the match does not settle one of its arguments (most often a side condition), and nothing supplies that argument
    ArgumentNotSupplied {
        /// the argument's type; `None` if that mentions a variable which is bound inside what is rewritten
        of_type: Option<ShownTerm>,
        /// the bounds that cut a search for it short, each once
        cut_short_by: Vec<BoundMet>,
        /// a numeral stood where the equation has a constructor, which `simp` does not read so
        at_a_numeral: bool,
        /// a field of a hypothesis that has the argument's type
        a_field_has_it: Option<FieldToList>,
    },
    /// neither the part nor a listed record shows one of its level parameters
    LevelNotShown,
    /// of a congruence: the part does not show one of its arguments
    ArgumentOfACongruenceNotShown,
    /// of a congruence: applied to what the part beneath it becomes, it is ill typed
    CongruenceDoesNotTakeTheResult,
    /// what stands at the part for one of its arguments could not be confirmed to have that argument's type
    ArgumentNotOfItsType,
    /// with the arguments that the list settled for it the instance is ill typed
    IllTypedAsSettled {
        /// the listed terms that settled them, as they are written, each once; perhaps none
        by: Vec<Quoted>,
    },
}
}

antt_elab::shaped! {
/// A field of a hypothesis that is a pair or a record, or of such a field. `simp` takes no hypothesis apart, but the list can name the field.
pub struct FieldToList {
    pub field: ShownTerm,
    /// how the list can write it
    pub written: Quoted,
}
}

antt_elab::shaped! {
/// The bound that cut short a search for the proof of a side condition, of `simp`'s or of `rw`'s.
pub enum BoundMet {
    /// a branch came to be `most` deep, with more still to try
    Depth { most: u32 },
    /// `most` had fitted
    Count { most: u32 },
}
}

antt_elab::shaped! {
/// How the rounds of a rewriting go on for ever (spec §4.13, "What goes on for ever"). The first two are seen: a round begins with the goal that an earlier round began with. The other two are rules of thumb: the rounds are stopped
/// without proof that they would never end.
pub enum ForEver {
    /// the equations undo one another
    UndoOneAnother {
        /// The entries whose equations were applied since the earlier round, in the order in which they were applied, each text once. There may be one only: an entry can give several equations. Of two entries whose texts are cut
        /// to the same 60 bytes only the first is here.
        entries: Vec<Entry>,
    },
    /// one equation does it alone: what it rewrites a term to computes back to that term
    ComputesBack { entry: Entry },
    /// the equation has rewritten a term to one that contains that same term, and then that copy too, `rounds` rounds in a row
    PutsItsOwnTermBack { entry: Entry, rounds: usize },
    /// what the equation rewrites a term to holds an instance of the side that it rewrites, whatever its arguments are, and it has been applied to its own result `rounds` rounds in a row
    FitsItsOwnResult { entry: Entry, rounds: usize },
}
}

antt_elab::shaped! {
/// Why the rewriting of a goal of `search`'s was stopped, and the goal left as it stood.
pub enum RewritingStopped {
    /// it had made as many rounds as one rewriting may make
    AfterItsRounds { rounds: usize },
    /// it would never end, or is taken not to
    WouldNeverEnd { why: ForEver },
}
}

antt_elab::shaped! {
/// An equation of the list fits a part of a goal, and was not applied there for want of a premise.
pub struct Wanted {
    pub equation: Entry,
    /// the goal that it fits a part of, if that is not the call's own: one that the search came to
    pub fits_a_part_of: Option<ShownTerm>,
    /// the premise of which no proof was found
    pub premise: ShownTerm,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        let entries = |to: &mut Wording, entries: &[Entry]| {
            to.list(entries, ", ", |to, entry| {
                to.words("`").quoted(&entry.written).words("`");
            });
        };
        match self {
            // (in this and the next, the kernel's reason comes first: every surface cuts a long message at its end, and the line can be long)
            Finding::AppliesOnlyWhereTheKernelRefuses {
                could_apply,
                rewrites,
                refusal,
                line,
            } => {
                to.words("`simp` could apply ");
                entries(to, could_apply);
                to.words(" in ").words(rewrites.in_words());
                to.words(" only where the kernel refuses what is rewritten (as it does where the type of something beside the place depends on the place): ");
                refusal.sentence(to);
                refusal.whose_and_then(to);
                to.words("The line of types that the kernel refused");
                line.word(", beneath ", to);
            }
            Finding::KernelRefusesARound {
                by,
                gives,
                refusal,
                line,
            } => {
                let (what, it, over) = match gives {
                    Gives::AFunction => (
                        "function, from a proof of what is left to a proof of what stood (or back, for `simp L at h`),",
                        "The function",
                        ", of ",
                    ),
                    Gives::ALineOfTypes => ("line of types", "The line", ", beneath "),
                };
                to.words("`simp`: the kernel refuses the ").words(what);
                to.words(" that rewriting by ");
                entries(to, by);
                to.words(" gives: ");
                refusal.sentence(to);
                refusal.whose_and_then(to);
                to.words(it);
                line.word(over, to);
            }
            Finding::EntryLiesOverALineThatVaries { entry } => {
                to.words("`simp` needs homogeneous paths `a ≡ b` (both ends in one type), and the entry `");
                to.quoted(&entry.written).words("` ends in a path over a line of types that varies: transport with `coe`/`com` and a line of types that you write yourself");
            }
            Finding::EntryShowsNotBothEnds { entry } => {
                to.words("`simp`: the entry `").quoted(&entry.written);
                to.words("` does not end in a path `a ≡ b` with both its ends");
            }
            Finding::GoalIsNotDetermined { refusal } => {
                to.words("`search`: ").held(refusal).words(
                    ". `search` needs the goal fully determined before it looks for a proof",
                );
            }
            Finding::LevelIsNotDetermined { refusal } => {
                to.words("`hlevel`: ")
                    .held(refusal)
                    .words(". `hlevel` needs the goal fully determined");
            }
            Finding::GoalSaysNoLevel { goal } => {
                to.words("`hlevel` proves `IsProp T`, `IsSet T`, `Discrete T`, `Dec (a ≡ b)`, a path, or a statement in which an entry of its list ends. The goal is `")
                    .term(goal)
                    .words("`");
            }
            Finding::AssumptionWaits { refusal } => {
                to.words("`assumption`: ")
                    .held(refusal)
                    .words(". `assumption` needs the goal fully determined");
            }
            Finding::ReifyWaits { refusal } => {
                to.words("`reify`: ")
                    .held(refusal)
                    .words(". `reify` waits until that is known");
            }
            Finding::NoConstructorForAtoms { entry } => {
                to.words("`reify`: `")
                    .quoted(entry)
                    .words("` is no name of a constructor for atoms, which has one field, a number; or its type has one in the list already");
            }
            Finding::OutsideWhatReifyTakes { why } => {
                to.words("`reify`: ").clause(&**why);
                to.words(". It proves a record of expressions, perhaps a list of values, and paths `run … e ≡ t`, one for each expression");
            }
            Finding::PathDoesNotHold { path } => {
                to.words("`reify`: `").term(path);
                to.words("` does not hold by `refl` with what was found");
                (to.advice_that_may_not_bear()).words("prove that path apart");
            }
            Finding::TwoClausesRead { both, term } => {
                to.words("`reify`: the evaluator's clauses for `");
                to.name(&both[0]).words("` and `").name(&both[1]);
                match term {
                    Some(term) => to.words("` both read `").term(term).words("`"),
                    None => to.words("` both read a part of the goal"),
                };
                to.words(", and neither is a special case of the other");
                to.advice_that_may_not_bear()
                    .words("keep the operations from unfolding here, or write the expression");
            }
            Finding::NothingReads {
                term,
                no_atoms_of,
                not_used,
                not_evaluated,
                look_up_is_shut,
            } => {
                to.words("`reify`: no clause of the evaluator reads `")
                    .term(term);
                match no_atoms_of {
                    None => to.words(
                        "`, and it is not among the values that could be read off for atoms",
                    ),
                    Some(ty) => (to
                        .words("`, and the list names no constructor of `")
                        .term(ty))
                    .words("` for atoms"),
                };
                for (n, constructor) in not_used.iter().enumerate() {
                    to.words(if n == 0 { reify::NOT_USED[0] } else { ", `" });
                    to.name(constructor).words("`");
                }
                if !not_used.is_empty() {
                    to.words(reify::NOT_USED[1]);
                }
                if *look_up_is_shut {
                    to.words(". The clause for atoms names a field of the goal, but is no look-up in it that computes here");
                    (to.advice_that_may_not_bear())
                        .words("the clause has to be the look-up alone; if it is, name the look-up in the `unfolding` line");
                } else if let Some(constructor) = not_evaluated {
                    to.words(". The clause for `").name(constructor);
                    to.words("` hands an expression to no evaluator that unfolds here");
                    (to.advice_that_may_not_bear())
                        .words("name that evaluator in the `unfolding` line");
                }
            }
            Finding::NotAtHand {
                left,
                also_left,
                and_more,
                fields,
                shut,
            } => {
                to.words("`assumption`: nothing at hand has the type `");
                to.term(left).words("`");
                for part in also_left {
                    to.words(", nor `").term(part).words("`");
                }
                if *and_more {
                    to.words(", nor that of some further part");
                }
                if let Some(shut) = shut {
                    to.clause(&**shut);
                }
                fields.say(to, ". ", "");
                to.advice_that_may_not_bear()
                    .words(match also_left.is_empty() {
                        true => "list a term of that type",
                        false => "list a term of each type",
                    })
                    .words(", with its arguments and levels written; to apply lemmas, or to prove a record whose later fields depend on earlier ones, call `search`");
            }
            Finding::NoEvidence {
                left,
                a_way_was_cut,
                at,
                of_no_plain_type,
            } => {
                to.words("`hlevel`: nothing proves `").term(left).words("`");
                if *of_no_plain_type {
                    to.words(
                        ". It takes no data type apart whose declaration has an index or a path constructor",
                    );
                }
                if *a_way_was_cut {
                    to.words(". Not every way was tried: ");
                    match at {
                        Some(entry) => to.words("`").quoted(&entry.written).words("`"),
                        None => to.words("a hypothesis"),
                    };
                    to.words(" has a premise on other terms than its goal's. That might lead on for ever, so the premise must be at hand: state it as a lemma, and list it");
                }
                // (what is left is to be read first)
                to.advice_that_may_not_bear().words(
                    "list a lemma or a term that proves what is left, `hlevel (lemma)`, or bind a hypothesis that does",
                );
            }
            Finding::GoesOnForEver { how } => {
                // (two of the clauses begin with the tactic's name themselves)
                if let ForEver::PutsItsOwnTermBack { .. } | ForEver::FitsItsOwnResult { .. } = **how
                {
                    to.words("`simp`: ");
                }
                to.clause(&**how);
            }
            Finding::ListHasNoEquation => {
                to.words("`simp` needs an equation in its list: none of these entries has a type that ends in a path `a ≡ b`, or in a pair of converse functions `(A → B) × (B → A)`");
            }
            Finding::MarkOnWhatEndsInNoPath { .. } => {
                to.words("`←` turns an equation round, and the type of this entry ends in no path `a ≡ b`. `search` applies a lemma as it is stated; the mark counts only where it rewrites a goal by the list's equations");
            }
            Finding::MarkOnNoEquation { its_type, .. } => {
                to.words("`←` turns an equation round, and `simp` finds none in this entry's type");
                if let Some(its_type) = its_type {
                    to.words(", `").term(its_type).words("`");
                }
                to.words(". If the type hides one, state it as `a ≡ b` or `A ↔ B`, or name what hides it in an `unfolding` line; else leave the mark out");
            }
            Finding::NoEquationApplies { none } => none.word(to),
            Finding::NoInstance { looked } => {
                let whole = looked.rewrites.in_words();
                to.words("`simp` found no instance of an equation of the list ");
                if let OfIff::EveryEquation = looked.of_iff {
                    to.words("where it is tried in ").words(whole).words(" `");
                    to.term(&looked.whole).words("`");
                } else {
                    to.words("in ").words(whole).words(" `").term(&looked.whole);
                    to.words("`. `simp` looks at what that computes to: a term that the print shows may have computed away");
                }
                looked.where_an_iff_is_tried(to);
            }
            Finding::NoProof { searched } => searched.say(None, to),
            Finding::NoProofWithinItsBounds { met, searched } => searched.say(Some(met), to),
            Finding::SideToFindIsABareVariable { entry, entry_is } => {
                let written = &entry.written;
                to.words("`simp`: the side of `").quoted(written);
                to.words("` that is to be found is a bare variable, which everything fits");
                const FOR_EVER: &str = ", so `simp` would apply it to its own result for ever";
                match entry_is {
                    EntryIs::AConstructor => {
                        to.words(FOR_EVER).advice();
                        to.words("write the path itself where you need it, `λ i. ");
                        to.quoted(written).words(" … i`, or prove it by `search ");
                        to.quoted(written).words("`");
                    }
                    // (`rw` refuses such an equation too, so it is not advised)
                    EntryIs::ADefinitionOrATerm => {
                        to.words(FOR_EVER).advice();
                        to.words("write the argument that the bare side of `");
                        to.quoted(written)
                            .words("` stands for, or apply that equation by hand");
                    }
                    EntryIs::ConverseFunctions => {
                        to.words(", so `simp` does not rewrite by it").advice();
                        to.words("apply the half that you need yourself, as `(");
                        to.quoted(written).words(" …).0 t` or `(");
                        to.quoted(written).words(" …).1 t`");
                    }
                }
            }
            Finding::WhatItRewritesIsNotDetermined { rewrites, refusal } => {
                let whole = rewrites.in_words();
                to.words("`simp`: ").held(refusal).words(". `simp` needs ");
                to.words(whole)
                    .words(" fully determined before it searches ")
                    .words(whole);
                if let Rewritten::TheGoal = rewrites {
                    to.words(" (`simp L at h` needs no goal: it rewrites the type of a term `h` that you already have)");
                }
            }
        }
    }
}

impl ByTheClosure {
    /// Its sentences in a refusal of `search`'s, as [`Searched::say_what_was_tried_besides`] wants them.
    pub(crate) fn say(&self, to: &mut Wording) {
        match self {
            ByTheClosure::NothingToGoBy => {}
            ByTheClosure::DoesNotJoinTheSides { cut_short } => {
                to.words(
                    ". Congruence closure does not join the two sides: `cc` in place of `search` ",
                )
                .words(match cut_short {
                    true => "goes further, and says what it left out",
                    false => "goes further, and says which equations it took",
                });
            }
            ByTheClosure::NoProofIsWellTyped => {
                to.words(". Congruence closure joins the goal's two sides, but no proof that it gives is well typed: `cc` in place of `search` may prove the goal, and otherwise tells more");
            }
        }
    }
}

impl Worded for NoneApplied {
    fn word(&self, to: &mut Wording) {
        let whole = self.looked.rewrites.in_words();
        to.words("`simp`: no equation of the list can be applied in ");
        to.words(whole).words(" `").term(&self.looked.whole);
        to.words("`. Why each equation of the list was not applied: ");
        to.list(&self.not_applied, "; ", |to, one| {
            to.clause(one);
        });
        // (What is tried for such an argument is said once, behind the reasons. Its opening names what it goes on to speak of, the argument, the part and the equation, since the reason before it may be
        // another equation's, or of another kind: a congruence's, for which none of this is tried. Said with each, it filled a report's message by the third, and the reasons after that were cut off.)
        let an_argument_is_wanted = (self.not_applied.iter())
            .any(|one| matches!(one.why, WhyNot::ArgumentNotSupplied { .. }));
        if an_argument_is_wanted {
            to.words(". Where an equation, other than a congruence, fits a part and leaves an argument open, this is tried for the argument: an entry of the list that has exactly its type; for a path, `refl`, then `simp` by the same list. If nothing later in the equation depends on the argument, these too: a hypothesis of its type; a hypothesis that is a function, or a lemma of the list or of its sets that ends in no path, if that proves an instance of it (the lemma's own premises are proved in the same way, at most ");
            to.number(HEIGHT.into());
            to.words(" lemmas deep and ");
            to.number(FITS.into());
            to.words(" lemmas in all); and for a function type, the same again with its argument taken as a hypothesis. And last, the term that stands in its place inside a λ, a Π or a record type of that part, if the argument appears there by itself and that term does not mention the bound variable, or applied to bound variables, no two alike, and that term mentions no other bound variable. The hypotheses are the variables bound inside ");
            to.words(whole);
            to.words(" around that part, and those of the variables in scope that can be written where the call stands: not one bound as `_`, an implicit argument that the text does not bind, an `elim`'s scrutinee inside its cases, or an induction hypothesis that no pattern names, which in a clause is the result of a recursive call; and a `where`-bound definition is no variable");
        }
        self.looked.where_an_iff_is_tried(to);
        if self.besides.is_some() {
            to.words(". Besides, ");
        }
        // (each field once; this advice goes before what the held refusal advises)
        let mut to_list: Vec<&Quoted> = Vec::new();
        for one in &self.not_applied {
            if let WhyNot::ArgumentNotSupplied {
                a_field_has_it: Some(field),
                ..
            } = &one.why
                && !to_list.contains(&&field.written)
            {
                to_list.push(&field.written);
            }
        }
        for written in to_list {
            to.further_advice().words("list `");
            to.quoted(written).words("`");
        }
        if let Some(refusal) = &self.besides {
            to.held(refusal);
        }
        // (last: what the held refusal advises begins "name it", of the definition that the finding ends with)
        let at_a_numeral = |one: &&NotApplied| matches!(one.why, WhyNot::ArgumentNotSupplied { at_a_numeral, .. } if at_a_numeral);
        if let Some(one) = self.not_applied.iter().find(at_a_numeral) {
            to.further_advice().words("use `rw (");
            (to.quoted(&one.entry.written)).words(")`, or list an equation about the numeral");
        }
        if an_argument_is_wanted {
            to.further_advice()
                .words("write the argument that an equation leaves open, or list a term of its type or a lemma that proves it");
        }
    }
}

impl Worded for NotApplied {
    fn word(&self, to: &mut Wording) {
        let e = &self.entry.written;
        match &self.why {
            WhyNot::WouldLeaveItAsWritten => {
                to.words("`");
                to.quoted(e);
                to.words("` fits only where it would leave the term as it is written");
            }
            WhyNot::WouldNotMakeItSmaller => {
                to.words("`");
                to.quoted(e);
                to.words("` permutes or repeats its variables, and is applied only where that makes the term smaller in `simp`'s order, which it does nowhere here (to apply it anyway, write its arguments or use `rw`)");
            }
            WhyNot::ArgumentNotSupplied {
                of_type,
                cut_short_by,
                at_a_numeral,
                a_field_has_it,
            } => {
                to.words("a part looks like an instance of `");
                to.quoted(e);
                to.words("`, but the match does not settle one of its arguments, and nothing supplies that argument");
                if let Some(of_type) = of_type {
                    to.words(", whose type is `").term(of_type).words("`");
                }
                if !cut_short_by.is_empty() {
                    let cut = cut_short_by.iter().map(|bound| (bound, Some(e))).collect();
                    to.words(" (").clause(&CutShort(cut)).words(")");
                }
                if *at_a_numeral {
                    to.words(". ").clause(&AtANumeral(e));
                }
                if let Some(FieldToList { field, .. }) = a_field_has_it {
                    to.words(". `").term(field);
                    to.words("` has that type, but `simp` takes no hypothesis apart");
                }
            }
            WhyNot::LevelNotShown => {
                to.words("a part looks like an instance of `");
                to.quoted(e);
                to.words("`, but neither that part nor a listed record shows one of its level parameters: write its level arguments");
            }
            WhyNot::ArgumentOfACongruenceNotShown => {
                to.words("a part looks like an instance of the congruence `");
                to.quoted(e);
                to.words("`, but does not show one of its arguments, and `simp` proves no side condition for a congruence: write that argument");
            }
            WhyNot::CongruenceDoesNotTakeTheResult => {
                to.words("the congruence `");
                to.quoted(e);
                to.words("` leads to a part that the list rewrites, but `");
                to.quoted(e);
                to.words("` applied to what that part becomes is ill typed: it may fix a universe level, or ask that two parts become the same type. List a congruence that is general enough");
            }
            WhyNot::ArgumentNotOfItsType => {
                to.words("a part looks like an instance of `");
                to.quoted(e);
                to.words("`, but `simp` could not confirm that what stands there for one of its arguments has that argument's type: write its arguments");
            }
            WhyNot::IllTypedAsSettled { by } => {
                to.words("a part looks like an instance of `");
                to.quoted(e);
                to.words("`, but with the arguments that ");
                if by.is_empty() {
                    to.words("the list");
                }
                to.list(by, ", ", |to, given| {
                    to.words("`").quoted(given).words("`");
                });
                to.words(" settled for it the instance is ill typed there: write its arguments, or take that entry out of the list");
            }
        }
    }
}

/// As `simp`'s refusal says it, and as `simp`'s note and `search`'s refusal and note quote it. It holds no term, no place and no advice apart: a note can say it ([`Wording::of_a_clause_alone`]).
impl Worded for ForEver {
    fn word(&self, to: &mut Wording) {
        match self {
            ForEver::UndoOneAnother { entries } => {
                to.words("`simp` came back to a goal that it had already rewritten: ")
                    .list(entries, ", ", |to, entry| {
                        to.words("`").quoted(&entry.written).words("`");
                    })
                    .words(" undo one another, so it would apply them for ever. Take one of them out of the list");
            }
            ForEver::ComputesBack { entry } => {
                to.words("`simp` came back to a goal that it had already rewritten: what `")
                    .quoted(&entry.written)
                    .words("` rewrites a term to computes back to that term, so `simp` would apply it for ever. Take it out of the list; if the proof needs it, apply it by hand");
            }
            ForEver::PutsItsOwnTermBack { entry, rounds } => {
                let e = &entry.written;
                to.words("`").quoted(e).words("` has rewritten a term to one that contains that same term, and then that copy too, ");
                to.number(*rounds as u64).words(
                    " rounds in a row. `simp` stops here by a rule of thumb, without proof that `",
                );
                to.quoted(e).words("` would be applied for ever. Take `");
                to.quoted(e)
                    .words("` out of the list; if the proof needs it, apply it by hand");
            }
            ForEver::FitsItsOwnResult { entry, rounds } => {
                let e = &entry.written;
                to.words("`").quoted(e).words("` fits its own result again, whatever its arguments are: what it rewrites a term to holds an instance of the side that it rewrites. `simp` has applied it to its own result ");
                to.number(*rounds as u64).words(
                    " rounds in a row, and stops here by a rule of thumb, without proof that `",
                );
                to.quoted(e).words("` would be applied for ever. Take `");
                to.quoted(e)
                    .words("` out of the list; if the proof needs it, apply it by hand");
            }
        }
    }
}

impl Worded for RewritingStopped {
    fn word(&self, to: &mut Wording) {
        match self {
            RewritingStopped::AfterItsRounds { rounds } => {
                to.words("the rewriting of a goal was given up after ")
                    .number(*rounds as u64)
                    .words(" rounds, and that goal was left as it stood. Rewrite it by hand, with `rw` or `simp`");
            }
            RewritingStopped::WouldNeverEnd { why } => {
                to.words("a goal was left as it stood, because to rewrite it, as `simp` does, would never end. ")
                    .clause(why);
            }
        }
    }
}

/// How far the search for one side condition goes (spec §4.13, "Side conditions"): the height of a branch, and how many
/// rules may fit.
pub(crate) const HEIGHT: u32 = 3;

pub(crate) const FITS: u32 = 200;

/// The searches for a side condition that a bound cut short, each with the equation that it was for, if that is known: in `simp`'s refusal, and in its note.
pub(crate) struct CutShort<'a>(pub(crate) Vec<(&'a BoundMet, Option<&'a Quoted>)>);

impl Worded for CutShort<'_> {
    fn word(&self, to: &mut Wording) {
        to.words("`simp`: ").list(&self.0, "; ", |to, (bound, of)| {
            to.words("the search for a side condition");
            if let Some(of) = of {
                to.words(" of `").quoted(of).words("`");
            }
            match bound {
                BoundMet::Depth { most } => {
                    to.words(" stopped ").number((*most).into());
                    to.words(" lemmas deep, with lemmas still to try")
                }
                BoundMet::Count { most } => {
                    to.words(" stopped after ").number((*most).into());
                    to.words(" lemmas had fitted")
                }
            };
        });
    }
}

/// That the equation was not applied where a numeral stands in the place of a constructor: in `simp`'s refusal, and in its note.
pub(crate) struct AtANumeral<'a>(pub(crate) &'a Quoted);

impl Worded for AtANumeral<'_> {
    fn word(&self, to: &mut Wording) {
        let e = self.0;
        to.words("`simp` did not apply `");
        to.quoted(e);
        to.words("` at a part where a numeral stands in the place of a constructor in `");
        to.quoted(e);
        to.words("`: it does not read a numeral as a constructor applied to a smaller numeral (`5` as `suc 4`), since rewriting again and again would take every numeral apart. `rw (");
        to.quoted(e);
        to.words(")` does read it so; or list an equation about that numeral");
    }
}

/// The standing paragraph on what a `search` with a list tries, up to where `omega` is spoken of, if it is; and from there on.
pub(crate) const TRIED_WITH_A_LIST: [&str; 2] = [
    "what is tried: the hypotheses, which are the variables that can be written where the call stands, and the list's lemmas, applied backward (not one that ends in a variable of its own, as `{P : Type 0} → … → P` does); the hypotheses' fields; then rewriting by the list's paths, and congruence closure.",
    " antt's docs/primer-tactics.md has the order and the bounds, under `search L`. List the lemma that is missing, or apply one by hand",
];

/// What stands between the two where the list holds `omega`'s kit.
pub(crate) const TRIED_WITH_OMEGA: &str =
    " At a goal of arithmetic `omega` is tried too, since the list holds its set.";

/// The standing paragraph on what a `search` with no list tries.
const TRIED_WITH_NO_LIST: &str = "what is tried: the hypotheses, which are the variables that can be written where the call stands, applied backward; their fields; then congruence closure. antt's docs/primer-tactics.md has the order and the bounds, under `search L`. No lemma is tried, because this `search` has no list: give it the lemmas that it may apply, `search (lemma₁, lemma₂)`, or apply one by hand";

impl Searched {
    /// The refusal's sentences, and the standing paragraph as advice. `met`: the bound that was met, if one was.
    pub(crate) fn say(&self, met: Option<&Met>, to: &mut Wording) {
        to.words("`search`: no proof of `")
            .term(&self.goal)
            .words("` was found. ");
        // (a refusal is cut at its end: so values that break the goal come first)
        let by_grind = self.passes.iter().find_map(|pass| match pass {
            Pass::Grind { refusal, checked } => Some((refusal, *checked)),
            _ => None,
        });
        if let Some((refusal, true)) = by_grind {
            to.what_it_found(refusal).words(". ");
        }
        let (omega_was_asked, by_omega) = self.say_what_it_came_to(met, to);
        let mut lead = ". ";
        if let Some((refusal, false)) = by_grind {
            to.words(". `grind` was asked too, since the list holds `arith`. In its own words: ")
                .what_it_found(refusal);
            if let Some((_, true)) = by_omega {
                lead = ". At the first part that is left, ";
            }
        }
        // (`omega`'s refusal goes last: a refusal is cut at its end, and this is what can best be lost)
        if let Some((came_to, _)) = by_omega {
            came_to.say(lead, to);
        }
        if let Some(Met::ByGrind) = met {
            to.advice().words("if a hypothesis computes long and the proof does not need it, bind it as `_`; or take `arith` out of the list; or give more steps by a larger `fits n` at the end of the call, or `steps n` where it has one");
            return;
        }
        // The standing paragraph says what `search` does, not what is wrong here: so in lines it comes after what was found. It is the same for every call with a list, but for a sentence more where
        // the list holds `omega`'s kit: so a front end that passes several refusals on can give it once.
        to.advice_that_may_not_bear();
        match self.has_a_list {
            true => {
                to.words(TRIED_WITH_A_LIST[0]);
                if omega_was_asked {
                    to.words(TRIED_WITH_OMEGA);
                }
                to.words(TRIED_WITH_A_LIST[1]);
            }
            false => {
                to.words(TRIED_WITH_NO_LIST);
            }
        }
    }

    /// Whether `grind`'s refusal, which is quoted, has [`Searched::shut`] too, or values that break the goal.
    pub(crate) fn grind_tells_of_it(&self) -> bool {
        self.passes.iter().any(|pass| match pass {
            Pass::Grind { checked: true, .. } => true,
            Pass::Grind { refusal, .. } => grind::told::tells_of_a_private_field(refusal),
            _ => false,
        })
    }

    /// [`Searched::say`]'s sentences after the first: how the searches for `goal` ended. With no full stop at the end. It answers as [`Searched::say_what_was_tried_besides`] does.
    pub(crate) fn say_what_it_came_to(
        &self,
        met: Option<&Met>,
        to: &mut Wording,
    ) -> (bool, Option<(&ByOmega, bool)>) {
        let by_grind = (self.passes.iter()).any(|it| matches!(it, Pass::Grind { .. }));
        let settled = !self.at_listed_terms.is_empty() && !by_grind;
        match met {
            None if settled => {
                to.words("Not every way was tried");
            }
            None => {
                to.words("A deeper search would find nothing either");
            }
            Some(Met::OfALaterSearch) => {
                to.words("Not every way was tried");
            }
            Some(Met::ByGrind) => {
                to.words("Not every way was tried: `grind`, which it asks because the list holds `arith`, ran on in one computation and was broken off");
            }
            Some(Met::Depth) => {
                to.words("It stopped ").number(u64::from(self.depth));
                to.words(if self.depth == 1 { " lemma" } else { " lemmas" });
                to.words(" deep, with lemmas still to try (`depth n` at the end of the call sets that bound)");
            }
            Some(Met::Count {
                a_way_takes: Some(way),
            }) => {
                to.words("It stopped when its count of ")
                    .number(u64::from(self.fits));
                to.words(" was spent: each lemma that fits takes 1, and each hypothesis, listed term or field that is taken to close a premise which holds an argument that the goal does not show takes ");
                to.number(u64::from(*way))
                    .words(" (`fits n` at the end of the call sets that count)");
            }
            Some(Met::Count { a_way_takes: None }) => {
                to.words("It stopped after ").number(u64::from(self.fits));
                to.words(if self.fits == 1 {
                    " lemma had"
                } else {
                    " lemmas had"
                });
                to.words(" fitted (`fits n` at the end of the call sets that bound)");
            }
        }
        if settled {
            to.words(". Its searches took these lemmas only at the listed terms that fit an argument of a record type: ");
            to.list(&self.at_listed_terms, ", ", |to, entry| {
                to.words("`").quoted(&entry.written).words("`");
            });
            to.words(". To have them at other terms too, leave those terms out of the list, and bind by `let` those that are no hypotheses");
        }
        // (`grind` does use them)
        if self.entered_the_goal && !by_grind {
            to.words(". Where it enters a `→` of the goal itself, it does not use the fields or the equations of the hypotheses there, nor an empty type among them: bind them, `λ x. search …`");
        }
        match (self.fitting.is_empty(), self.has_a_list) {
            (true, _) if !self.sought_what_fits => {}
            (true, false) => {
                to.words(". No hypothesis fits the goal as it stands");
            }
            (true, true) => {
                to.words(". No hypothesis and no lemma of the list was found to fit the goal as it stands");
            }
            (false, _) => {
                // (a bound of 0 lets no lemma be applied, so none has had its premises looked at)
                to.words(match self.depth == 0 || self.fits == 0 {
                    true => ". These fit the goal, and were not applied: ",
                    false => ". These fit the goal, but a premise of each was left unproved: ",
                });
                to.list(&self.fitting, ", ", |to, rule| {
                    to.words("`");
                    match rule {
                        Fitting::Hypothesis { shown }
                        | Fitting::Lemma {
                            shown: Some(shown), ..
                        } => to.term(shown),
                        Fitting::Lemma { entry, shown: None } => to.quoted(&entry.written),
                        Fitting::TheGoalsConstructor => to.words("record { … }"),
                        Fitting::TheConstructorsCongruence => {
                            to.words("the constructor's congruence")
                        }
                        Fitting::Rewriting => to.words("rewriting by the list's equations"),
                    };
                    to.words("`");
                });
            }
        }
        // (an argument under a binder is passed over at first too, and then read)
        let unknowns = (self.passes.iter()).any(|it| matches!(it, Pass::WithUnknowns))
            && !(self.passes.iter()).any(|it| matches!(it, Pass::UnderBinders { .. }));
        if unknowns && met.is_none() && self.lists_a_bare_name && !self.fitting.is_empty() {
            to.words(". An argument that a lemma's conclusion does not show, such as the middle term of a transitivity, is taken only from a hypothesis or a listed term that proves a premise: list the lemma for that premise with its arguments");
        }
        if !self.end_alike.is_empty() {
            to.words(". These lemmas end in the goal's relation, but no arguments were found that make them prove it. If you meant one, give it its arguments in the list: ");
            to.list(&self.end_alike, ", ", |to, entry| {
                to.words("`").quoted(&entry.written).words("`");
            });
        }
        if !self.fields_left_unproved.is_empty() {
            to.words(". Of the goal's own fields, no proof was found of ")
                .list(&self.fields_left_unproved, ", ", |to, field| {
                    to.words("`.").name(field).words("`");
                });
        }
        if let Some(shut) = (self.shut.as_ref()).filter(|_| !self.grind_tells_of_it()) {
            to.clause(shut);
        }
        if self.fitting.is_empty() && self.shows_a_call_that_was_read {
            to.words(match self.lists_a_bare_name {
                true => antt_elab::message::A_CALL_THAT_WAS_READ,
                false => antt_elab::message::A_CALL_THAT_WAS_READ_NO_ADVICE,
            });
        }
        self.say_what_was_tried_besides(to)
    }

    /// [`Searched::say_what_it_came_to`]'s sentences on what was tried after the first search. It answers whether `omega` was asked, at `goal` or at a part of it.
    /// It also returns `omega`'s refusal, which the caller tells, and whether that is of the part.
    pub(crate) fn say_what_was_tried_besides(
        &self,
        to: &mut Wording,
    ) -> (bool, Option<(&ByOmega, bool)>) {
        let passes = &self.passes;
        // EACH SENTENCE FROM HERE ON OPENS WITH ". " AND ENDS WITH NO FULL STOP: any of them may be the last, and what was found ends in none (the printer puts "; " after it).
        // A search that found nothing is told only where the reader can do something about it. First, of the goal itself, what the search that rewrites remembers.
        for pass in passes {
            if let Pass::Rewriting {
                wanted,
                more_wanted,
                rewritten_to,
                ..
            } = pass
            {
                for one in wanted {
                    to.words(". `").quoted(&one.equation.written);
                    match &one.fits_a_part_of {
                        None => to.words("` fits a part of the goal"),
                        Some(goal) => to
                            .words("` fits a part of `")
                            .term(goal)
                            .words("`, which the search came to"),
                    };
                    to.words(", and was not applied there: no proof was found of its premise `")
                        .term(&one.premise)
                        .words("`");
                }
                if *more_wanted > 0 {
                    to.words(". So it is with ")
                        .number(*more_wanted as u64)
                        .words(" more premises");
                }
                if let Some(left) = rewritten_to {
                    to.words(". Rewritten, the goal is `").term(left).words("`");
                }
            }
        }
        for pass in passes {
            if let Pass::WithFields {
                tried,
                broke_off_after,
                a_function,
                not_looked_into,
            } = pass
            {
                let whose = match self.has_a_list {
                    true => "of the hypotheses and of the listed terms that are records",
                    false => "of the hypotheses that are records",
                };
                match (*tried, broke_off_after) {
                    (0, _) => {}
                    (_, Some(after)) => {
                        to.words(". So much for the search without the fields ")
                            .words(whose)
                            .words(". The search with them broke off: it may take ")
                            .number(*after)
                            .words(" steps, and to see what a field says, or to hold it against a goal, may take much computing. List the field that is meant, or apply it by hand");
                    }
                    (_, None) => {
                        if let Some(field) = a_function {
                            to.words(". A field that is a function, such as `")
                                .term(field)
                                .words("`, is a lemma only where it is listed");
                        }
                    }
                }
                not_looked_into.say(to, ". ", "");
            }
        }
        let any_field = (passes.iter())
            .any(|pass| matches!(pass, Pass::WithFields { tried, .. } if *tried > 0));
        for pass in passes {
            match pass {
                Pass::UnderBinders {
                    ended: Ended::FoundNothing,
                } if any_field => {
                    to.words(". The search that reads under binders takes no field: list the field that is meant");
                }
                Pass::UnderBinders {
                    ended: Ended::BrokeOff { after },
                } => {
                    to.words(". A last search, which reads what stands under binders too, broke off: it may take ")
                        .number(*after)
                        .words(" steps. List the lemma that is meant with its arguments, or apply it by hand");
                }
                _ => {}
            }
        }
        for pass in passes {
            match pass {
                Pass::BuildingRecords {
                    ended: Ended::BrokeOff { after },
                } => {
                    to.words(". So much for the searches that build no record. The last search, which proves a record or a pair by its fields, broke off: it may take ")
                        .number(*after)
                        .words(" steps. Write the record or the pair yourself, with `search` at its fields");
                }
                Pass::Forward {
                    ended,
                    walk_stopped_at,
                    ..
                } => {
                    if let Some(Ended::BrokeOff { after }) = ended {
                        to.words(". A search with what the listed lemmas of one premise yield broke off: it may take ")
                            .number(*after)
                            .words(" steps. Apply the lemma that is meant by hand");
                    }
                    match walk_stopped_at {
                        Some(WalkStoppedAt::Count) => {
                            to.words(". The listed lemmas of one premise yield more than was tried: list fewer such lemmas, or apply the one that is meant by hand");
                        }
                        Some(WalkStoppedAt::Steps) => {
                            to.words(". Running the listed lemmas of one premise forward broke off, so what they yield was not all tried: list fewer such lemmas, or apply the one that is meant by hand");
                        }
                        Some(WalkStoppedAt::Depth) | None => {}
                    }
                }
                Pass::AFactLeftOut { lemma } => {
                    to.words(". A fact that `")
                        .quoted(&lemma.written)
                        .words("` yields, and maybe others, was left out: looking at it took over ")
                        .number(ONE_LOOK)
                        .words(" steps. If it is wanted, write the lemma, applied to its arguments, in the call's list");
                }
                Pass::EveryPremise {
                    ended: Ended::BrokeOff { after },
                } => {
                    to.words(". The search in which each premise that shows an argument which the goal does not show is looked to in its turn broke off: it may take ")
                        .number(*after)
                        .words(" steps. Give that argument by hand");
                }
                Pass::Congruence {
                    ended: Ended::BrokeOff { after },
                } => {
                    to.words(". The last search, in which a path between two applications of one constructor is proved by its arguments' paths, broke off: it may take ")
                        .number(*after)
                        .words(" steps. Prove the arguments' paths by hand");
                }
                Pass::Rewriting {
                    ended: Ended::BrokeOff { after },
                    ..
                } => {
                    to.words(". The last search, in which a goal that nothing else proves is rewritten by the list's equations, broke off: it may take ")
                        .number(*after)
                        .words(" steps. Rewrite by hand, with `rw` or `simp`");
                }
                Pass::Rewriting {
                    ended: Ended::FoundNothing,
                    stopped,
                    ..
                } => {
                    for stop in stopped {
                        to.words(". In the search that rewrites, ").clause(stop);
                    }
                }
                Pass::Closure { came_to } => came_to.say(to),
                Pass::AnEmptyType {
                    ended: Ended::BrokeOff { after },
                } => {
                    to.words(". The look for a proof of an empty type, which comes last, broke off after ")
                        .number(*after)
                        .words(" steps: if the goal should follow from a hypothesis that ends in one, apply that by hand");
                }
                _ => {}
            }
        }
        // (`omega`'s own words are long, and a refusal is cut at its end: where it has refused the part that is left, those alone are told)
        let refused = |came_to: &ByOmega| matches!(came_to, ByOmega::Refused { .. });
        let (mut omega_was_asked, mut untold) = (false, None);
        for pass in passes {
            if let Pass::Omega { came_to } = pass {
                omega_was_asked = true;
                match refused(came_to) {
                    true => untold = Some((came_to, false)),
                    false => came_to.say(". ", to),
                }
            }
        }
        // (the parts are searched last. Of a part, only a bound met, and what the closure and `omega` said, are told here)
        for pass in passes {
            match pass {
                Pass::ItsParts {
                    came_to:
                        OfItsParts::Left {
                            path,
                            part,
                            met,
                            by_omega,
                            by_the_closure,
                        },
                } => {
                    to.words(". Searched for by itself, the first part that is left is ");
                    a_path_of_fields(to, path);
                    to.words(", `").term(part).words("`");
                    match met {
                        None => {}
                        Some(Met::Depth) => {
                            to.words(", where the search met the call's depth of ")
                                .number(u64::from(self.depth))
                                .words(" (`depth n` at the end of the call sets it)");
                        }
                        Some(Met::Count { .. }) => {
                            to.words(", where the search spent the call's count of ")
                                .number(u64::from(self.fits))
                                .words(" (`fits n` at the end of the call sets it)");
                        }
                        Some(Met::OfALaterSearch | Met::ByGrind) => {
                            to.words(", where not every way was tried: `search` written at that part says why");
                        }
                    }
                    if let Some(came_to) = by_the_closure {
                        came_to.say(to);
                    }
                    if let Some(came_to) = by_omega {
                        omega_was_asked = true;
                        match refused(came_to) {
                            true => untold = Some((came_to, true)),
                            false => came_to.say(". ", to),
                        }
                    }
                }
                Pass::ItsParts {
                    came_to: OfItsParts::BrokeOff { after, before },
                } => {
                    to.words(". Each part of the goal was then searched for by itself. That broke off before ");
                    a_path_of_fields(to, before);
                    to.words(", since the parts may take ")
                        .number(*after)
                        .words(" steps together: write the record or the pair out, with a call of `search` at each part");
                }
                _ => {}
            }
        }
        (omega_was_asked, untold)
    }
}

pub(crate) fn a_path_of_fields(to: &mut Wording, path: &[NamedItem]) {
    to.words("`").list(path, "", |to, field| {
        to.words(".").name(field);
    });
    to.words("`");
}

impl ByOmega {
    /// Its sentences in a refusal of `search`'s, with no full stop at the end. `lead` ends the sentence before, and may begin this one.
    pub(crate) fn say(&self, lead: &'static str, to: &mut Wording) {
        match self {
            ByOmega::GoalIsNotRead => {}
            ByOmega::Refused { refusal } => {
                to.words(lead).words("`omega` was tried too, since the list holds its set, and it found no proof. In its own words: ")
                    .what_it_found(refusal);
            }
            ByOmega::GivenUp { after } => {
                to.words(lead).words("`omega` was tried too, since the list holds its set, and was given up after ")
                    .number(*after)
                    .words(" steps, which is what `search` gives it. Written in place of `search`, `omega` may take all the steps that a call may take");
            }
            ByOmega::RanToTheCeiling => {
                to.words(lead).words("`omega` ran too long or too deep in one computation, so `search` went on without it. If a hypothesis computes long and the proof does not need it, bind it as `_`");
            }
        }
    }
}

impl LookedIn {
    /// Where an equation that ends in `A ↔ B` is tried at all, if the list holds one.
    pub(crate) fn where_an_iff_is_tried(&self, to: &mut Wording) {
        if let OfIff::NoEquation = self.of_iff {
            return;
        }
        let whole = self.rewrites.in_words();
        to.words(". An entry whose type ends in `A ↔ B` is tried at ");
        to.words(whole);
        to.words(" itself, and at the parts that `→` and `×` build it from: a codomain, a domain that its codomain does not mention, a field's type that no later field's type mentions, and the last fields of a record type of three fields or more, read as a pair (`A × B × C` as `A × (B × C)`, and `B × C`). In an argument of anything else, such as `F A`, it is tried only if the list holds a congruence for that: a lemma of the form `(X ↔ Y) → (F X ↔ F Y)`");
    }
}

/// How many steps one look at a fact that the listed lemmas have yielded may take, and the work for the note on a proof.
pub(crate) const ONE_LOOK: u64 = 50_000;
