// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `cc` finds, as data and in words.

use super::*;

antt_elab::shaped! {
/// What `cc`'s own code finds.
pub enum Finding of a tactic {
    /// An entry of the list is no equation: its type is no path whose two ends have one type.
    EntryIsNoEquation = "cc-entry-is-no-equation" in RewriteNeedsPath, EntryUnusable {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        its_type: ShownTerm,
        /// the type is a function type
        a_function: bool,
    },
    /// The equations that were taken do not join the goal's two sides, and no bound of `BoundOnComputing` was met. The look through the fields and the number of an entry's instances have bounds
    /// of their own, which `what` tells.
    EquationsDoNotJoinTheSides = "cc-equations-do-not-join-the-sides" in NoProofFound, NothingFound { what: Box<SidesApart> },
    /// The goal is no path whose two ends have one type.
    GoalIsNoEquation = "cc-goal-is-no-equation" in RewriteNeedsPath, NothingFound {
        goal: ShownTerm,
        /// of a goal that lies in a universe: the refusal of the path from `Unit` to it
        from_the_unit: Option<HeldMessage>,
    },
    /// A bound of `BoundOnComputing` was met, and the goal's two sides are still apart. That is no finding that the equations do not join them.
    MetABoundBeforeTheSidesWereJoined = "cc-met-a-bound-before-the-sides-were-joined" in NoProofFound, BoundMet { what: Box<SidesApart> },
    /// The goal, or an entry of the list, is not determined yet. The elaborator's own refusal says which unknown is open.
    NotDetermined = "cc-not-determined" in RewriteUndetermined, NotDeterminedYet { what: Needed, refusal: HeldMessage },
    /// The equations join the goal's two sides, and the kernel refuses each proof that was read off. Its first refusal is told. The error's place is the term that the kernel blames, or else the call.
    ProofIsIllTyped = "cc-proof-is-ill-typed" in RewriteMotiveIllTyped, KernelRefusedWhatWasBuilt {
        refusal: Box<KernelsRefusal>,
        tried_again: TriedAgain,
        /// by which steps that proof went
        went_by: Box<NotYet>,
    },
    /// The proof takes several instances of an entry that leaves arguments open and cannot be copied, so it can be used at one place only.
    ProofWantsSeveralInstancesOfAnEntry = "cc-proof-wants-several-instances-of-an-entry" in RewriteUndetermined, EntryUnusable {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        /// the instances that the proof takes
        instances: Vec<Taken>,
    },
    /// An entry leaves an argument open, a term of the goal or of another equation shows what it should be, and that does not fit the argument. (No text is known to draw it.)
    WhatATermShowsDoesNotFit = "cc-what-a-term-shows-does-not-fit" in RewriteUndetermined, EntryUnusable {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        argument: LeftOpen,
        /// what the term shows for the argument
        shown: ShownTerm,
    },
}
}

antt_elab::shaped! {
/// What a call of `cc` needs determined.
pub enum Needed {
    /// the goal
    TheGoal,
    /// an entry of the list
    AnEntry,
    /// an entry that leaves something open, of which no term of the goal or of the other equations shows an instance
    AnEntryWithNoInstance,
}
}

antt_elab::shaped! {
/// Whether `cc` tried again without one or another of the equations of a proof that the kernel refused.
pub enum TriedAgain {
    /// without each in turn
    WithoutEach,
    /// without some, until the steps for that were spent
    WithoutSome,
    /// not at all: an entry leaves an argument open
    NotSinceAnEntryWaits,
    /// not at all: the first proof spent the steps for that
    NotSinceTheStepsWereSpent,
    /// the proof took no equation
    NothingToLeaveOut,
}
}

impl Needed {
    /// As the elaborator's refusal calls it.
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            Needed::TheGoal => "the goal",
            Needed::AnEntry | Needed::AnEntryWithNoInstance => "this entry",
        }
    }
}

impl TriedAgain {
    /// A clause that begins with its own full stop, or is empty.
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            TriedAgain::WithoutEach => {
                ". `cc` tried again without each of the proof's equations in turn"
            }
            TriedAgain::WithoutSome => {
                ". `cc` tried again without some of the proof's equations in turn, and stopped after the 1,000,000 steps that it has for that"
            }
            TriedAgain::NotSinceAnEntryWaits => {
                ". `cc` did not try again without one of the proof's equations, since an entry leaves an argument open"
            }
            TriedAgain::NotSinceTheStepsWereSpent => {
                ". `cc` did not try again without one of the proof's equations, since this proof alone took the 1,000,000 steps that it has for that"
            }
            TriedAgain::NothingToLeaveOut => "",
        }
    }
}

antt_elab::shaped! {
/// A call of `cc` that has left the goal's two sides apart: what it went by, and what it left out.
pub struct SidesApart {
    /// the goal's left side
    pub left: ShownTerm,
    /// the goal's right side
    pub right: ShownTerm,
    /// the bounds of `BoundOnComputing` that were met
    pub bounds_met: Vec<MetSoOften>,
    /// if the laws of constructors were broken off: the first two different native literals that the equations had joined
    pub literals: Option<TwoLiterals>,
    /// the first equations that were taken, 24 at most; not one that a law gave whose sides are too long to show whole
    pub taken: Vec<Taken>,
    /// how many equations were taken; one that a law gave past those named may have no proof
    pub taken_in_all: usize,
    /// the entries of which more instances fitted than were taken, as they are written, each cut after 120 bytes
    pub more_instances_fitted: Vec<Quoted>,
    /// how many instances of one entry are taken at most
    pub instances_at_most: usize,
    /// what the look through the fields of the hypotheses that are records could not look into
    pub fields: NotLookedInto,
    /// what was not concluded by the laws of constructors, and why: of the first 6, all but the fields whose values are too long to show whole
    pub not_concluded: Vec<NotConcluded>,
    /// at how many constructors or data types something was not concluded
    pub not_concluded_in_all: usize,
}
}

antt_elab::shaped! {
/// Two literals of one type.
pub struct TwoLiterals {
    pub sides: ShownSides,
    /// they are numbers: their outermost constructor has one field
    pub numbers: bool,
}
}

antt_elab::shaped! {
/// An equation that a call of `cc` took.
pub enum Taken {
    /// an entry of the call's list
    Entry {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
    },
    /// a hypothesis that is a path
    Hypothesis {
        /// The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name.
        name: Option<NamedItem>,
    },
    /// a hypothesis that is a path and has no name, as a refusal shows it
    Unnamed { sides: ShownSides },
    /// a field that is a path, of a hypothesis that is a record, or of such a field
    Field { field: ShownTerm },
    /// an instance of an entry that leaves arguments open: a copy of the entry, with those written in
    Instance { instance: ShownTerm },
    /// an instance of an entry that leaves arguments open and cannot be copied
    InstanceNotCopied {
        /// as it is written, cut after 120 bytes
        entry: Quoted,
        /// the instance's two sides
        sides: ShownSides,
    },
    /// given by a law of constructors
    ByALaw {
        sides: ShownSides,
        law: LawOfConstructors,
        /// the two applications of constructors that the equations have joined
        from: ShownSides,
    },
}
}

antt_elab::shaped! {
/// The two sides of an equation, said as `left ≡ right`.
pub struct ShownSides {
    pub left: ShownTerm,
    pub right: ShownTerm,
}
}

antt_elab::shaped! {
/// What `cc` concludes where two applications of constructors have been joined.
pub enum LawOfConstructors {
    /// a constructor is injective: the fields of two applications of it are equal
    Injective,
    /// two constructors are apart: from an equation between them the goal follows
    Apart,
    /// the fields of two equal record values, or pairs, are equal
    EqualFields,
}
}

antt_elab::shaped! {
/// A bound on what `cc` computes, and how often a call met it.
pub struct MetSoOften {
    pub bound: BoundOnComputing,
    /// the bound: so many steps
    pub most: u64,
    /// how many times the call met it
    pub times: usize,
}
}

antt_elab::shaped! {
/// What `cc` computes only within a bound.
pub enum BoundOnComputing {
    /// the reading of one form of a term or of a type
    OneForm,
    /// the reading of the normal form of a type, after two such readings were thrown away
    ALaterType,
    /// all the forms of terms that come of opening their definitions one at a time
    FormsInBetween,
    /// all the normal forms of terms
    NormalForms,
    /// putting the constructors that the equations give into the terms
    ConstructorsPutIn,
    /// the kernel's look at the terms into which constructors were put
    KernelsLook,
    /// the normal forms of the sides of the goal and of the equations
    Sides,
    /// the steps that the laws of constructors take
    StepsOfLaws,
}
}

antt_elab::shaped! {
/// Two applications of constructors that the equations have joined, `from`, of which `cc` did not conclude what a law of constructors might give.
pub enum NotConcluded {
    /// the declaration of their data type has a path constructor
    PathConstructor { from: ShownSides, data_type: ShownTerm },
    /// the type of a field depends on an earlier field
    FieldDependsOnAnEarlierOne {
        from: ShownSides,
        /// the field's two values
        field: ShownSides,
    },
    /// the kernel refused the proof that the two are equal
    ProofIsNotWellTyped { from: ShownSides },
    /// the proof that the two are equal takes an entry of the list that leaves an argument open and cannot be copied
    ProofTakesAnOpenEntry { from: ShownSides },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::EntryIsNoEquation {
                entry,
                its_type,
                a_function,
            } => {
                to.words("`cc`: the entry `").quoted(entry);
                to.words("` is no equation: its type `").term(its_type);
                to.words("` is no path `a ≡ b` whose two ends have one type");
                if *a_function {
                    to.words(". `cc` does not fill in a lemma's explicit arguments: write them");
                }
            }
            Finding::EquationsDoNotJoinTheSides { what } => {
                to.words("`cc`: the equations do not join `")
                    .clause(&**what);
            }
            Finding::NotDetermined { what, refusal } => {
                to.words("`cc`: ").held(refusal).words(". `cc` needs ");
                to.words(what.in_words()).words(" fully determined");
                if let Needed::AnEntryWithNoInstance = what {
                    to.words(": what an entry leaves open is looked for in the terms of the goal and of the other equations, and none of those is an instance of a side of this entry that shows all of it");
                }
            }
            // (the steps come last: there may be many, and a long message is cut short where it is shown)
            Finding::ProofIsIllTyped {
                refusal,
                tried_again,
                went_by,
            } => {
                to.words("`cc`: the equations join the two sides, but the proof that is read off is not well typed: ");
                refusal.sentence(to);
                to.words(". The closure goes by how terms are built and by the types that the way down to them tells, and a step may still rewrite what a type beside it depends on");
                to.words(tried_again.in_words());
                to.words(". Leave out what is not needed, or prove the goal by `rw` or by hand");
                refusal.whose_and_then(to);
                to.words("The proof went ").not_yet(went_by);
            }
            Finding::GoalIsNoEquation {
                goal,
                from_the_unit,
            } => {
                to.words("`cc` proves a path `a ≡ b` whose two ends have one type, and the goal `");
                to.term(goal).words("` is not one");
                if let Some(refusal) = from_the_unit {
                    to.words(". It would follow if the equations made two constructors equal. To use a hypothesis `h : a ≢ b`, write `h cc` at `⊥`, `λ e. h cc` at a function into `⊥`, or else `absurd (h cc)`. `cc` looked for a path from `Unit` to the goal: ");
                    to.what_it_found(refusal);
                }
            }
            Finding::MetABoundBeforeTheSidesWereJoined { what } => {
                to.words("`cc` met a bound of its own before the equations had joined `")
                    .clause(&**what);
            }
            Finding::ProofWantsSeveralInstancesOfAnEntry { entry, instances } => {
                to.words("`cc`: the proof wants ")
                    .number(instances.len() as u64);
                to.words(" instances of the entry `").quoted(entry);
                to.words("`: ").list(instances, ", ", |to, instance| {
                    to.clause(instance);
                });
                to.words(". An argument of the entry is a term whose type waits for what the entry leaves open, so the entry cannot be copied, and `cc` can use it at one place only");
                to.advice().words(
                    "list the entry once for each instance, with its implicit arguments written",
                );
            }
            Finding::WhatATermShowsDoesNotFit {
                entry,
                argument,
                shown,
            } => {
                to.words("`cc`: the entry `").quoted(entry);
                to.words("` leaves ").number(argument.among.into());
                to.words(" argument(s) open, and `").term(shown);
                to.words("`, which a term of the goal or of another equation shows for number ");
                to.number(argument.nth.into())
                    .words(" of them in the order written, does not fit it");
                to.advice().words("write the entry's implicit arguments");
            }
        }
    }
}

impl Worded for SidesApart {
    /// It goes on from an opening backtick. (The bounds that were met are told early: the lists may be long, and a long message is cut short where it is shown.)
    fn word(&self, to: &mut Wording) {
        to.term(&self.left).words("` to `").term(&self.right);
        to.words("`, by congruence, computation and the laws of constructors");
        let met_none = self.bounds_met.is_empty();
        if !met_none {
            to.words(". Not all was computed: ");
            to.list(&self.bounds_met, "; ", |to, met| {
                let (before, after) = met.bound.what_was_left_out();
                to.number(met.times as u64).words(" time(s) ").words(before);
                in_threes(to, met.most);
                to.words(after);
            });
        }
        if let Some(TwoLiterals { sides, numbers }) = &self.literals {
            to.words(". The equations make the different literals `")
                .term(&sides.left);
            to.words("` and `").term(&sides.right);
            to.words(match numbers {
                true => "` equal, and `cc` takes numerals apart one `suc` at a time; `grind` tells them apart at once",
                false => "` equal, and `cc` takes them apart one layer at a time; antt's docs/primer-tactics.md has a shorter way, under `cc L`",
            });
        }
        to.words(if met_none { "; " } else { ". " });
        if self.taken_in_all == 0 {
            to.words(if met_none { "there" } else { "There" });
            to.words(" is no equation: no list, and no hypothesis that the text can name is a path with its ends determined");
        } else {
            to.number(self.taken_in_all as u64)
                .words(" equation(s) were taken: ");
            to.list(&self.taken, ", ", |to, taken| {
                to.clause(taken);
            });
            if let more @ 1.. = self.taken_in_all.saturating_sub(self.taken.len()) {
                to.words(", and ").number(more as u64).words(" more");
            }
        }
        if !self.more_instances_fitted.is_empty() {
            let most = self.instances_at_most as u64;
            to.words(". More than ").number(most);
            to.words(" instances of ");
            to.list(&self.more_instances_fitted, ", ", |to, entry| {
                to.words("`").quoted(entry).words("`");
            });
            to.words(" fitted, and the first ").number(most);
            to.words(" were taken");
        }
        let fields = &self.fields;
        if fields.bound.is_some() || fields.above_type_0.is_some() || !fields.sealed.is_empty() {
            to.words(
                ". The fields of the hypotheses that are records were looked through for equations",
            );
            self.fields.say(to, ". ", "");
        }
        for not_concluded in &self.not_concluded {
            to.clause(not_concluded);
        }
        let named = self.not_concluded.len();
        if let more @ 1.. = self.not_concluded_in_all.saturating_sub(named) {
            to.words(". At ").number(more as u64);
            to.words(if named == 0 { " " } else { " more " });
            to.words("constructor(s) or data type(s) it concluded nothing, or not of every field");
        }
        to.words(". `cc` uses each equation as it stands. It looks for what a listed entry leaves open, and for no other instance of a lemma (`rw` and `simp` do). After an equation has been used it computes again only where a part has been joined to a constructor's application, a numeral, a record value or, if it is applied, a λ. Where two applications of constructors have been joined it takes the constructor for injective, or the two for apart");
        to.advice();
        let of_a_field = |it| matches!(it, &NotConcluded::FieldDependsOnAnEarlierOne { .. });
        if self.not_concluded.iter().any(of_a_field) {
            to.words("if an index of the type fixes the field on which a later field's type depends, define by cases an `abbrev` that returns the later one, and take a path library's `ap` of it; else ");
        }
        to.words("list the missing equation with its arguments, or rewrite by `rw` or `simp`");
    }
}

impl Worded for Taken {
    /// Between backticks; of one that a law has given, with the reason behind them.
    fn word(&self, to: &mut Wording) {
        to.words("`");
        match self {
            Taken::Entry { entry } => to.quoted(entry),
            Taken::Hypothesis { name: Some(name) } => to.name(name),
            Taken::Hypothesis { name: None } => to.words("(a hypothesis)"),
            Taken::Field { field: term } | Taken::Instance { instance: term } => to.term(term),
            Taken::InstanceNotCopied { entry, sides } => {
                to.quoted(entry).words(" : ").clause(sides)
            }
            Taken::ByALaw { sides, .. } | Taken::Unnamed { sides } => to.clause(sides),
        };
        to.words("`");
        if let Taken::ByALaw { law, from, .. } = self {
            to.words(" (since ").words(law.in_words());
            to.words(" and `").clause(from).words("` holds)");
        }
    }
}

impl Worded for ShownSides {
    fn word(&self, to: &mut Wording) {
        to.term(&self.left).words(" ≡ ").term(&self.right);
    }
}

impl Worded for NotConcluded {
    /// A sentence that begins with the full stop of what stands before it.
    fn word(&self, to: &mut Wording) {
        let nothing_from = |to: &mut Wording, from: &ShownSides| {
            to.words(". `cc` concluded nothing from `").clause(from);
        };
        match self {
            NotConcluded::PathConstructor { from, data_type } => {
                nothing_from(to, from);
                to.words("`: the declaration of `").term(data_type);
                to.words("` has a path constructor, for which the function by cases that would prove it has no case (the constructors of a type that has a path constructor need be neither injective nor apart)");
            }
            NotConcluded::FieldDependsOnAnEarlierOne { from, field } => {
                to.words(". `cc` did not conclude `").clause(field);
                to.words("` from `").clause(from);
                to.words("`: the type of that field depends on an earlier field, and `cc` concludes only about the others");
            }
            NotConcluded::ProofIsNotWellTyped { from } => {
                nothing_from(to, from);
                to.words("`: the proof of it that was read off is not well typed");
            }
            NotConcluded::ProofTakesAnOpenEntry { from } => {
                nothing_from(to, from);
                to.words("`: the proof of it takes an entry of the list that leaves an argument open and cannot be copied, and such an entry is settled only once the goal's sides are joined. Write the entry's implicit arguments");
            }
        }
    }
}

impl LawOfConstructors {
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            LawOfConstructors::Injective => "a constructor is injective",
            LawOfConstructors::Apart => "two constructors are apart",
            LawOfConstructors::EqualFields => "equal records have equal fields",
        }
    }
}

/// `n` with a comma between each three digits: 1,000,000.
pub(crate) fn in_threes(to: &mut Wording, n: u64) {
    let mut unit = 1;
    while n / unit >= 1000 {
        unit *= 1000;
    }
    to.number(n / unit);
    while unit > 1 {
        unit /= 1000;
        let group = n / unit % 1000;
        to.words(",").number(group / 100);
        to.number(group / 10 % 10).number(group % 10);
    }
}

impl BoundOnComputing {
    /// The words before the bound's figure, and after it.
    pub(crate) fn what_was_left_out(&self) -> (&'static str, &'static str) {
        let before = match self {
            BoundOnComputing::OneForm => {
                return (
                    "a form of a term or a type took more than ",
                    " steps to read, and was left out",
                );
            }
            BoundOnComputing::ALaterType => {
                return (
                    "after two such types, another took more than ",
                    " steps to read, and was left out",
                );
            }
            BoundOnComputing::FormsInBetween => {
                "a term's definitions were not opened one at a time, or not to the end, since that had taken its "
            }
            BoundOnComputing::NormalForms => {
                "a term was not computed to its normal form, since that had taken its "
            }
            BoundOnComputing::ConstructorsPutIn => {
                "putting the constructors that the equations give into the terms was broken off, since that had taken its "
            }
            BoundOnComputing::KernelsLook => {
                "a term so written was not looked at by the kernel, and so not computed, since that had taken its "
            }
            BoundOnComputing::Sides => {
                "a side of the goal or of an equation was not computed to its normal form, since computing the sides had taken its "
            }
            BoundOnComputing::StepsOfLaws => {
                "the use of the laws of constructors was broken off, since that had taken its "
            }
        };
        (before, " steps")
    }
}
