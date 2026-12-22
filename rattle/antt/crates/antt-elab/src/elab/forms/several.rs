// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `cap` finds, and what several tactics share, as data and in words.

use super::*;

antt_elab::shaped! {
/// What the code of this file finds: `cap`'s, and what several of antt's tactics share. Whose call it was: [`antt_elab::matter::ByATactic::tactic`].
pub enum Finding of a tactic {
    /// What `cap` was given is no element of a composite type, `hcom r s A [ φ ↦ z. B ]`.
    CapOfWhatIsOfNoCompositeType = "cap-of-what-is-of-no-composite-type" in TypeMismatch, CallIllFormed { its_type: ShownTerm },
    /// The type of what `cap` was given is an open unknown.
    CapOfWhatHasAnUnknownType = "cap-of-what-has-an-unknown-type" in TypeMismatch, NotDeterminedYet { its_type: Box<Undetermined> },
    /// A call of `simp`, `rw` or `rw⁻¹` with no last argument: what it leaves of the goal must then be a path whose two ends are equal, which the constant path proves, and it is none.
    LeavesNoPathToClose = "tactic-leaves-no-path-to-close" in NoProofFound, NothingFound {
        /// the tactic, by the name that `Prim` exports it under
        tactic: NamedItem,
        /// what the call leaves of the goal
        left: ShownTerm,
    },
    /// An entry of `first_of` is no call of a tactic that has lists alone.
    NoCallWithListsAlone = "first-of-no-call-with-lists-alone" in TacticRefused, CallIllFormed,
    // TODO: rebuild `vproj`, `cap` and `tcoe` with the occurrence abstracted (a known fault)
    /// The walk that the rewriting tactics share found an occurrence beneath a stuck form that it does not build anew.
    OccurrenceCannotBeAbstractedYet = "tactic-occurrence-cannot-be-abstracted-yet" in NotYetSupported, NotYetSupported { beneath: StuckForm },
    /// Something that the call goes by is not determined yet, and the call can wait for it (spec §4.13, "What a call goes by"). The elaborator's own refusal says which unknown is open.
    WaitsForWhatItGoesBy = "tactic-waits-for-what-it-goes-by" in RewriteUndetermined, NotDeterminedYet {
        /// the tactic, by the name that `Prim` exports it under
        tactic: NamedItem,
        /// what is not determined: a hypothesis, a term of the call's list, or the goal
        goes_by: GoesBy,
        /// whether the unknown stands in the type of what the call goes by, or in its value
        open_in: TypeOrValue,
        refusal: HeldMessage,
    },
    /// The call stands in a statement, or in a body that unfolds for other declarations, and its goal or context is not determined yet (spec §4.13, "Where others read the term"). The elaborator's own refusal says which unknown is open.
    WaitsWhereItsTermIsRead = "tactic-waits-where-its-term-is-read" in RewriteUndetermined, NotDeterminedYet {
        tactic: NamedItem,
        refusal: HeldMessage,
    },
    /// What a call of `rw`, `rw⁻¹` or `simp` is to rewrite is a pretype. The call's result is a coercion along a line of types, and each type on that line must be in some `Type ℓ`.
    RewritesIntoAPretype = "tactic-rewrites-into-a-pretype" in RewriteIntoPretype, CallIllFormed {
        /// the tactic, by the name that `Prim` exports it under
        tactic: NamedItem,
        rewrites: Rewritten,
        /// the goal, or the hypothesis's type
        whole: ShownTerm,
        /// set where functions from `𝕀` are all that makes it a pretype: the refusal then says how to write the type of lines
        only_lines: Option<OnlyLines>,
    },
}
}

antt_elab::shaped! {
/// Something that a tactic's call goes by.
pub enum GoesBy {
    /// a variable in reach
    Hypothesis {
        /// The one name by which a text can write the variable where the call stands, as its binder has it, with no escape written. `None`: there is no such name.
        name: Option<NamedItem>,
    },
    /// a term of the call's list
    ListedTerm {
        /// as it is written, cut after 60 bytes
        entry: Quoted,
    },
    /// the call's goal
    Goal,
}
}

antt_elab::shaped! {
/// What a call rewrites.
pub enum Rewritten {
    /// the goal: `rw L t`, `rw L`; `simp L t`, `simp L`
    TheGoal,
    /// the type of a term in hand: `rw L at h`, `simp L at h`
    TheTypeOfAHypothesis,
}
}

antt_elab::shaped! {
/// A variable's type, or the value that a `let` has bound it to.
pub enum TypeOrValue {
    /// its type
    Type,
    /// its value
    Value,
}
}

antt_elab::shaped! {
/// A stuck form beneath which the walk does not abstract an occurrence.
pub enum StuckForm {
    /// a `vproj` or a `cap`
    VprojOrCap,
    /// a total-space coercion
    Tcoe,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::CapOfWhatIsOfNoCompositeType { its_type } => {
                to.words("`cap` takes the cap of an element of a composite type, `hcom r s A [ φ ↦ z. B ]`, but this has type `");
                to.term(its_type).words("` (where the context makes `r` equal to `s` such a type IS `A`, and where it makes a face hold it is that face's `B` at `s`: no `cap` is written there)");
            }
            Finding::CapOfWhatHasAnUnknownType { its_type } => {
                to.words("`cap` takes the cap of an element of a composite type, but this has a type not yet determined here");
                its_type.which_it_is(to);
                its_type.or_else(to);
                to.words(
                    "give the element a type (annotate its binder, or bind it with a typed `let`)",
                );
            }
            Finding::LeavesNoPathToClose { tactic, left } => {
                to.words("`").name(tactic).words("` has no last argument, so what it leaves must be a path whose two ends are equal, and `");
                to.term(left).words("` is none");
                to.advice()
                    .words("give a proof of that as the last argument, `");
                to.name(tactic).words(" L t` (`").name(tactic);
                to.words(" L ?` shows it as a hole's goal), or add what is missing to the list");
            }
            Finding::NoCallWithListsAlone => {
                to.words("`first_of` takes a list of calls of tactics, each with a list or nothing and no other argument, such as `first_of (search L, grind L')`");
            }
            Finding::OccurrenceCannotBeAbstractedYet { beneath } => {
                to.words("an occurrence beneath a stuck ")
                    .words(match beneath {
                        StuckForm::VprojOrCap => "`vproj` or `cap`",
                        StuckForm::Tcoe => "total-space coercion",
                    })
                    .words(" cannot be abstracted yet")
                    .advice()
                    .words("write the motive with `subst`");
            }
            Finding::WaitsForWhatItGoesBy {
                tactic, refusal, ..
            } => {
                to.words("`").name(tactic).words("`: ").held(refusal);
                to.words(". `")
                    .name(tactic)
                    .words("` goes by that, and waits until it is known");
            }
            Finding::WaitsWhereItsTermIsRead { tactic, refusal } => {
                to.words("`").name(tactic).words("`: ").held(refusal);
                to.words(". In a signature, a `data` or `record` declaration, a `mod` or `open` line, or the body of an `abbrev` or `unfoldable` definition, a tactic is called only when its goal and every variable around it are determined");
            }
            Finding::RewritesIntoAPretype {
                tactic,
                rewrites,
                whole,
                only_lines,
            } => {
                let rewrites = rewrites.in_words();
                to.words("`").name(tactic);
                to.words("` rewrites by a coercion, which needs ")
                    .words(rewrites);
                to.words(" to be a type in some `Type ℓ`; ").words(rewrites);
                to.words(" `").term(whole).words("` is a pretype");
                if let Some(only_lines) = only_lines {
                    to.clause(only_lines);
                }
            }
        }
    }
}

impl Rewritten {
    pub(crate) fn in_words(&self) -> &'static str {
        match self {
            Rewritten::TheGoal => "the goal",
            Rewritten::TheTypeOfAHypothesis => "the hypothesis's type",
        }
    }
}

impl GoesBy {
    /// As the elaborator's refusal and a note call it.
    pub(crate) fn in_words(&self) -> String {
        match self {
            GoesBy::Hypothesis { name: Some(name) } => {
                format!("the hypothesis `{}`", name.spelled())
            }
            GoesBy::Hypothesis { name: None } => "a hypothesis".to_string(),
            GoesBy::Goal => "the goal".to_string(),
            GoesBy::ListedTerm { entry } => {
                format!("the listed term `{}`", entry.text().unwrap_or("…"))
            }
        }
    }
}
