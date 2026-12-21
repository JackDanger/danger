// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Internal`: a check of antt's own has failed. antt is at fault, or Rust code that it ran (a tactic, a native extension), and not the text. So far: what the session finds
//! where it compiles a `mutual` block of functions, and where what antt itself derives or generates for a declaration is refused by the kernel or stops on an internal check; what
//! stops a module by such a fault (a checked artifact, the header, the prelude, a native extension's module); two refusals that the session tells anew as antt's
//! fault; a tactic that answers otherwise than its call's shape says; and a declaration whose elaboration, or the normal form shown for one of
//! its holes, stops on an internal check.
//!
//! No TEXT is known to reach any of these but the two on a tactic, which take a tactic that breaks its word, as a plug-in's may. Most say that code of antt's has broken a promise to other code
//! of antt's. (Faults that `tests/faults.rs` plants reach eight.) Two take something from outside: `checked-artifact-failed-to-load-part-way`, a cache file that was changed by another hand, which
//! the command line can draw; `module-of-a-native-extension-is-misnamed`, a host's Rust code. `elaboration-stopped-on-an-internal-check` is what a text meets when a panic stops a
//! declaration's task and no comparison had waited.

use super::at_a_limit::Stretch;
use super::matches::{
    self, Asked, Clause, Client, ComparedAt, Derived, Entry, Invariant, Of, Skeleton, Valued,
};
use super::{FilePath, HeldMessage, NamedItem, NamedModule, NotYet, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in Internal {
    /// A module's checked artifact was refused when some of its rows were in already: the module is not checked in this run.
    CheckedArtifactFailedToLoadPartWay = "checked-artifact-failed-to-load-part-way" {
        module: Box<NamedModule>,
        artifact: Box<FilePath>,
        /// it lies in a directory below the cache, which the session only reads, and not in the cache's own
        lies_below: bool,
        why: Box<NotYet>,
        retired: Retired,
    },
    /// The kernel refuses a definition that antt derives for a `data` declaration, and not for a limit. The type and its constructors are admitted.
    DerivedDefinitionRejectedByTheKernel = "derived-definition-rejected-by-the-kernel" {
        definition: Box<NamedItem>,
        sentence: Box<NotYet>,
    },
    /// An internal check of antt's failed while a declaration was elaborated, and its task stopped there. The error's place is the declaration's or the block's first name, or the value of an
    /// `open` line.
    ElaborationStoppedOnAnInternalCheck = "elaboration-stopped-on-an-internal-check" {
        /// what the check said
        what: Box<NotYet>,
        /// the text that was being elaborated; none: no place was kept
        at: Option<Box<Stretch>>,
    },
    /// The header that antt read from a module's text before it parsed the text is not the parsed text's.
    HeaderReadBeforeParsingIsNotThatOfTheParsedText = "header-read-before-parsing-is-not-that-of-the-parsed-text" {
        module: Box<NamedModule>,
    },
    /// A file stopped at a `use` line or by a path because the module could not be had, and what had stopped that module is a fault of antt's. So nothing is wrong with the file.
    /// The words are the refusal, as it stood.
    ImportedModuleStoppedOnAFaultOfAntt = "imported-module-stopped-on-a-fault-of-antt" {
        /// the refusal
        refusal: HeldMessage,
    },
    /// A fault of antt's: a derived definition that the shape of a data type's declaration promises is not there, and was not refused (the matches specification, 18.6).
    MatchInternalDerivedDefinitionWanting = "match-internal-derived-definition-wanting" {
        of: Box<Of>,
        /// the data type
        data_type: Box<NamedItem>,
        /// which derived definition
        wanted: Derived,
    },
    /// A fault of antt's: the compiler of matches hands a judgment a value that has not the type with which it is handed over (the matches specification, 19.9); looked for in debug builds.
    MatchInternalValueIllTypedAtAJudgment = "match-internal-value-ill-typed-at-a-judgment" {
        of: Box<Of>,
        /// the value, with the type with which it was handed over
        value: Box<Valued>,
        /// which rule of the matches specification was asking, and which of its premises
        asked: Option<Box<Asked>>,
    },
    /// A fault of antt's: the kernel refuses the term that was made for a match, elsewhere than at a face, an overlap or the check of a clause (the matches specification, 18.4).
    MatchInternalRejectedByTheKernel = "match-internal-rejected-by-the-kernel" {
        of: Box<Of>,
        /// which rule of the matches specification was asking, and which of its premises
        asked: Option<Box<Asked>>,
        /// what was in scope
        state: Vec<Entry>,
        /// the kernel's refusal, whole: its kind, its words and its own data
        refusal: HeldMessage,
    },
    /// A fault of antt's: where the statement of a clause comes to the clause's body, a conversion fails, or one of the pattern's names has two values (the matches specification, 13.8).
    MatchInternalStatementAndTermDifferAtAClausesBody = "match-internal-statement-and-term-differ-at-a-clauses-body" {
        of: Box<Of>,
        /// the two values
        compared: Box<ComparedAt>,
        /// the pattern's name that has two values, where that is the fault
        name: Option<Box<NamedItem>>,
    },
    /// A fault of antt's: a value was found to depend neither on a variable nor on what stands after it, and no spelling of the value without them, no witness, could be made (the matches
    /// specification, 17.2).
    MatchInternalNoWitnessFound = "match-internal-no-witness-found" {
        of: Box<Of>,
        /// the value, with its type
        value: Box<Valued>,
        /// the variable on which it does not depend
        before: Box<Entry>,
        /// for whom the witness was wanted
        client: Client,
        /// the part at which the walk ended
        part: Box<Valued>,
        /// the entry that heads it; none where the walk ended at a form that it does not enter
        headed_by: Option<Box<Entry>>,
    },
    /// A fault of antt's: the first thing at which the compiler of matches stopped was asked for, and it had stopped at nothing (the matches specification, 19.7).
    MatchInternalFirstStopAskedForWithNone = "match-internal-first-stop-asked-for-with-none" {
        of: Box<Of>,
    },
    /// A fault of antt's: an invariant of the state of the compiler of matches fails (the matches specification, 3.9); looked for in debug builds.
    MatchInternalStateBreaksAnInvariant = "match-internal-state-breaks-an-invariant" {
        of: Box<Of>,
        /// which invariant
        invariant: Invariant,
        /// what was in scope
        state: Vec<Entry>,
    },
    /// A fault of antt's: the statement of a clause and the compiled match disagree on whether a case is refuted (the matches specification, 13.5).
    MatchInternalStatementAndTreeDifferOnACase = "match-internal-statement-and-tree-differ-on-a-case" {
        of: Box<Of>,
        /// the clause, or the case of an `elim`
        clause: Box<Clause>,
        /// the case, as a clause's left-hand side
        case: Box<Skeleton>,
        /// whether the compiled match refutes it; the statement says the opposite
        tree_refutes: bool,
    },
    /// A fault of antt's: a witness, a value's spelling without a variable on which it does not depend, does not convert with the value (the matches specification, 17.1); looked for in debug builds.
    MatchInternalWitnessDiffersFromItsValue = "match-internal-witness-differs-from-its-value" {
        of: Box<Of>,
        /// the witness, and the value
        compared: Box<ComparedAt>,
    },
    /// A fault of antt's: a witness, a value's spelling without a variable on which it does not depend, names that variable (the matches specification, 17.1).
    MatchInternalWitnessNamesWhatItAvoids = "match-internal-witness-names-what-it-avoids" {
        of: Box<Of>,
        /// the witness, with its type
        witness: Box<Valued>,
        /// the variable that it names
        names: Box<Entry>,
    },
    /// A native extension's module has a name that no such module may have. The mistake is in the extension's Rust code.
    ModuleOfANativeExtensionIsMisnamed = "module-of-a-native-extension-is-misnamed" {
        extension: Box<NamedItem>,
        module: Box<NamedModule>,
    },
    /// The built-in prelude, or a built-in module, did not elaborate.
    PreludeFailedToElaborate = "prelude-failed-to-elaborate" { why: Box<NotYet> },
    /// A plug-in stated a module as an import of the module that it builds, and the loader neither loaded that module nor said why not. `refused`: the stated line, with the sentence
    /// that says so as its reason.
    StatedImportNeitherLoadedNorRefused = "stated-import-neither-loaded-nor-refused" {
        refused: Box<crate::message::ImportRefused>,
    },
    /// A call whose shape is checked against a type, and the tactic answered with a term and a type of its own. The fault is the tactic's.
    TacticGaveATypeWhereItIsChecked = "tactic-gave-a-type-where-it-is-checked" { tactic: NamedItem },
    /// A call whose shape states its own type, and the tactic answered with a term alone. The fault is the tactic's.
    TacticGaveNoTypeWhereItStatesOne = "tactic-gave-no-type-where-it-states-one" { tactic: NamedItem },
}
}

/// " (it was elaborating the text at 3:1–3:20)", if the place was kept.
pub(super) fn it_was_elaborating(to: &mut Wording, at: Option<&Stretch>) {
    if let Some(at) = at {
        to.words(" (it was elaborating the text at ");
        at.word(to);
        to.words(")");
    }
}

shaped! {
/// What became of an artifact that failed to load and must not be met again (`session::retire_artifact`). `on`: why no marker could be written, in the system's words.
pub enum Retired {
    /// a source-only marker stands in its place
    Marked,
    /// no marker could be written, but the file is gone
    Removed,
    /// neither: the next run will meet the same file
    Stuck { on: Box<NotYet> },
    /// the file lies below the cache, where it stays, and no marker could be written in the cache's own directory to hide it
    StaysBelow { on: Box<NotYet> },
}
}

impl Worded for Retired {
    fn word(&self, to: &mut Wording) {
        match self {
            Retired::Marked => {
                to.words("it is now recorded source-only — re-run (or run without the cache)");
            }
            Retired::Removed => {
                to.words("it has been removed from the cache — re-run (or run without the cache)");
            }
            Retired::Stuck { on } => {
                to.words("it could NOT be recorded source-only or removed (")
                    .not_yet(on)
                    .words("), so every run that uses the cache will stop here the same way until the cache directory can be written — run without the cache meanwhile");
            }
            Retired::StaysBelow { on } => {
                to.words("it lies in a directory that this check only reads, and it could NOT be recorded source-only in the cache directory (")
                    .not_yet(on)
                    .words("), so every run over these directories will stop here the same way until the cache directory can be written or that file is made anew — run without the cache meanwhile");
            }
        }
    }
}

/// How each finding of the compiler of matches begins, as antt's other sentences of this kind do: by the part of antt that is at fault.
fn opening_of_a_match(to: &mut Wording) {
    to.words("internal error in the compiler of matches: ");
}

/// How each of them ends. (No advice: there is nothing for the author to write otherwise.)
fn close_of_a_match(to: &mut Wording) {
    to.words("; antt is at fault, not the file: please report this with the file");
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::CheckedArtifactFailedToLoadPartWay {
                artifact,
                why,
                retired,
                ..
            } => {
                to.words("the module was not checked, because its checked artifact ")
                    .path(artifact)
                    .words(" failed to load part-way (")
                    .not_yet(why)
                    .words("); ");
                to.clause(retired)
                    .words(". This is a bug in antt, not in the module: please report it, with the module's text");
            }
            Finding::DerivedDefinitionRejectedByTheKernel {
                definition,
                sentence,
            } => {
                to.words("internal error: the derived definition `")
                    .name(definition)
                    .words("` was rejected by the kernel: ")
                    .not_yet(sentence)
                    .words("; the type and its constructors are admitted, but nothing is derived for it; please report this");
            }
            Finding::HeaderReadBeforeParsingIsNotThatOfTheParsedText { module } => {
                to.words("module `")
                    .name(&module.0)
                    .words("`: the header that antt read from its text before parsing it is not that of the parsed text, so it was not checked: a bug in antt, not in the module; please report this with the file");
            }
            Finding::ImportedModuleStoppedOnAFaultOfAntt { refusal } => {
                to.held(refusal);
            }
            Finding::MatchInternalDerivedDefinitionWanting { data_type, .. } => {
                opening_of_a_match(to);
                to.words("a definition that is derived from the declaration of `");
                to.name(data_type).words("` is wanting");
                close_of_a_match(to);
            }
            Finding::MatchInternalValueIllTypedAtAJudgment { value, .. } => {
                opening_of_a_match(to);
                to.words("`");
                to.term(&value.value)
                    .words("` was taken to have the type `")
                    .term(&value.ty)
                    .words("`, and has not");
                close_of_a_match(to);
            }
            Finding::MatchInternalRejectedByTheKernel { refusal, .. } => {
                opening_of_a_match(to);
                to.words("the kernel refuses the term that was made for this match: ");
                // (what it found, and not what it advises: that would be advice on a term that nobody wrote)
                to.what_it_found(refusal);
                close_of_a_match(to);
            }
            Finding::MatchInternalStatementAndTermDifferAtAClausesBody { compared, .. } => {
                opening_of_a_match(to);
                to.words("the statement of a clause and the compiled match give a pattern's variable two values: ");
                to.clause(&**compared);
                close_of_a_match(to);
            }
            Finding::MatchInternalNoWitnessFound { value, before, .. } => {
                opening_of_a_match(to);
                to.words("no spelling was found of `");
                to.term(&value.value)
                    .words("` that stands before ")
                    .clause(&**before);
                close_of_a_match(to);
            }
            Finding::MatchInternalFirstStopAskedForWithNone { .. } => {
                opening_of_a_match(to);
                to.words("it ended with nothing to tell");
                close_of_a_match(to);
            }
            Finding::MatchInternalStateBreaksAnInvariant { of, invariant, .. } => {
                opening_of_a_match(to);
                to.words("an invariant of its state is broken");
                to.words(match invariant {
                    Invariant::Telescope => " (the context is no well-typed telescope)",
                    Invariant::NamesWhatHasLeft => " (a value names a variable that has left)",
                    Invariant::Slots => " (a pattern's value has not its type)",
                    Invariant::Order => " (the order of the context)",
                });
                matches::in_the_case(to, of);
                close_of_a_match(to);
            }
            Finding::MatchInternalStatementAndTreeDifferOnACase { clause, case, .. } => {
                opening_of_a_match(to);
                to.words("the statement of clause ");
                to.number(u64::from(clause.number))
                    .words(" and the compiled match disagree on whether the case `")
                    .clause(&**case)
                    .words("` can arise");
                close_of_a_match(to);
            }
            Finding::MatchInternalWitnessDiffersFromItsValue { compared, .. } => {
                opening_of_a_match(to);
                to.words("a respelled value differs from the value: ");
                to.clause(&**compared);
                close_of_a_match(to);
            }
            Finding::MatchInternalWitnessNamesWhatItAvoids { witness, names, .. } => {
                opening_of_a_match(to);
                to.words("the spelling `");
                to.term(&witness.value)
                    .words("` names ")
                    .clause(&**names)
                    .words(", which it was to avoid");
                close_of_a_match(to);
            }
            Finding::ModuleOfANativeExtensionIsMisnamed { extension, module } => {
                to.words("the native extension `")
                    .name(extension)
                    .words("` cannot be loaded: its module is named `")
                    .name(&module.0)
                    .words("`, but a native extension's module name must be `")
                    .words(crate::session::NATIVE_MODULE_PREFIX)
                    .words("<Name>`, with no further dot. This is a mistake in the extension's Rust code, not in the files being checked.");
            }
            Finding::PreludeFailedToElaborate { why } => {
                to.words("internal error: the built-in prelude failed to elaborate (")
                    .not_yet(why)
                    .words("); please report this");
            }
            Finding::ElaborationStoppedOnAnInternalCheck { what, at } => {
                to.words("internal error in antt: an internal check of antt's failed while this was being elaborated (")
                    .not_yet(what)
                    .words(")");
                it_was_elaborating(to, at.as_deref());
                to.words("; antt is at fault, not the file. Nothing of it is admitted (for the first declaration of a `mutual` block: nothing of the block; an `open` admits nothing anyway), and the rest of the file is checked; please report this with the file");
            }
            Finding::StatedImportNeitherLoadedNorRefused { refused } => {
                to.refused_import(refused);
            }
            Finding::TacticGaveATypeWhereItIsChecked { tactic } => {
                to.words("a fault in the tactic `")
                    .name(tactic)
                    .words("`, not in your text: a call written this way is checked against a type, and the tactic gave a term with a type of its own");
            }
            Finding::TacticGaveNoTypeWhereItStatesOne { tactic } => {
                to.words("a fault in the tactic `")
                    .name(tactic)
                    .words("`, not in your text: a call written this way states its own type, and the tactic gave a term without one");
            }
        }
    }
}

impl Finding {
    /// The match that this finding is about, if it is one of the compiler of matches' findings ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchInternalDerivedDefinitionWanting { of, .. }
            | Finding::MatchInternalValueIllTypedAtAJudgment { of, .. }
            | Finding::MatchInternalRejectedByTheKernel { of, .. }
            | Finding::MatchInternalStatementAndTermDifferAtAClausesBody { of, .. }
            | Finding::MatchInternalNoWitnessFound { of, .. }
            | Finding::MatchInternalFirstStopAskedForWithNone { of, .. }
            | Finding::MatchInternalStateBreaksAnInvariant { of, .. }
            | Finding::MatchInternalStatementAndTreeDifferOnACase { of, .. }
            | Finding::MatchInternalWitnessDiffersFromItsValue { of, .. }
            | Finding::MatchInternalWitnessNamesWhatItAvoids { of, .. } => Some(of),
            _ => None,
        }
    }
}
