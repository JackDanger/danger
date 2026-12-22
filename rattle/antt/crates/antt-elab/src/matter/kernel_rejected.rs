// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `KernelRejected`: what the ELABORATOR refuses ahead of the kernel, under the kernel's own kinds, so that the refusal stands at the text that is at fault and not at the whole term; and because
//! the elaborator may evaluate a term before the kernel has checked it. The kernel's own refusals are here too, under whichever kind each has (`of ItsOwn`):
//! their sentences are still words.

use super::at_a_limit::WhereATaskStopped;
use super::clauses::OnlyLines;
use super::reason::Reason;
use super::{NamedItem, NotYet, Quoted, ShownTerm, Worded, Wording};
use crate::elab::error::{Limit, LimitMet};

shaped! {
/// What is found.
pub enum Finding in KernelRejected {
    /// A limit was met while a record's projection functions were built. The record and its fields are admitted, and no projection function is. The error's place is the record's name.
    BuildingProjectionFunctionsMetALimit = "building-projection-functions-met-a-limit" of ResourceLimit {
        met: LimitMet,
    },
    /// A face of an extension type, over its own dimensions alone, can never hold. The error's place is the face's formula.
    DeadFaceOfAnExtensionType = "dead-face-of-an-extension-type" of ExtBoundaryScope { face: ShownTerm },
    /// The kernel refuses a definition that antt derives for a `data` declaration, because it stands at too large a universe level: the derived definitions stand a level above the type. The type
    /// and its constructors are admitted, and nothing is derived. The error's place is the type's name.
    DerivedDefinitionAtTooLargeALevel = "derived-definition-at-too-large-a-level" of LevelTooLarge {
        definition: Box<NamedItem>,
        /// what the kernel said
        sentence: Box<NotYet>,
    },
    /// A definition that antt derives for a `data` declaration met a limit, as it was built or as the kernel checked it. The type and its constructors are admitted, and nothing is derived. The error's place is the type's name.
    DerivedDefinitionMetALimit = "derived-definition-met-a-limit" of ResourceLimit {
        definition: Box<NamedItem>,
        /// which limit, if the refusal named it
        limit: Option<Limit>,
        /// what was said of it: by the kernel, where it stood and the limit's own sentence; by the code that builds the definition, which counts the nodes that it makes against the step limit; or, of
        /// the arena or the stack while the term is built, the limit's own sentence and nothing before it
        sentence: Box<NotYet>,
    },
    /// The kernel refuses a term or a declaration, or meets a limit while it checks one. The error's place is the part that the kernel names, if it names one that stands in the text.
    RefusedByTheKernel = "refused-by-the-kernel" of ItsOwn {
        refused: Box<Refused>,
        /// whose the open levels are that the sentence shows, and the variables that the text at the place cannot write, and which definitions among its terms have holes
        whose: Reason,
    },
    /// A limit was met while a declaration was elaborated. antt could not tell whether the text is right. The error's place is the declaration's name, or the value of an `open` line.
    /// If `stopped` has fewer steps than `met`, the kernel's check met the step limit first, and `stopped` tells of a second elaboration, which was cut short.
    ElaborationMetALimit = "elaboration-met-a-limit" of ResourceLimit {
        met: LimitMet,
        stopped: Box<WhereATaskStopped>,
    },
    /// The empty system stands at a partial type `[ψ] → A` whose ψ does not hold already.
    EmptySystemAtAPartialType = "empty-system-at-a-partial-type" of CofibrationNotEntailed {
        /// ψ
        needed: ShownTerm,
    },
    /// The empty system stands at a partial type `[ψ] → A` whose ψ holds already.
    EmptySystemWhereOneMustBeDefined = "empty-system-where-one-must-be-defined" of CofibrationNotEntailed {
        /// ψ; none: it was decided already where the type was formed, and would be printed as the true cofibration
        needed: Option<ShownTerm>,
    },
    /// A face of an extension type mentions a cofibration variable. The error's place is the face's formula.
    FaceMentionsACofibrationVariable = "face-mentions-a-cofibration-variable" of ExtBoundaryScope {
        written: Box<FaceOfAnExtensionType>,
    },
    /// A face of an extension type mentions a dimension that is bound outside the type. The error's place is the face's formula.
    FaceMentionsAnOuterDimension = "face-mentions-an-outer-dimension" of ExtBoundaryScope {
        /// the dimension; none: antt finds no name for it, and calls it `k`
        outer: Option<NamedItem>,
        /// the formula has a `∀`, and mentions the dimension once that is eliminated
        after_a_forall: bool,
        written: Box<FaceOfAnExtensionType>,
    },
    /// The faces of a system at a partial type `[ψ] → A` do not cover ψ, which has one branch.
    FacesDoNotCoverAPartialType = "faces-do-not-cover-a-partial-type" of CofibrationNotEntailed {
        /// ψ
        needed: ShownTerm,
    },
    /// The faces of a system at a partial type `[ψ] → A` do not cover some of the several branches of ψ.
    FacesDoNotCoverBranchesOfAPartialType = "faces-do-not-cover-branches-of-a-partial-type" of CofibrationNotEntailed {
        /// ψ
        needed: ShownTerm,
        /// the branches on all of which no face holds
        bare: Vec<ShownTerm>,
    },
    /// The faces of a system that stands as a term or as a type do not cover the context.
    FacesDoNotCoverTheContext = "faces-do-not-cover-the-context" of CofibrationNotEntailed {
        /// the faces' disjunction
        together: ShownTerm,
    },
    /// The faces of a system at a partial type `[ψ] → A` whose ψ holds already do not cover the context.
    FacesDoNotCoverWhereOneMustBeDefined = "faces-do-not-cover-where-one-must-be-defined" of CofibrationNotEntailed {
        /// ψ; none: it was decided already where the type was formed, and would be printed as the true cofibration
        needed: Option<ShownTerm>,
    },
    /// An `hcom` is checked against a pretype.
    HcomInAPretype = "hcom-in-a-pretype" of NotKan {
        expected: ShownTerm,
        only_lines: Option<OnlyLines>,
    },
    /// A limit was met while a `data` declaration was read for the definitions that antt derives from it, before any of them was built. The type and its constructors are admitted, and nothing is
    /// derived. The error's place is the type's name.
    PreparingTheDerivedDefinitionsMetALimit = "preparing-the-derived-definitions-met-a-limit" of ResourceLimit {
        /// the declaration's sorts: several, of a `mutual` block
        sorts: Vec<NamedItem>,
        /// which limit, if the refusal named it
        limit: Option<Limit>,
        /// the limit's own sentence, and after it which comparison was under way
        sentence: Box<NotYet>,
    },
    /// A `vin` is written at another dimension than the V type that it is checked against has. The error's place is the dimension.
    VinAtAnotherDimension = "vin-at-another-dimension" of ExpectedVType {
        written: ShownTerm,
        of_the_type: ShownTerm,
    },
    /// A `vproj` is written at another dimension than the V type of what it projects from has. The error's place is the dimension.
    VprojAtAnotherDimension = "vproj-at-another-dimension" of TypeMismatch {
        written: ShownTerm,
        of_the_type: ShownTerm,
    },
}
}

shaped! {
/// A face `φ ↦ u` of an extension type `(ī : 𝕀) → A [ … ]`, with what the sentence needs to propose other spellings.
pub struct FaceOfAnExtensionType {
    /// φ
    pub face: ShownTerm,
    /// ī
    pub dimensions: Vec<NamedItem>,
    /// A
    pub family: Family,
    /// u, as its author wrote it. (Where another front end built the tree, the sentence leaves it as `…`: see [`Family::AsPrinted`].)
    pub body: Quoted,
}
}

shaped! {
/// The family of an extension type, as a sentence sets it into a spelling that it proposes.
pub enum Family {
    /// the author's own text
    AsWritten { text: Quoted },
    /// antt's print of it, where another front end built the tree: that front end's words set into antt's spelling would be neither language
    AsPrinted { term: ShownTerm },
}
}

impl Worded for Family {
    /// In brackets unless it is one word, so that the proposed spellings are read as they are written.
    fn word(&self, to: &mut Wording) {
        let one_word = match self {
            Family::AsWritten { text } => !text.text().is_some_and(|text| text.contains(' ')),
            Family::AsPrinted { term } => !term.part().print().contains(' '),
        };
        if !one_word {
            to.words("(");
        }
        match self {
            Family::AsWritten { text } => to.quoted(text),
            Family::AsPrinted { term } => to.print_of(term),
        };
        if !one_word {
            to.words(")");
        }
    }
}

impl FaceOfAnExtensionType {
    /// "i j"
    fn telescope(&self, to: &mut Wording) {
        to.list(&self.dimensions, " ", |to, d| {
            to.name(d);
        });
    }

    /// u, or `…` where the family is antt's print: the proposed spellings hold none of another front end's words.
    fn body(&self, to: &mut Wording) {
        match self.family {
            Family::AsWritten { .. } => to.quoted(&self.body),
            Family::AsPrinted { .. } => to.words("…"),
        };
    }

    /// "the face `φ` mentions "
    fn mentions(&self, to: &mut Wording) {
        to.words("the face `").term(&self.face).words("` mentions ");
    }

    /// What an extension type's faces may mention, after what this one does.
    fn may_mention_only(&self, to: &mut Wording) {
        to.words("; an extension type's faces may mention only its own bound dimension(s) ")
            .list(&self.dimensions, ", ", |to, d| {
                to.words("`").name(d).words("`");
            })
            .words(
                " and `0`, `1` (otherwise the type is not Kan, so it is not an extension type): ",
            );
    }

    /// "(i j : 𝕀) → (A [ φ ↦ u ])", without the mark that opens it.
    fn the_subtype_under_the_binder(&self, to: &mut Wording) {
        to.words("(");
        self.telescope(to);
        to.words(" : 𝕀) → (")
            .clause(&self.family)
            .words(" [ ")
            .term(&self.face)
            .words(" ↦ ");
        self.body(to);
        to.words(" ])");
    }
}

/// "the expected type `[ψ] → …` needs this system defined"
fn needs(to: &mut Wording, needed: &ShownTerm) {
    to.words("the expected type `[")
        .term(needed)
        .words("] → …` needs this system defined");
}

/// That ψ holds already, and what follows of it.
fn holds_already(to: &mut Wording, needed: &Option<ShownTerm>) {
    match needed {
        None => {
            to.words("the cofibration of the expected partial type already holds, so this system must be defined everywhere here");
        }
        Some(needed) => {
            to.words("`").term(needed).words("` already holds and ");
            needs(to, needed);
        }
    }
}

/// "the definition `N.NoConfusion` generated from this declaration was refused"
fn the_definition_was_refused(to: &mut Wording, definition: &NamedItem) {
    to.words("the definition `")
        .name(definition)
        .words("` generated from this declaration was refused");
}

/// What follows from it, and what was said.
fn nothing_is_derived(to: &mut Wording, sentence: &NotYet) {
    to.words(" — the type and its constructors are admitted, but nothing is derived for it (no congruences, `NoConfusion` or `Below`), so matches that need injectivity or disjointness of its constructors, and structural calls more than one constructor deep, will not elaborate: ")
        .not_yet(sentence);
}

shaped! {
/// A refusal of the kernel's own.
pub struct Refused {
    /// the kernel's kind, which is the error's too
    pub kind: antt_terms::ErrorKind,
    /// what the kernel says, with what antt added where it received the refusal, such as where a limit was met
    pub sentence: NotYet,
    /// the terms that the sentence shows, in its order; none where the refusal was printed before it reached the elaborator, as that of a whole declaration is
    pub shows: Vec<ShownTerm>,
    /// the limit that was met, if the refusal names one
    pub limit: Option<Limit>,
}
}

impl Worded for Refused {
    fn word(&self, to: &mut Wording) {
        to.not_yet(&self.sentence);
        super::resource_limit::quotes_the_sentence_of(to, self.limit);
    }
}

impl Finding {
    /// Of a variant that is declared `of ItsOwn`.
    fn kind_that_it_holds(&self) -> antt_terms::ErrorKind {
        match self {
            Finding::RefusedByTheKernel { refused, .. } => refused.kind,
            _ => unreachable!("only a variant `of ItsOwn` is asked"),
        }
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::RefusedByTheKernel { refused, whose } => {
                to.clause(&**refused).clause(whose);
            }
            Finding::BuildingProjectionFunctionsMetALimit { met } => {
                to.words("building this record's projection functions was refused — the record and its fields are admitted, but no `R.f` is: ")
                    .limit_met(*met);
            }
            Finding::DeadFaceOfAnExtensionType { face } => {
                to.words("the face `")
                    .term(face)
                    .words("` can never hold, so its body would never be checked or used: an extension type refuses a dead face")
                    .advice()
                    .words("drop it (a cube with NO faces is written with the empty system `[ ]`)");
            }
            Finding::DerivedDefinitionAtTooLargeALevel {
                definition,
                sentence,
            } => {
                the_definition_was_refused(to, definition);
                nothing_is_derived(to, sentence);
            }
            Finding::DerivedDefinitionMetALimit {
                definition,
                limit,
                sentence,
            } => {
                the_definition_was_refused(to, definition);
                nothing_is_derived(to, sentence);
                super::resource_limit::quotes_the_sentence_of(to, *limit);
            }
            Finding::ElaborationMetALimit { met, stopped } => stopped.word(to, *met),
            Finding::EmptySystemAtAPartialType { needed } => {
                to.words("the empty system `[ ]` is defined nowhere, but ");
                needs(to, needed);
                to.words(" wherever `")
                    .term(needed)
                    .words("` holds")
                    .advice()
                    .words("give it faces that cover `")
                    .term(needed)
                    .words("`");
            }
            Finding::EmptySystemWhereOneMustBeDefined { needed } => {
                to.words("the empty system `[ ]` is defined nowhere, but here ");
                holds_already(to, needed);
                to.advice().words("give it a face that holds here");
            }
            Finding::FaceMentionsACofibrationVariable { written } => {
                written.mentions(to);
                to.words("a cofibration variable");
                written.may_mention_only(to);
                to.words("a type that depends on an arbitrary cofibration is the partial type `[ ")
                    .term(&written.face)
                    .words(" ] → ")
                    .clause(&written.family)
                    .words("` or the cubical subtype `")
                    .clause(&written.family)
                    .words(" [ ")
                    .term(&written.face)
                    .words(" ↦ ");
                written.body(to);
                to.words(" ]` — under the binder if a line of them is meant: `");
                written.the_subtype_under_the_binder(to);
                to.words("` — pretypes, written as such");
            }
            Finding::FaceMentionsAnOuterDimension {
                outer,
                after_a_forall,
                written,
            } => {
                let outer = |to: &mut Wording| {
                    match outer {
                        Some(outer) => to.name(outer),
                        None => to.words("k"),
                    };
                };
                written.mentions(to);
                to.words("`");
                outer(to);
                to.words("`, a dimension bound outside this type");
                if *after_a_forall {
                    to.words(" (after eliminating its `∀`)");
                }
                written.may_mention_only(to);
                to.words("if `");
                outer(to);
                to.words(
                    "` should be one of this cube's dimensions, bind it in the same telescope — `(",
                );
                outer(to);
                to.words(" ");
                written.telescope(to);
                to.words(" : 𝕀) → ")
                    .clause(&written.family)
                    .words(" [ … ]`; if the family restricted on a face of the OUTER `");
                outer(to);
                to.words(
                    "` is meant, that is the cubical subtype under the binder, parenthesized — `",
                );
                written.the_subtype_under_the_binder(to);
                to.words("` — a pretype, written explicitly");
            }
            Finding::FacesDoNotCoverAPartialType { needed } => {
                to.words("these faces do not cover `")
                    .term(needed)
                    .words("`, where ");
                needs(to, needed);
                to.words(": none of them holds on all of it")
                    .advice()
                    .words("add a face for the rest of it");
            }
            Finding::FacesDoNotCoverBranchesOfAPartialType { needed, bare } => {
                let ticked = |to: &mut Wording, branch: &ShownTerm| {
                    to.words("`").term(branch).words("`");
                };
                to.words("these faces do not cover `")
                    .term(needed)
                    .words("`, where ");
                needs(to, needed);
                to.words(": none of them holds on all of ")
                    .list(bare, ", nor on all of ", ticked)
                    .advice()
                    .words("add a face for ");
                match &bare[..] {
                    [only] => ticked(to, only),
                    _ => {
                        to.words("each");
                    }
                }
            }
            Finding::FacesDoNotCoverTheContext { together } => {
                to.words("these faces do not cover the context here: `")
                    .term(together)
                    .words("` is not entailed (a system must be total where it stands; under a face or a partial type it may be partial)");
            }
            Finding::FacesDoNotCoverWhereOneMustBeDefined { needed } => {
                to.words("these faces do not cover the context here, where ");
                holds_already(to, needed);
                to.words(": none of them holds on all of it")
                    .advice()
                    .words("add a face for the rest of it");
            }
            Finding::HcomInAPretype {
                expected,
                only_lines,
            } => {
                to.words("`hcom` composes in a Kan type (one in some `Type ℓ`), but the type expected here, `")
                    .term(expected)
                    .words("`, is a pretype: it is, or has inside it, a cubical subtype, a partial type, a function from `𝕀`, `𝔽` or a proof type");
                if let Some(only) = only_lines {
                    to.clause(only);
                }
                to.advice();
                if only_lines.is_some() {
                    to.words("if the type of lines is meant, write `(i : 𝕀) → A [ ]`; otherwise ");
                }
                to.words("put the `hcom` where the goal is the Kan type itself — for a function into a subtype write `λ x. hcom …`, which composes at the subtype's base and checks its faces");
            }
            Finding::PreparingTheDerivedDefinitionsMetALimit {
                sorts: _,
                limit,
                sentence,
            } => {
                to.words("the definitions that are generated from this declaration were refused before any was built");
                nothing_is_derived(to, sentence);
                super::resource_limit::quotes_the_sentence_of(to, *limit);
            }
            Finding::VinAtAnotherDimension {
                written,
                of_the_type,
            } => {
                to.words("this `vin` is written at the dimension `")
                    .term(written)
                    .words("`, but the type expected here is `V ")
                    .term(of_the_type)
                    .words(" …`: a `vin` takes the same dimension as its type")
                    .advice()
                    .words("write `")
                    .term(of_the_type)
                    .words("` here");
            }
            Finding::VprojAtAnotherDimension {
                written,
                of_the_type,
            } => {
                to.words("this `vproj` is written at the dimension `")
                    .term(written)
                    .words("`, but the element it projects from has type `V ")
                    .term(of_the_type)
                    .words(" …`: a `vproj` takes the same dimension as that type")
                    .advice()
                    .words("write `")
                    .term(of_the_type)
                    .words("` here");
            }
        }
    }
}
