// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ExpectedType`: something stands where a type is read, and is none.

use super::clauses::{BinderSort, OnlyLines};
use super::matches::{Asked, Of};
use super::reason::{Reason, Sortless};
use super::{NamedItem, Quoted, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ExpectedType {
    /// An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof.
    ArgumentOfAPrintedBlank = "argument-of-a-printed-blank" {
        /// the blank, as it is written
        blank: Quoted,
        argument_is: BinderSort,
    },
    /// The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe.
    ArgumentOfARecursiveFieldInNoUniverse = "argument-of-a-recursive-field-in-no-universe" {
        argument: Option<NamedItem>,
        argument_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The `B` of a V type `V r A B e` lies in no universe.
    BOfAVTypeInNoUniverse = "b-of-a-v-type-in-no-universe" {
        b_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts.
    BaseOfASubtype = "base-of-a-subtype" { base_is: BinderSort },
    /// `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized.
    BinderSortAsATerm = "binder-sort-as-a-term" { written: BinderSort },
    /// A function type's codomain is one of the binder sorts.
    CodomainOfAFunctionType = "codomain-of-a-function-type" { codomain_is: BinderSort },
    /// A cofibration stands where a term's type is synthesized.
    CofibrationAsATerm = "cofibration-as-a-term",
    /// A component of `×`, or a field's type in `record { … }`, lies in no universe.
    ComponentInNoUniverse = "component-in-no-universe" {
        /// it is a field's type in `record { … }`; else a component of `×`
        labeled: bool,
        component_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The family `A` of an extension type `(ī : 𝕀) → A [ … ]` lies in no universe.
    FamilyOfAnExtensionTypeInNoUniverse = "family-of-an-extension-type-in-no-universe" {
        family_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The type of a constructor's field that is not recursive lies in no universe.
    FieldOfAConstructorInNoUniverse = "field-of-a-constructor-in-no-universe" {
        field: Option<NamedItem>,
        field_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The type of a field of a `record` declaration lies in no universe.
    FieldOfARecordInNoUniverse = "field-of-a-record-in-no-universe" {
        field: NamedItem,
        field_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The type of an index of a `data` declaration lies in no universe.
    IndexInNoUniverse = "index-in-no-universe" {
        index: Option<NamedItem>,
        index_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// A `let` binds a dimension, a cofibration or a proof.
    LetBindsABinderSort = "let-binds-a-binder-sort" {
        binds: BinderSort,
        /// the `let`'s annotation says so; else its value's type does
        annotated: bool,
    },
    /// The line of a `coe` is a line of types that lie in no universe.
    LineOfACoeInNoUniverse = "line-of-a-coe-in-no-universe" {
        line_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The line of a `com` is a line of types that lie in no universe.
    LineOfAComInNoUniverse = "line-of-a-com-in-no-universe" {
        line_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// The result type of a match is a pretype: it lies in no universe, so that no motive can be stated for it (the matches specification, 5.1, 15.4).
    MatchGoalIsAPretype = "match-goal-is-a-pretype" {
        of: Box<Of>,
        /// the result type
        goal: ShownTerm,
        /// which rule of the matches specification was asking, and which of its premises
        asked: Box<Asked>,
    },
    /// A term stands where a type is read, and its own type is no universe.
    NotAType = "not-a-type" { term: ShownTerm, actual: ShownTerm, reason: Reason },
    /// The type of a parameter of a `data` or `record` declaration lies in no universe.
    ParameterInNoUniverse = "parameter-in-no-universe" {
        parameter: Option<NamedItem>,
        parameter_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// A parameter that the declarations of a `mod _` block share lies in no universe, and a `data` or `record` declaration stands among them, whose parameter it becomes.
    ParameterOfABlockInNoUniverse = "parameter-of-a-block-in-no-universe" {
        parameter: Option<NamedItem>,
        parameter_is: Sortless,
        only_lines: Option<OnlyLines>,
    },
    /// A declared signature is one of the binder sorts.
    SignatureIsABinderSort = "signature-is-a-binder-sort" { signature_is: BinderSort },
    /// What stands after the colon of a `data` declaration does not end in `Type ℓ`. The error's place is what it ends in.
    TypeOfADataDeclarationEndsOtherwise = "type-of-a-data-declaration-ends-otherwise",
    /// What stands after the colon of a `record` declaration is not `Type ℓ`.
    TypeOfARecordDeclarationIsNoUniverse = "type-of-a-record-declaration-is-no-universe",
    /// The type of an `axiom` is a pretype. The error's place is the type as it is written.
    TypeOfAnAxiomIsAPretype = "type-of-an-axiom-is-a-pretype" {
        axiom: NamedItem,
        /// The type is a pretype as it is written. Else it becomes one only with the parameters of the `mod _` blocks around the axiom, which lead it.
        as_written: bool,
    },
    /// What follows the `in` of an `unfold … in` that is read as a type is in no universe.
    UnfoldInOfNoType = "unfold-in-of-no-type" {
        /// `None`: it is a pretype
        sort: Option<BinderSort>,
    },
}
}

/// How the type of lines is written, if lines are all that is in the way.
fn and_only_lines(to: &mut Wording, only_lines: &Option<OnlyLines>) {
    if let Some(only) = only_lines {
        to.clause(only);
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::ArgumentOfAPrintedBlank { .. } => {
                to.words("an argument of a printed blank such as `?0` has to be a variable or a term; this is a dimension, cofibration or proof in another form")
                    .advice()
                    .words("leave this argument out");
            }
            Finding::ArgumentOfARecursiveFieldInNoUniverse { only_lines, .. } => {
                to.words("an argument type of a recursive field must be a type in some `Type ℓ`");
                and_only_lines(to, only_lines);
            }
            Finding::BOfAVTypeInNoUniverse { only_lines, .. } => {
                to.words("the B of a V type must be a type (in some `Type ℓ`), not a pretype");
                and_only_lines(to, only_lines);
            }
            Finding::BaseOfASubtype { .. } => {
                to.words("a cubical subtype's base `A` in `A [φ ↦ u]` must be a type or a pretype, not one of the binder sorts `𝕀`, `𝔽` and `[φ]`");
            }
            Finding::BinderSortAsATerm { .. } => {
                to.words("`𝕀`, `𝔽` and `[φ]` are not types; they may only be a function's domain");
            }
            Finding::CodomainOfAFunctionType { .. } => {
                to.words("a function's codomain must be a type, not `𝕀`, `𝔽` or `[φ]`");
            }
            Finding::CofibrationAsATerm => {
                to.words("a cofibration is not a term; it may stand as the argument of a `(φ : 𝔽) →` function or in a face; an equation as a type is a path library's `a ≡ b`, a conjunction `A × B`, a sum a library's `A ⊎ B`");
            }
            Finding::ComponentInNoUniverse {
                labeled,
                only_lines,
                ..
            } => {
                to.words("a ")
                    .words(match labeled {
                        true => "field's type in `record { … }`",
                        false => "component of `×`",
                    })
                    .words(" must be a type in some `Type ℓ`");
                if let Some(only) = only_lines {
                    to.clause(only);
                }
            }
            Finding::FamilyOfAnExtensionTypeInNoUniverse {
                family_is,
                only_lines,
            } => {
                to.words("an extension type's family must be a type in some `Type ℓ` (a Kan type), and this one is ")
                    .words(match family_is {
                        Sortless::Pretype => "a pretype",
                        Sortless::Interval => "the interval `𝕀`",
                        Sortless::Cofibrations => "the sort of cofibrations `𝔽`",
                        Sortless::Proofs => "a proof sort `[φ]`",
                    })
                    .words("; for a cube in a pretype (a cubical subtype, a partial type) write the line into it, parenthesized and with no system after it — `(i : 𝕀) → (K [ φ ↦ u ])` — which is itself a pretype");
                and_only_lines(to, only_lines);
            }
            Finding::FieldOfAConstructorInNoUniverse { only_lines, .. } => {
                to.words("a constructor field's type must be a type in some `Type ℓ`");
                and_only_lines(to, only_lines);
            }
            Finding::FieldOfARecordInNoUniverse { only_lines, .. } => {
                to.words("a field's type must be a type in some `Type ℓ`");
                and_only_lines(to, only_lines);
            }
            Finding::IndexInNoUniverse { only_lines, .. } => {
                to.words("an index type must be a type in some `Type ℓ` (no dimension or cofibration indices)");
                and_only_lines(to, only_lines);
            }
            Finding::LetBindsABinderSort { .. } => {
                to.words("a `let` binds a term of a type (or pretype), not a dimension, cofibration or proof")
                    .advice()
                    .words("write it where it is used");
            }
            Finding::LineOfACoeInNoUniverse { only_lines, .. } => {
                to.words(
                    "`coe` needs a line of types in some `Type ℓ` (a Kan type), not a pretype",
                );
                and_only_lines(to, only_lines);
            }
            Finding::LineOfAComInNoUniverse { only_lines, .. } => {
                to.words(
                    "`com` needs a line of Kan types (in some `Type ℓ`); this line is a pretype",
                );
                and_only_lines(to, only_lines);
            }
            Finding::MatchGoalIsAPretype { goal, .. } => {
                to.words("a match cannot have the result type `")
                    .term(goal)
                    .words("`: it is a pretype (a cubical subtype, a function from a face, 𝕀 or 𝔽), and an eliminator's motive must land in a universe")
                    .advice()
                    .words("take the arguments up to a Kan type as patterns, or name what is matched and take it apart in the body");
            }
            Finding::NotAType {
                term,
                actual,
                reason,
            } => {
                to.words("expected a type, but `")
                    .term(term)
                    .words("` has type `")
                    .term(actual)
                    .words("`")
                    .clause(reason);
            }
            Finding::ParameterInNoUniverse { only_lines, .. } => {
                to.words("a parameter's type must be a type in some `Type ℓ`");
                and_only_lines(to, only_lines);
            }
            Finding::ParameterOfABlockInNoUniverse {
                parameter_is,
                only_lines,
                ..
            } => {
                to.words("this parameter, which the declarations of its block share, becomes a parameter of the data or record declarations among them, and a data type's or record's parameter must be a type in some `Type ℓ` — a dimension, cofibration or pretype parameter cannot be one");
                and_only_lines(to, only_lines);
                to.advice();
                if only_lines.is_some() {
                    to.words("if the type of lines is meant, write `(i : 𝕀) → A [ ]`; otherwise ");
                }
                to.words("declare the data type or record outside the block");
                if !matches!(parameter_is, Sortless::Proofs) {
                    to.words(" (the block's definitions may keep the parameter)");
                }
            }
            Finding::SignatureIsABinderSort { .. } => {
                to.words("a signature must be a type, not `𝕀`, `𝔽` or `[φ]`");
            }
            Finding::TypeOfADataDeclarationEndsOtherwise => {
                to.words(
                    "a data declaration's type is its index telescope (if any) ending in `Type ℓ`",
                );
            }
            Finding::TypeOfARecordDeclarationIsNoUniverse => {
                to.words("a record declaration's type is `Type ℓ`");
            }
            Finding::TypeOfAnAxiomIsAPretype { axiom, as_written } => {
                to.words(match as_written {
                    true => "the type of the axiom `",
                    false => "the parameters of the `mod _` blocks around an axiom lead its type, and with them the type of `",
                })
                .name(axiom)
                .words("` is a pretype, which is in no universe: an axiom's type lies in some `Type ℓ`")
                .words(crate::elab::A_PRETYPE_IS);
            }
            Finding::UnfoldInOfNoType { .. } => {
                to.words("`unfold … in` stands for a constant of its own, which has to have a type; what follows `in` here is a pretype or a sort, which is in no universe")
                    .advice()
                    .words("put the `unfold … in` around the parts of it that are types in some `Type ℓ`");
            }
        }
    }
}

impl Finding {
    /// The match this finding refuses, if it is a refusal by the compiler of matches (see [`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchGoalIsAPretype { of, .. } => Some(of),
            _ => None,
        }
    }
}
