// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `DependsOnUnadmitted`: a declaration mentions one that was not admitted, or needs what is derived from one.

use super::matches::{Asked, Derived, Of};
use super::{NamedItem, NotYet, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in DependsOnUnadmitted {
    /// A constructor is used whose data type was not admitted.
    DataTypeOfAConstructorNotAdmitted = "data-type-of-a-constructor-not-admitted" {
        constructor: NamedItem,
        data_type: NamedItem,
        /// several data types declare a constructor of this name, and this one was not admitted
        one_of_several: bool,
    },
    /// A derived definition of a data type that was not admitted is named.
    DerivedDefinitionsOfWhatWasNotAdmitted = "derived-definitions-of-what-was-not-admitted" { sort: NamedItem },
    /// A derived definition of a data type is named, and the type's derived definitions were refused when it was declared.
    DerivedDefinitionsWereRefused = "derived-definitions-were-refused" { sort: NamedItem, why: NotYet },
    /// The match needs a definition that antt derives from a data type's declaration (`no_confusion`, `Below` and their like), and those of that type were refused when it was declared (the matches
    /// specification, 18.6).
    MatchNeedsDerivedDefinitionsThatWereNotAdmitted = "match-needs-derived-definitions-that-were-not-admitted" {
        of: Box<Of>,
        /// the data type
        data_type: Box<NamedItem>,
        /// which derived definition the match needs
        wanted: Derived,
        /// which rule of the matches specification was asking, and which of its premises
        asked: Box<Asked>,
    },
    /// A name is used that was not admitted; or, of a section of a constructor, its data type was not. (As in all findings of this kind, the name is bare, with no whole name: it stands for
    /// nothing in the kernel.)
    NotAdmitted = "not-admitted" { item: NamedItem },
    /// A front end's `open` names a record that was not admitted.
    OpenedRecordNotAdmitted = "opened-record-not-admitted" { record: NamedItem },
    /// A constructor's type ends in an application of a name that was not admitted, so that antt cannot tell whether it spells a path type.
    TypeOfAConstructorEndsInIt = "type-of-a-constructor-ends-in-what-was-not-admitted" {
        /// (It stands for nothing in the kernel: `whole()` is `None`.)
        item: NamedItem,
    },
    /// An `unfolding` line, or an `unfold … in`, names a definition that was not admitted.
    UnfoldingOfIt = "unfolding-of-what-was-not-admitted" {
        /// (It stands for nothing in the kernel: `whole()` is `None`.)
        item: NamedItem,
    },
    /// A term names a `where`-bound function that was not elaborated, for an earlier error in its block. (No text is known to reach it: a block is read no further than its first error.)
    WhereFunctionWasNotElaborated = "where-function-was-not-elaborated" { function: NamedItem },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::DataTypeOfAConstructorNotAdmitted {
                constructor,
                data_type,
                one_of_several,
            } => {
                match one_of_several {
                    true => to
                        .words("`")
                        .name(data_type)
                        .words("`, one of the data types"),
                    false => to.words("the data type"),
                };
                to.words(" of constructor `")
                    .name(constructor)
                    .words("` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked");
            }
            Finding::DerivedDefinitionsOfWhatWasNotAdmitted { sort } => {
                to.words("`")
                    .name(sort)
                    .words("` was not admitted (it has holes or was rejected), so its derived definitions cannot be used");
            }
            Finding::DerivedDefinitionsWereRefused { sort, why } => {
                to.words("`").name(sort).words("` ").not_yet(why);
            }
            Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted { data_type, .. } => {
                to.words(
                    "this match needs a definition that antt derives from the declaration of `",
                )
                .name(data_type)
                .words("`, and those were not admitted, so this cannot be checked")
                .advice()
                .words("mend first what is told at the declaration of `")
                .name(data_type)
                .words("`");
            }
            Finding::NotAdmitted { item } => {
                to.words("`")
                    .name(item)
                    .words("` was not admitted (it has holes or undetermined implicits, or was rejected), so this cannot be checked");
            }
            Finding::OpenedRecordNotAdmitted { record } => {
                to.words("record `")
                    .name(record)
                    .words("` was not admitted, so what opens one of its values cannot be checked");
            }
            Finding::TypeOfAConstructorEndsInIt { item } => {
                to.words("`")
                    .name(item)
                    .words("` was not admitted (it has holes or undetermined implicits, or was rejected), so this constructor's type cannot be read");
            }
            Finding::UnfoldingOfIt { item } => {
                to.words("`")
                    .name(item)
                    .words("` cannot be unfolded because it was not admitted: it has an error, a hole, or an implicit argument that could not be determined. Mend `")
                    .name(item)
                    .words("` first");
            }
            Finding::WhereFunctionWasNotElaborated { function } => {
                to.words("the `where`-bound function `")
                    .name(function)
                    .words("` was not elaborated (an earlier error in its block), so this cannot be checked");
            }
        }
    }
}

impl Finding {
    /// The match that this finding refuses, if it is a refusal from the compiler of matches ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted { of, .. } => Some(of),
            _ => None,
        }
    }
}
