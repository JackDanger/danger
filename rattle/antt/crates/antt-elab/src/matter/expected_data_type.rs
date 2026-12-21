// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ExpectedDataType`: something that only a data type, or an element of one, can be stands at another type.

use super::clauses::Undetermined;
use super::matches::{Entry, HeadKind, Of, Valued};
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording, matches_words};

shaped! {
/// What is found.
pub enum Finding in ExpectedDataType {
    /// The type of what an `elim … as` matches on is not determined yet. The error's place is the whole `elim`.
    ElimWithAMotiveOnAnOpenType = "elim-with-a-motive-on-an-open-type" { undetermined: Box<Undetermined> },
    /// What an `elim … as` matches on is an element of no data type. The error's place is the whole `elim`.
    ElimWithAMotiveOnNoDataType = "elim-with-a-motive-on-no-data-type" { actual: ShownTerm, reason: Reason },
    /// The line of an `fcoe` is a data type that has no indices.
    FcoeAtADataTypeWithoutIndices = "fcoe-at-a-data-type-without-indices" { data_type: NamedItem },
    /// The line of a `tcoe` is not written as the data type of what the `tcoe` moves, applied to its parameters alone.
    LineOfATcoeIsAnother = "line-of-a-tcoe-is-another" {
        /// the data type of what it moves
        data_type: NamedItem,
        line: ShownTerm,
        reason: Reason,
    },
    /// The line of a `tcoe` is not determined yet.
    LineOfATcoeIsOpen = "line-of-a-tcoe-is-open" {
        /// the data type of what it moves
        data_type: NamedItem,
        undetermined: Box<Undetermined>,
    },
    /// The line of an `fcoe` is no data type.
    LineOfAnFcoeIsNoDataType = "line-of-an-fcoe-is-no-data-type" { line: ShownTerm, reason: Reason },
    /// The line of an `fcoe` is not determined yet.
    LineOfAnFcoeIsOpen = "line-of-an-fcoe-is-open" { undetermined: Box<Undetermined> },
    /// A constructor pattern, or an `elim`, matches on something whose type is no data type, or is stuck (the matches specification, 5.1, 12.1, 13.3).
    MatchOnNoDataType = "match-on-no-data-type" {
        of: Box<Of>,
        /// the variable; none where what is matched on is no variable of the match
        matched: Option<Box<Entry>>,
        /// what is matched on, with its type
        scrutinee: Box<Valued>,
        /// the head form of that type
        head: HeadKind,
        /// Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty.
        reason: Reason,
    },
    /// What a `tcoe` moves is an element of a data type that has no indices.
    TcoeAtADataTypeWithoutIndices = "tcoe-at-a-data-type-without-indices" { data_type: NamedItem },
    /// The type of what a `tcoe` moves is not determined yet.
    TcoeOfAnOpenType = "tcoe-of-an-open-type" { undetermined: Box<Undetermined> },
    /// What a `tcoe` moves is an element of no data type.
    TcoeOfNoDataType = "tcoe-of-no-data-type" { actual: ShownTerm, reason: Reason },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::ElimWithAMotiveOnAnOpenType { undetermined } => {
                to.words("`elim … as` needs a scrutinee of a data type, but this one has a type not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("give the scrutinee a type (annotate its binder, or bind it with a typed `let`)");
            }
            Finding::ElimWithAMotiveOnNoDataType { actual, reason } => {
                to.words("`elim … as` needs a scrutinee of a data type, but this one has type `")
                    .term(actual)
                    .words("`")
                    .clause(reason);
            }
            Finding::FcoeAtADataTypeWithoutIndices { data_type } => {
                to.words("an `fcoe` moves between the indices of a data type, and `")
                    .name(data_type)
                    .words("` has none")
                    .advice()
                    .words("write `coe`, which moves along any line of types");
            }
            Finding::LineOfATcoeIsAnother {
                data_type,
                line,
                reason,
            } => {
                to.words("the line of this `tcoe` must begin with the name `")
                    .name(data_type)
                    .words("`, the data type of what it moves, and give its parameters alone; this line comes to `")
                    .term(line)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write the data type's own name with its parameters and no index: antt reads the indices off the type of what the `tcoe` moves");
            }
            Finding::LineOfATcoeIsOpen {
                data_type,
                undetermined,
            } => {
                to.words("the line of this `tcoe` is `")
                    .name(data_type)
                    .words("` applied to its parameters, but this line is not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("write it out");
            }
            Finding::LineOfAnFcoeIsNoDataType { line, reason } => {
                to.words("the line of an `fcoe` is a data type applied to its parameters and indices, but this is `")
                    .term(line)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write `coe`, which moves along any line of types");
            }
            Finding::LineOfAnFcoeIsOpen { undetermined } => {
                to.words("the line of an `fcoe` is a data type applied to its parameters and indices, but this line is not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("write the data type out");
            }
            Finding::MatchOnNoDataType {
                scrutinee,
                head,
                reason,
                ..
            } => {
                to.words(
                    "a match on constructors stands here, and the type of what it matches on, `",
                )
                .term(&scrutinee.ty)
                .words("`, is ")
                .clause(head);
                match head {
                    // (the type is only sealed: the clause says which definition to unfold, and antt tries that line)
                    HeadKind::Stuck if !reason.0.is_empty() => {
                        to.clause(reason);
                    }
                    HeadKind::Stuck => {
                        to.words(" (a type that does not compute yet is not waited for)")
                            .advice()
                            .words("match first on the argument from which the type computes: declare it earlier, or match on it in one function and do the present match in a helper");
                    }
                    HeadKind::Record => {
                        to.advice()
                            .words("write a tuple or a record's pattern, a variable or `_` here");
                    }
                    HeadKind::DeclaredRecord => {
                        to.advice()
                            .words("write a record's pattern, a variable or `_` here");
                    }
                    HeadKind::Subtype => {
                        to.advice().words("write a variable or `_` here");
                        matches_words::or_the_body_under_a_let(to);
                    }
                    _ => {
                        to.advice().words("write a variable or `_` here");
                    }
                }
            }
            Finding::TcoeAtADataTypeWithoutIndices { data_type } => {
                to.words("a `tcoe` moves an element of a data type that has indices, and `")
                    .name(data_type)
                    .words("`, the type of this, has none")
                    .advice()
                    .words("write `coe`");
            }
            Finding::TcoeOfAnOpenType { undetermined } => {
                to.words("a `tcoe` reads the indices off the type of what it moves, but this has a type not yet determined here");
                undetermined.which_it_is(to);
                undetermined.or_else(to);
                to.words("give it a type: bind it with a typed `let`");
            }
            Finding::TcoeOfNoDataType { actual, reason } => {
                to.words("a `tcoe` moves an element of a data type that has indices, but this has type `")
                    .term(actual)
                    .words("`")
                    .clause(reason)
                    .advice()
                    .words("write `coe`, which moves along any line of types");
            }
        }
    }
}

impl Finding {
    /// The match that this finding refuses, if the compiler of matches raised it ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchOnNoDataType { of, .. } => Some(of),
            _ => None,
        }
    }
}
