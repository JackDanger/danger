// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `UnreachableClause`: a clause answers for no case, as the compiler of matches finds (the matches specification, 18.3).

use super::matches::{Clause, Equation, Form, Of, Skeleton, Valued};
use super::{Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in UnreachableClause {
    /// A clause, or a case of an `elim`, can never apply: the index equations of its case refute it, or they have decided another value where its pattern has a constructor (the matches specification,
    /// 4.9).
    MatchUnreachableClause = "match-unreachable-clause" {
        of: Box<Of>,
        /// the clause, or the case of an `elim`
        clause: Box<Clause>,
        /// its case, as a clause's left-hand side
        case: Box<Skeleton>,
        /// why it can never apply
        ruled_out: RuledOut,
    },
    /// A clause, or a case of an `elim`, has a name or a blank where one above it has a constructor, and those above it leave it no case (the matches specification, 4.9).
    MatchClauseCoversNothing = "match-clause-covers-nothing" {
        of: Box<Of>,
        /// the clause, or the case of an `elim`
        clause: Box<Clause>,
    },
}
}

shaped! {
/// Why a clause can never apply.
pub enum RuledOut {
    /// the index equations of its case refute it; `by`: the equation that the last step refuted, where that is known
    Refuted { by: Option<Box<Equation>> },
    /// where its pattern has a constructor, the index equations have decided this value, which is another
    Decided { value: Box<Valued> },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::MatchUnreachableClause {
                of,
                clause,
                case,
                ruled_out,
            } => {
                let an_elim = matches!(of.written_as, Form::LocalElim);
                to.words(if an_elim { "case " } else { "clause " })
                    .number(u64::from(clause.number))
                    .words(" can never apply: ");
                match ruled_out {
                    RuledOut::Refuted { by } => {
                        to.words(if an_elim { "`" } else { "its case `" })
                            .clause(&**case);
                        match by {
                            Some(equation) => to
                                .words("` is ruled out by the index equation ")
                                .clause(&**equation),
                            None => to.words("` is ruled out by its index equations"),
                        };
                    }
                    RuledOut::Decided { value } => {
                        to.words("where its pattern has a constructor, the indices have already decided another value (`")
                            .term(&value.value)
                            .words("`)");
                    }
                }
                to.advice()
                    .words(if an_elim {
                        "take case "
                    } else {
                        "take clause "
                    })
                    .number(u64::from(clause.number))
                    .words(" out");
            }
            Finding::MatchClauseCoversNothing { of, clause } => {
                let one = match of.written_as {
                    Form::LocalElim => "case ",
                    _ => "clause ",
                };
                to.words(one)
                    .number(u64::from(clause.number))
                    .words(" can never apply: those above it take every value that it matches")
                    .advice()
                    .words("take ")
                    .words(one)
                    .number(u64::from(clause.number))
                    .words(" out");
            }
        }
    }
}

impl Finding {
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchUnreachableClause { of, .. }
            | Finding::MatchClauseCoversNothing { of, .. } => Some(of),
        }
    }
}
