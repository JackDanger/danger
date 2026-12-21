// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `MissingCases`: a case has no clause, as the compiler of matches finds it (the matches specification, 18.3).

use super::matches::{Entry, Form, Missing, Of, Skeleton};
use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in MissingCases {
    /// The text writes `elim y [ ]`, which claims that no constructor fits the type of `y`, and a case is not ruled out by its index equations (the matches specification, 4.8, 12.2).
    MatchElimWithNoCasesIsMissingACase = "match-elim-with-no-cases-is-missing-a-case" {
        of: Box<Of>,
        /// what is in scope at the case's end
        state: Vec<Entry>,
        /// EVERY case that is not ruled out (of very many long ones the first few, and the words say so), in the order of the match, the one at `of` first, each as the clause to write. Sought in the second run of a refused declaration, for the words
        /// (the matches specification, 18.2): empty until then. A case may be told as several, by definitions marked `pattern`.
        cases: Vec<Missing>,
    },
    /// No clause, or no case of an `elim`, covers a case, and the case's index equations do not rule it out (the matches specification, 4.8, 12.2).
    MatchMissingCase = "match-missing-case" {
        of: Box<Of>,
        /// what is in scope at the case's end
        state: Vec<Entry>,
        /// EVERY case that no clause covers (of very many long ones the first few, and the words say so), in the order of the match, the one at `of` first, each as the clause to write. Sought in the second run of a refused declaration, for the words alone
        /// (the matches specification, 18.2): empty until then. A case may be told as several, by definitions marked `pattern`.
        cases: Vec<Missing>,
    },
    /// An `elim … as`, which has a written motive, has no case for a constructor of the data type: under a written motive no case is ruled out by its indices (the matches specification, 12.1).
    MatchNoCaseForAConstructorUnderAWrittenMotive = "match-no-case-for-a-constructor-under-a-written-motive" {
        of: Box<Of>,
        /// the data type that is matched on
        data_type: Box<NamedItem>,
        /// the constructors with no case
        left_out: Vec<LeftOut>,
        /// whether one of them belongs to another type of `data_type`'s `mutual` block: a motive is written for each type
        of_its_block: bool,
    },
}
}

shaped! {
/// A constructor for which an `elim … as` writes no case.
pub struct LeftOut {
    /// the constructor
    pub constructor: NamedItem,
    /// the case to write: its pattern
    pub case: Skeleton,
}
}

/// " — a line with `‹out of reach …›` does not paste: …", where one of the left-hand sides that are proposed holds a constructor that no text can write at that place; for the end of what was found.
/// `after_a_case`: the text is known to have a case or a clause, after which a `_` can stand.
fn what_does_not_paste<'s>(
    to: &mut Wording,
    after_a_case: bool,
    mut proposed: impl Iterator<Item = &'s Skeleton>,
) {
    if proposed.any(Skeleton::holds_what_cannot_be_written) {
        to.words(" — a line with `‹out of reach …›` does not paste: antt found no way to write that constructor here");
        if after_a_case {
            to.words(", but a last case or clause with `_` there takes it");
        }
    }
}

impl Worded for Finding {
    /// Which case has no clause; the clause to write is the advice, by the case's own left-hand side.
    fn word(&self, to: &mut Wording) {
        // (the two have one shape, and say much alike)
        let absurd = &matches!(self, Finding::MatchElimWithNoCasesIsMissingACase { .. });
        match self {
            Finding::MatchElimWithNoCasesIsMissingACase { of, cases: all, .. }
            | Finding::MatchMissingCase { of, cases: all, .. }
                if !all.is_empty() =>
            {
                let an_elim = matches!(of.written_as, Form::LocalElim);
                // `f zero i = elim i [ ]`, `f (suc n) j = …`; in an `elim` expression `zero ↦ …`
                let to_write = |to: &mut Wording, one: &Missing| {
                    to.clause(&one.case)
                        .words(if an_elim { " ↦ " } else { " = " });
                    match &one.empty {
                        Some(y) => to.words("elim ").name(y).words(" [ ]"),
                        None => to.words("…"),
                    };
                };
                let none_searched =
                    "antt does not search a case's arguments for one of an empty type";
                if *absurd {
                    // (its author has said that no constructor fits: each that does is written out)
                    to.words("this `elim … [ ]` claims that no constructor fits, and ");
                    match &all[..] {
                        [one] => to
                            .words("the case `")
                            .clause(&one.case)
                            .words("` is not ruled out by its index equations"),
                        _ => to
                            .number(all.len() as u64)
                            .words(" cases are not ruled out by their index equations"),
                    };
                    what_does_not_paste(to, !*absurd, all.iter().map(|one| &one.case));
                    match (&all[..], an_elim) {
                        ([one], _) => {
                            to.advice().words(if an_elim {
                                "write the case `"
                            } else {
                                "write the clause `"
                            });
                            to_write(to, one);
                            to.words("`");
                        }
                        (_, an_elim) => {
                            to.advice().words(if an_elim {
                                "write the cases:"
                            } else {
                                "write the clauses:"
                            });
                            for one in all {
                                to.words("\n  ");
                                to_write(to, one);
                            }
                        }
                    }
                } else if let [one] = &all[..] {
                    to.words(if an_elim {
                        "no case of the `elim` covers `"
                    } else {
                        "no clause covers the case `"
                    })
                    .clause(&one.case)
                    .words("`");
                    match &one.empty {
                        Some(y) => to
                            .words(": no constructor fits the type of `")
                            .name(y)
                            .words("` there, but ")
                            .words(none_searched),
                        None => to.words(", and its index equations do not rule it out"),
                    };
                    what_does_not_paste(to, !*absurd, std::iter::once(&one.case));
                    to.advice().words(if an_elim {
                        "write the case `"
                    } else {
                        "write the clause `"
                    });
                    to_write(to, one);
                    to.words("`");
                } else {
                    to.words(if an_elim {
                        "no case of the `elim` covers "
                    } else {
                        "no clause covers "
                    })
                    .number(all.len() as u64)
                    .words(" cases, and their index equations do not rule them out");
                    if all.iter().any(|one| one.empty.is_some()) {
                        to.words(" (").words(none_searched).words(")");
                    }
                    what_does_not_paste(to, !*absurd, all.iter().map(|one| &one.case));
                    to.advice().words(if an_elim {
                        "write the cases:"
                    } else {
                        "write the clauses:"
                    });
                    for one in all {
                        to.words("\n  ");
                        to_write(to, one);
                    }
                }
            }
            Finding::MatchElimWithNoCasesIsMissingACase { of, .. }
            | Finding::MatchMissingCase { of, .. } => {
                let an_elim = matches!(of.written_as, Form::LocalElim);
                if *absurd {
                    to.words("this `elim … [ ]` claims that no constructor fits, and the case `")
                        .clause(&of.label)
                        .words("` is not ruled out by its index equations");
                } else {
                    to.words(if an_elim { "no case of the `elim` covers `" } else { "no clause covers the case `" })
                        .clause(&of.label)
                        .words("`, and its index equations do not rule it out (antt does not search its arguments for one of an empty type)");
                }
                what_does_not_paste(to, !*absurd, std::iter::once(&of.label));
                to.advice();
                if an_elim {
                    to.words("write the case `")
                        .clause(&of.label)
                        .words(" ↦ …`");
                } else {
                    to.words("write the clause `")
                        .clause(&of.label)
                        .words(" = …`");
                }
                if !*absurd {
                    to.words(
                        ", or, if an argument `y` of that case has an empty type, name `y` and write ",
                    );
                    if an_elim {
                        to.words("`elim y [ ]` for the case's value");
                    } else {
                        to.words("`").clause(&of.label).words(" = elim y [ ]`");
                    }
                }
            }
            Finding::MatchNoCaseForAConstructorUnderAWrittenMotive {
                data_type,
                left_out,
                of_its_block,
                ..
            } => {
                let ticked = |to: &mut Wording, one: &LeftOut| {
                    to.words("`").name(&one.constructor).words("`");
                };
                let cases = left_out;
                to.words(match of_its_block {
                    true => "an `elim … as` with a motive for each type has a case for every constructor of the `mutual` block of `",
                    false => "an `elim … as` has a case for every constructor of `",
                });
                to.name(data_type)
                    .words("`, and none is written for ")
                    .list(left_out, ", ", ticked)
                    .words(": with a written motive no case is ruled out by its indices");
                what_does_not_paste(to, false, cases.iter().map(|one| &one.case));
                match &cases[..] {
                    [one] => {
                        to.advice()
                            .words("write the case `")
                            .clause(&one.case)
                            .words(" ↦ …`");
                    }
                    _ => {
                        to.advice().words("write the cases:");
                        for one in cases {
                            to.words("\n  ").clause(&one.case).words(" ↦ …");
                        }
                    }
                }
            }
        }
    }
}

impl Finding {
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchElimWithNoCasesIsMissingACase { of, .. }
            | Finding::MatchMissingCase { of, .. }
            | Finding::MatchNoCaseForAConstructorUnderAWrittenMotive { of, .. } => Some(of),
        }
    }
}
