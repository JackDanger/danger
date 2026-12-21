// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `BoundaryMismatch`: two things that must be equal on a face are not: a term and the boundary that its type gives it, or two parts of one former where both hold.

use super::clauses::{
    Beneath, Former, PairThatWaited, PrintingMetALimit, UnnamedHypotheses, Waited,
};
use super::matches::{Asked, ComparedAt, CubeOrigin, Entry, Form, Hypothesis, HypothesisOf, Of};
use super::reason::{self, Reason};
use super::{NamedItem, NotYet, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in BoundaryMismatch {
    /// A comparison that a boundary rests on, and of which its maker's description does not speak (there is none, or it is an equation of levels or of universes met under a described one), had
    /// to wait for a metavariable, and failed once that was solved. The error's place is where the comparison was made.
    BoundaryConditionFailedAfterWaiting = "boundary-condition-failed-after-waiting" {
        pair: Box<PairThatWaited>,
        /// the solver's
        reason: Reason,
        waited: Box<Waited>,
    },
    /// In a pair that is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`, the cap is not a side coerced back along the type's tube.
    CapOfAPairAtACompositeType = "cap-of-a-pair-at-a-composite-type" {
        /// the side's face
        face: ShownTerm,
        want: ShownTerm,
        got: ShownTerm,
        reason: Reason,
    },
    /// What is checked against an extension (path) type differs, on a face, from what the type requires there.
    DiffersFromTheBoundaryOfItsExtensionType = "differs-from-the-boundary-of-its-extension-type" {
        /// the binders beneath which all the terms stand, if there are any
        beneath: Option<Box<Beneath>>,
        face: ShownTerm,
        /// what is checked, as the caller names it: "this λ's body", "the `loop` case"
        what: Box<NotYet>,
        got: ShownTerm,
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// A term that is checked into a cubical subtype, `A [φ ↦ u]`, differs from `u` on a face.
    DiffersFromTheFacesOfItsSubtype = "differs-from-the-faces-of-its-subtype" {
        face: ShownTerm,
        got: ShownTerm,
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// A case of a path constructor, or a clause that writes the dimensions of an extension type, gives on a face of those dimensions another value than is demanded there: what the clauses give at
    /// the face's end point, or what the result type's boundary says (the matches specification, 14.5).
    MatchFaceNotMet = "match-face-not-met" {
        of: Box<Of>,
        /// what brought the dimension in
        cube: CubeOrigin,
        /// whether the cube is a copy, and which rule bound it again
        copied_by: Option<Box<Asked>>,
        /// the face, as a cofibration
        face: ShownTerm,
        /// what the case gives on the face, and what is demanded there
        compared: Box<ComparedAt>,
        /// what the case binds: the constructor's fields, and its dimensions
        entries: Vec<Entry>,
        /// the hypotheses of the recursion that the two values show
        hypotheses: Vec<Hypothesis>,
        /// where the two values show the proofs of the match's index equations, or `moved` holds: what is said of that (boxed: a finding has a largest size)
        under_equations: Option<Box<UnderEquations>>,
    },
    /// Two parts of one former, two tubes or two faces, differ where both hold.
    PartsDisagree = "parts-disagree" {
        former: Former,
        /// where both hold; none: the context gives it already
        face: Option<ShownTerm>,
        /// the earlier part's face; none: the context gives it already
        earlier: Option<ShownTerm>,
        got: ShownTerm,
        /// the earlier part
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// Two things that must be equal on a face are not, and a limit was met while antt made the two values ready to print: so the refusal does not show them.
    PrintingTheTwoValuesMetALimit = "printing-the-two-values-met-a-limit" {
        face: ShownTerm,
        compared: ComparedOnAFace,
        cut_short: Box<PrintingMetALimit>,
    },
    /// The second component of a `vin` is not its type's equivalence applied to the first. The error's place is the second component.
    SecondComponentOfAVin = "second-component-of-a-vin" {
        /// the equation under which the two are compared, `r = 0`
        face: ShownTerm,
        want: ShownTerm,
        got: ShownTerm,
        reason: Reason,
    },
    /// In a pair that is checked against a composite type, two sides differ where both their faces hold.
    SidesOfAPairAtACompositeTypeDisagree = "sides-of-a-pair-at-a-composite-type-disagree" {
        face: ShownTerm,
        earlier: ShownTerm,
        got: ShownTerm,
        /// the earlier side
        want: ShownTerm,
        reason: Reason,
    },
    /// A text at `[φ ∨ ψ] → A`, which is elaborated once under each alternative, comes out differently under two of them where both hold.
    TextDiffersBetweenAlternatives = "text-differs-between-alternatives" {
        /// where both hold; none: the context gives it already
        face: Option<ShownTerm>,
        /// the earlier alternative
        earlier: ShownTerm,
        got: ShownTerm,
        /// the text as it is elaborated under the earlier alternative
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
    /// A tube of a composition does not start at the cap.
    TubeDoesNotStartAtTheCap = "tube-does-not-start-at-the-cap" {
        former: Former,
        /// the tube's face
        face: ShownTerm,
        got: ShownTerm,
        /// where the tube starts: `j = r` by the tube's own binder, or `r` alone if it names none
        start: ShownTerm,
        /// the cap
        want: ShownTerm,
        unnamed: UnnamedHypotheses,
        reason: Reason,
        /// the comparison had to wait for a metavariable, and failed once that was solved; none: it failed at once
        waited: Option<Box<Waited>>,
    },
}
}

shaped! {
/// What a case gives at a face and what is wanted there, both taken with the match's index equations proved by `refl`. As they are compared the two are functions of
/// those proofs, and are printed as that machinery.
pub enum Plainly {
    /// the two are then printed differently, and otherwise than they are quoted
    Differ {
        /// what the case gives on the face
        found: ShownTerm,
        /// what is demanded there
        required: ShownTerm,
        /// `required` holds a form that is not known to print as it is written: an abstraction over a dimension, an item with an implicit argument, a projection, a tuple. The sentence says so.
        in_antts_notation: bool,
    },
    /// the two are then printed alike: as they are compared they differ in the equations' proofs alone
    PrintedAlike { both: ShownTerm },
}
}

shaped! {
/// Of a face's refusal at an indexed type.
pub struct UnderEquations {
    /// the names under which the two values show the equations' proofs
    pub proofs: Vec<NamedItem>,
    /// the two values in plain terms, where that says more than the two as they are quoted
    pub plainly: Option<Plainly>,
    /// the end point is an `fcoe` or an `hcom`, the two values show a hypothesis, and no motive is written: the advice names a motive and a variable index
    pub moved: bool,
}
}

shaped! {
/// Which two things were compared on a face.
pub enum ComparedOnAFace {
    /// a tube of a composition, which is written under `former`, and the cap
    PartAndTheCap { former: Former },
    /// a tube, a face or a part of what is written under `former`, and an earlier one of the same
    PartAndAnEarlierPart { former: Former },
    /// a term that is checked into a cubical subtype, and what the type requires
    TermAndTheFacesOfItsSubtype,
    /// What is checked against an extension (path) type, and what the type requires.
    WhatMeetsTheBoundaryOfItsExtensionType {
        /// what is checked, as the caller names it: "this λ's body", "the `loop` case"
        what: NotYet,
    },
}
}

impl Worded for ComparedOnAFace {
    /// "this tube does not agree with the cap"
    fn word(&self, to: &mut Wording) {
        use super::SideIs;
        let part = |former: &Former| SideIs::ThisPartOf {
            former: former.clone(),
        };
        let agree = " does not agree with ";
        match self {
            ComparedOnAFace::PartAndTheCap { former } => {
                to.words(part(former).words())
                    .words(agree)
                    .words(SideIs::TheCap.words());
            }
            ComparedOnAFace::PartAndAnEarlierPart { former } => {
                let earlier = SideIs::EarlierPartOf {
                    former: former.clone(),
                };
                to.words(part(former).words())
                    .words(agree)
                    .words(earlier.words());
            }
            ComparedOnAFace::TermAndTheFacesOfItsSubtype => {
                to.words("this term")
                    .words(agree)
                    .words("what the type requires");
            }
            ComparedOnAFace::WhatMeetsTheBoundaryOfItsExtensionType { what } => {
                to.not_yet(what)
                    .words(agree)
                    .words("what the type requires");
            }
        }
    }
}

/// What follows the reason of a comparison that had to wait: the remark on that, and then what is said after it.
fn if_it_waited(to: &mut Wording, waited: &Option<Box<Waited>>) {
    if let Some(waited) = waited {
        to.words(" (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position)")
            .clause(&waited.shown)
            .clause(&waited.holed);
    }
}

fn ticked(to: &mut Wording, term: &ShownTerm) {
    to.words("`").term(term).words("`");
}

/// "where `φ` ", if the face is told.
fn here(to: &mut Wording, face: &Option<ShownTerm>) {
    if let Some(face) = face {
        to.words("where ");
        ticked(to, face);
        to.words(" ");
    }
}

/// The mark that closes the second term, " there" if the face is told, and the hypotheses that no pattern names.
fn there(to: &mut Wording, face: &Option<ShownTerm>, unnamed: &UnnamedHypotheses) {
    to.words("`");
    if face.is_some() {
        to.words(" there");
    }
    to.clause(unnamed);
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BoundaryConditionFailedAfterWaiting {
                pair,
                reason,
                waited,
            } => {
                to.words("a boundary condition checked at this position does not hold once a metavariable it depended on was solved: ")
                    .clause(&**pair);
                match pair.said_once(reason) {
                    Some(stand_for) => {
                        to.words(" — these universe levels cannot be made equal");
                        super::reason::where_the_levels(to, stand_for);
                    }
                    None => {
                        to.clause(reason);
                    }
                }
                to.words(" (the two sides as the solver recorded them, either way round)")
                    .clause(&waited.shown)
                    .clause(&waited.holed);
            }
            Finding::CapOfAPairAtACompositeType {
                face,
                want,
                got,
                reason,
            } => {
                to.words("where ");
                ticked(to, face);
                to.words(
                    ", the cap of this pair must be its side coerced back along the type's tube, ",
                );
                ticked(to, want);
                to.words(", but it is ");
                ticked(to, got);
                to.clause(reason);
            }
            Finding::DiffersFromTheBoundaryOfItsExtensionType {
                beneath,
                face,
                what,
                got,
                want,
                unnamed,
                reason,
                waited,
            } => {
                if let Some(beneath) = beneath {
                    to.clause(&**beneath);
                }
                to.words("on the face ");
                ticked(to, face);
                to.words(" ").not_yet(what).words(" is ");
                ticked(to, got);
                to.words(", but the extension (path) type requires ");
                ticked(to, want);
                to.words(" there").clause(unnamed).clause(reason);
                if_it_waited(to, waited);
            }
            Finding::DiffersFromTheFacesOfItsSubtype {
                face,
                got,
                want,
                unnamed,
                reason,
                waited,
            } => {
                to.words("on the face ");
                ticked(to, face);
                to.words(" this term is ");
                ticked(to, got);
                to.words(", but its type `… [ ")
                    .print_of(face)
                    .words(" ↦ … ]` requires ");
                ticked(to, want);
                to.words(" there").clause(unnamed).clause(reason);
                if_it_waited(to, waited);
            }
            Finding::PrintingTheTwoValuesMetALimit {
                face,
                compared,
                cut_short,
            } => {
                to.words("on the face `")
                    .term(face)
                    .words("` ")
                    .clause(compared)
                    .words(" there.");
                cut_short.word(to, true);
            }
            Finding::MatchFaceNotMet {
                of,
                cube,
                face,
                compared,
                hypotheses,
                under_equations,
                ..
            } => {
                let proofs = under_equations
                    .as_deref()
                    .map_or(&[][..], |u| &u.proofs[..]);
                let plainly = under_equations.as_deref().and_then(|u| u.plainly.as_ref());
                // (The case is said by its left-hand side. The refusal stands at the FIRST clause of the path constructor's case, and the check goes through all that stands beneath the
                // cube: where a later argument is matched there, the clause that gives the value is another; and a value can be a compiled form that tells a reader nothing.)
                // (A label says the case only if it holds the pattern whose cube it is: a form that the compiler has made for itself has a label of bare variables.)
                let by_its_label = match cube {
                    CubeOrigin::Constructor { constructor } => {
                        of.label.holds_a_pattern_of(constructor)
                    }
                    CubeOrigin::Goal | CubeOrigin::Argument => {
                        matches!(of.written_as, Form::Clauses)
                    }
                };
                to.words("on the face `").term(face);
                match by_its_label {
                    true => to.words("` the case `").clause(&of.label).words("` gives "),
                    false => to.words("` this case gives "),
                };
                to.clause(&**compared);
                match cube {
                    CubeOrigin::Constructor { constructor: con } => {
                        to.words(": a clause for the path constructor `")
                            .name(con)
                            .words("` must agree there with the clauses for its end points");
                    }
                    CubeOrigin::Goal | CubeOrigin::Argument => {
                        to.words(": the result type demands that value there");
                    }
                }
                // (The sentence says what each hypothesis's name stands for: the author wrote a recursive call and has never seen that name.)
                let of_the_match = of;
                for (k, Hypothesis { shown_as, what }) in hypotheses.iter().enumerate() {
                    to.words(if k == 0 { " (`" } else { "; `" }).name(shown_as);
                    match what {
                        // (an `elim` expression has no call: its author names the hypothesis, `(x → hx)`, or leaves it unnamed)
                        HypothesisOf::Field { field: Some(field) }
                            if matches!(of_the_match.written_as, Form::LocalElim) =>
                        {
                            to.words("` is the induction hypothesis of `")
                                .term(field)
                                .words("`")
                        }
                        HypothesisOf::Field { field: Some(field) } => to
                            .words("` is what the recursive call on `")
                            .term(field)
                            .words("` gives"),
                        HypothesisOf::Field { field: None } => {
                            to.words("` is the induction hypothesis of a field of the pattern")
                        }
                        HypothesisOf::Record => to.words("` holds what the recursion gives at the smaller parts of its argument: the value of a recursive call is read out of it"),
                    };
                }
                if !hypotheses.is_empty() {
                    to.words(")");
                }
                if !proofs.is_empty() {
                    to.words(" (")
                        .list(proofs, ", ", |to, q| {
                            to.words("`").name(q).words("`");
                        })
                        .words(if proofs.len() == 1 {
                            " is the proof of an index equation of this match)"
                        } else {
                            " are the proofs of index equations of this match)"
                        });
                }
                to.clause(&compared.reason);
                if let Some(Plainly::Differ {
                    found,
                    required: wanted,
                    in_antts_notation,
                }) = plainly
                {
                    to.words(". In plain terms: on that face what is written computes to `")
                        .term(found)
                        .words("`, and there it must be `")
                        .term(wanted)
                        .words("` (both taken with this match's index equations proved by `refl`")
                        .words(if *in_antts_notation {
                            "; the value is in the notation antt prints, which is not always source syntax)"
                        } else {
                            ")"
                        });
                }
                if let Some(Plainly::PrintedAlike { both }) = plainly {
                    to.words(". With this match's index equations proved by `refl` the two are printed alike, `")
                        .term(both)
                        .words("`: they differ in those proofs alone");
                }
                to.advice();
                if under_equations.as_ref().is_some_and(|u| u.moved) {
                    to.words("write an `elim` with a motive over the indices, or, where an index is fixed, take it as a variable: clauses can fail to reach an end point that is an `fcoe` or an `hcom`. Else ");
                }
                // (In the advice, an argument that the clauses match, and that the sentence shows by a name that antt has made up, is written as a blank.)
                let mut label = of.label.clone();
                for clause in &compared.reason.0 {
                    if let reason::Clause::NotInScope { variables } = clause {
                        for one in variables {
                            if let reason::Unnamed::MatchedByTheClauses { shown_as, .. } = one {
                                label = label.with_a_blank_for(shown_as);
                            }
                        }
                    }
                }
                match by_its_label {
                    true => to.words("make the case `").clause(&label).words("`"),
                    false => to.words("make this case"),
                };
                to.words(" compute to the wanted value on the face `")
                    .term(face)
                    .words("`");
                if matches!(cube, CubeOrigin::Constructor { .. }) {
                    to.words(
                        ", or change the end point's clause; match a later argument alike in the two clauses",
                    );
                }
            }
            Finding::PartsDisagree {
                former,
                face,
                earlier,
                got,
                want,
                unnamed,
                reason,
                waited,
            } => {
                here(to, face);
                to.words("this ");
                former.part(to);
                to.words(" is ");
                ticked(to, got);
                to.words(", but ");
                match earlier {
                    None => {
                        to.words("an earlier ");
                        former.part(to);
                        to.words(", which holds throughout here,");
                    }
                    Some(earlier) => {
                        to.words("the earlier ");
                        former.part(to);
                        to.words(" on ");
                        ticked(to, earlier);
                    }
                }
                to.words(" is `").term(want);
                there(to, face, unnamed);
                to.words(" — ");
                former.with_article(to);
                to.words("'s ");
                former.part(to);
                to.words("s must agree where they overlap").clause(reason);
                if_it_waited(to, waited);
            }
            Finding::SecondComponentOfAVin {
                face,
                want,
                got,
                reason,
            } => {
                to.words("where ");
                ticked(to, face);
                to.words(", the second component of this `vin` must be its type's equivalence applied to the first component, ");
                ticked(to, want);
                to.words(", but it is ");
                ticked(to, got);
                to.clause(reason);
            }
            Finding::SidesOfAPairAtACompositeTypeDisagree {
                face,
                earlier,
                got,
                want,
                reason,
            } => {
                to.words("where ");
                ticked(to, face);
                to.words(" and ");
                ticked(to, earlier);
                to.words(" both hold, the two sides of this pair must agree, but the one is ");
                ticked(to, got);
                to.words(" and the other ");
                ticked(to, want);
                to.clause(reason);
            }
            Finding::TextDiffersBetweenAlternatives {
                face,
                earlier,
                got,
                want,
                unnamed,
                reason,
                waited,
            } => {
                here(to, face);
                to.words("this text is ");
                ticked(to, got);
                to.words(", but as elaborated under ");
                ticked(to, earlier);
                to.words(" it is `").term(want);
                there(to, face, unnamed);
                to.words(" — text at `[φ ∨ ψ] → A` is elaborated once under each alternative, and the results must agree where the alternatives overlap")
                    .clause(reason);
                if_it_waited(to, waited);
            }
            Finding::TubeDoesNotStartAtTheCap {
                former,
                face,
                got,
                start,
                want,
                unnamed,
                reason,
                waited,
            } => {
                to.words("where ");
                ticked(to, face);
                to.words(" this tube starts with ");
                ticked(to, got);
                to.words(" (at ");
                ticked(to, start);
                to.words("), but the cap is ");
                ticked(to, want);
                to.words(" there").clause(unnamed).words(" — ");
                former.with_article(to);
                to.words("'s tubes must start at the cap").clause(reason);
                if_it_waited(to, waited);
            }
        }
    }
}

impl Finding {
    /// The match that this finding refuses, if the finding is a refusal by the compiler of matches ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchFaceNotMet { of, .. } => Some(of),
            _ => None,
        }
    }
}
