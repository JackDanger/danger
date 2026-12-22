// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the crate's refusal to the elaborator's error (the matches specification, 18.2): one function, [`owned`], an exhaustive `match` on `Why` and on the enums nested in it, so
//! that a variant which is added in the crate does not compile until it is answered here. Each value is read back once into a `ShownTerm`, each declared thing and each entry's name
//! into a `NamedItem`, the author's own text into a `Quoted`, each span into a `message::Place`. The findings, with their codes and their words, lie in their kinds' homes under
//! `matter/`; what they share in `matter/matches.rs`.
//!
//! [`owned`] notes the refusal, makes what every finding has, and sends each variant to the file of its sections; the files below this one hold the reading and the findings.

use super::{Judge, Kernel, MVar};
use crate::elab::shows::error::{ElabError, ElabErrorKind as EK, Related};
use crate::elab::shows::kcx::*;
use crate::elab::shows::{Cx, Deciding, ShownMetas};
use crate::matter::matches as m;
use crate::matter::reason::{self, Reason};
use crate::matter::{self, NamedItem, NotWritten, Quoted, ShownTerm, SideIs, cannot_infer as ci};
use crate::message::Part;
use crate::span::Span;
use antt_matches::judge::{Differs, NotBefore, TypeOrValue};
use antt_matches::sem::{
    Asked, Client, ClosedBy, Derived, FaceKind, Premise, Rule, SegEntry, Segment, Side, Typed,
};
use antt_matches::state::{CubeOrigin, Equation, Label, Parts, Slot, TargetPlace, TargetStep};
use antt_matches::text::{FieldLabel, Form, FunctionId, Labels, PatPlace, PatStep, PatVar};
use antt_matches::why::{
    Across, Arose, Bar, Barred, CallAt, ClauseAt, Column, Descent, EntryKind, FaceAt, Failed,
    Fault, HeadKind, Hypothesis, HypothesisOf, Invariant, MutualWhy, Near, NoArgument, Passed,
    PassedWhy, Pulls, ReachStart, Stuck, StuckAt, Undesigned, ValueKind, Why, WhyEntry,
};
use antt_terms::syntax::{ConRef, Name, SortRef};
use std::rc::Rc;
mod ends;
mod equations;
mod names;
mod noted;
mod reads;
mod recursion;
mod skeleton;
mod small;
mod tree;
use noted::{code_and_kind, the_place_that_the_span_says};
use reads::Reads;
use small::{asked, bar, client, closed_by, descent, form, head_kind, invariant, near, value_kind};

type K = Kernel;

/// What every refusal has, whichever finding it is: where it is told, and what was noted of it before anything was read back.
struct Told {
    at: Span,
    /// the arena that the span is of
    tree: u32,
    code: &'static str,
    kind: EK,
}

impl Told {
    /// The error of a finding.
    fn error(&self, finding: matter::Matter) -> ElabError {
        debug_assert!(
            (finding.code(), finding.kind()) == (self.code, self.kind.clone()),
            "what was noted of a refusal is not what its finding says"
        );
        ElabError::of(self.at, finding).came_out_of(self.tree)
    }
}

/// What a section's file is handed beside the variant: the reader, every finding's first field, and [`Told`].
struct Teller<'j, 'e, 'a, 'g, 'v> {
    r: Reads<'j, 'e, 'a, 'g, 'v>,
    of: Box<m::Of>,
    told: Told,
}

/// The clauses that a message names by their numbers, other than the one that the error is at: the report's `related`.
fn the_clauses(clauses: &[ClauseAt<K>], at: Span) -> Vec<Related> {
    clauses
        .iter()
        // (an error that stands at a pattern or a body stands IN its clause)
        .filter(|c| !(c.at.start <= at.start && at.end <= c.at.end))
        .map(|c| Related::Clause { at: c.at })
        .collect()
}

/// What reads a refusal's data back. `here`: the context in which the refusal was made; `live`, `places`: what the crate told of its state (`Failed::among`, `Failed::placed`); `at`: its span.
/// `its_own_names`: whether only the clause in which `at` lies gives names. `defined`: for a slot that an equation has decided, whether the name that the text writes there stands for that value in what is shown.
fn reader<'j, 'e, 'a, 'g, 'v>(
    judge: &'j mut Judge<'e, 'a, 'g, 'v>,
    here: Cx,
    live: Option<Vec<MVar>>,
    mut places: Vec<(MVar, PatPlace<K>)>,
    hypotheses: &[Hypothesis<K>],
    equations: &[(MVar, Val)],
    label: &Label<K>,
    at: Span,
    its_own_names: bool,
    defined: &dyn Fn(Slot) -> bool,
) -> Reads<'j, 'e, 'a, 'g, 'v> {
    // (what the label holds stands at a place too, be it an old binder or a refusal that tells of no places)
    for (x, place) in names::places_of(label) {
        if !places.iter().any(|(y, _)| *y == x) {
            places.push((x, place));
        }
    }
    // The judge's context only grows: a binder that has left Δ still stands in it, and so does the old binder of an entry that was bound again, under the same name. They are hidden
    // while the refusal is printed, so that names are given out to Γ ; Δ first, and the author's `z` is not shown as `z'`.
    let here = match live {
        Some(live) => {
            let dead = (judge.of.gamma.0..here.lvl().0)
                .map(Lvl)
                .filter(|l| !live.contains(&MVar(*l)))
                .filter(|l| !judge.el.amb.opaque_fns.iter().any(|f| f.1 == *l));
            here.displaying(dead, [], [])
        }
        None => here,
    };
    // (A hypothesis, and the record of them that a recursion more than one constructor deep goes by, is marked as what no pattern names: then a refusal that shows one does not say "is not in scope here …
    // name it there first", which cannot be followed (`Elab::not_in_scope`). Whoever shows one says what it is.)
    let in_the_context = |x: &&Hypothesis<K>| x.0.0.0 < here.lvl().0;
    let here = here.displaying(
        [],
        [],
        hypotheses.iter().filter(in_the_context).map(|x| x.0.0),
    );
    // (so too the proof of an index equation, which no text names either)
    let proofs = (equations.iter().map(|(q, _)| q.0)).filter(|q| q.0 < here.lvl().0);
    let here = here.displaying([], [], proofs.collect::<Vec<Lvl>>());
    let member = judge.member_at(at);
    let names::Named {
        here,
        stands,
        bound_again,
        tuples,
        matched,
        opened,
        mut decided,
    } = judge.as_the_text_names_them(here, &places, member, label, at, its_own_names);
    // (of a field's hypothesis: what stands at the field's place now, by the label, which is settled where the refusal is made, or by the field's newest binder)
    let now_at = |slot: Slot| {
        let row = label.row(slot);
        let again = (bound_again.iter()).find(|(old, _)| Some(*old) == row.own);
        let newest = |(_, new): &(MVar, MVar)| here.k.value(judge.st, here.lvl().0 - 1 - new.0.0);
        again.map_or(row.held.as_held().0, newest)
    };
    let hypotheses = (hypotheses.iter())
        .map(|(x, of)| {
            let of = match of {
                HypothesisOf::Field(place) => Some(
                    (place.as_ref())
                        .and_then(|place| names::slot_at(label, place))
                        .map(now_at),
                ),
                HypothesisOf::Below => None,
            };
            (*x, of)
        })
        .collect();
    let here = judge.with_what_was_opened(here, label, &opened);
    decided.retain(|(_, slot)| defined(*slot));
    let here = judge.with_what_was_decided(here, label, &decided);
    let opened_arguments = (opened.iter())
        .filter(|(_, _, steps)| *steps == 0)
        .map(|(whole, place, _)| {
            let name = judge.el.terms().name_str(whole.name);
            let argument = place.column as u32 + 1;
            (argument, judge.el.named_bare(&name, None), whole.bound)
        })
        .collect();
    Reads {
        judge,
        here,
        stands,
        bound_again,
        tuples,
        matched,
        member,
        not_exact_at: None,
        opened_arguments,
        hypotheses,
        equations: equations.to_vec(),
        unnamed: Default::default(),
    }
}

/// A missing case, as the second run of a refused declaration comes to it. It is read back at once, while its binders stand, into the clause that is to be written for it, and
/// kept for the refusal ([`tree`]). With it goes the first variable that was found empty since the last one, and which is no private field.
pub(super) fn a_missing_case<'g, 'v>(
    judge: &mut Judge<'_, '_, 'g, 'v>,
    failed: Failed<Kernel, Cx>,
) {
    let live: Option<Vec<MVar>> = failed.live().map(<[MVar]>::to_vec);
    let places = failed.places().to_vec();
    let (_, label, at, here) = failed.into_parts();
    let empty = std::mem::take(&mut judge.empty);
    let none = |_| false;
    let mut r = reader(
        judge,
        here,
        live,
        places,
        &[],
        &[],
        &label,
        at,
        false,
        &none,
    );
    let empty = (empty.into_iter()).find(|y| !r.is_a_private_field(&label, *y));
    let split = r.judge.split_with_no_case(r.member, &label, at);
    let (mut nth, mut of) = (0, 1);
    while nth < of {
        let (case, slots) =
            r.skeleton_naming(&label, (true, true), empty, Some((nth, &mut of, split)));
        let case = r.with_its_constructor(case);
        let before = case.places.len() - slots.len();
        let split = split.and_then(|it| slots.iter().position(|slot| *slot == Some(it)));
        let split = split.map(|at| (before + at) as u32);
        let empty = empty.and_then(|y| r.variable(y));
        r.judge.missing.push(m::Missing { case, empty, split });
        nth += 1;
    }
}

/// The one function from a `Failed` to an `ElabError` (18.2). It takes the judge, and not the elaborator, which the judge holds on loan.
pub(super) fn owned<'g, 'v>(
    judge: &mut Judge<'_, '_, 'g, 'v>,
    failed: Failed<Kernel, Cx>,
) -> ElabError {
    let live: Option<Vec<MVar>> = failed.live().map(<[MVar]>::to_vec);
    let places = failed.places().to_vec();
    let hypotheses = failed.hypotheses().to_vec();
    let equations = failed.equations().to_vec();
    let (why, label, at, here) = failed.into_parts();
    debug_assert!(
        the_place_that_the_span_says(&why).is_none_or(|place| place == at),
        "a refusal ({}) holds another place than it stands at: its finding has no field for that place",
        why.name(),
    );
    // A face that is not met is told by the crate at the first clause of the path constructor's case, whole. Where ONE clause makes the case that the label says, the refusal stands at that clause's body:
    // beneath a later argument's match it can be another clause than the first.
    let told_at = at;
    let at = match (&why, label.form) {
        (Why::FaceNotMet { at: face, .. }, Form::Clauses | Form::LocalElim) => {
            let of_the_cube = match face.cube {
                CubeOrigin::Constructor(c) => Some(c),
                _ => None,
            };
            (judge.body_of_the_case(judge.member_at(at), &label, of_the_cube)).unwrap_or(at)
        }
        // An index equation that cannot be solved is told by the crate at the split: the pattern that the first clause alive there writes, whatever case the equation arose in. It stands at the
        // pattern of the case's OWN constructor, in the first clause, or case of an `elim`, that writes it.
        (Why::Stuck(stuck), Form::Clauses | Form::LocalElim) => (stuck.constructor)
            .and_then(|c| judge.pattern_of_the_case(judge.member_at(at), &label, c, stuck.split))
            .unwrap_or(at),
        (Why::NotData { .. }, Form::Clauses) => judge.elim_of_no_case(at).unwrap_or(at),
        _ => at,
    };
    // An error says whose it is by the arena that it was raised in, and each function of a `mutual` block has its own. A refusal can be made when another member's arena is in hand, or none: a face
    // is checked once every body is read. It is the function's in whose clauses it lies.
    let member = judge.member_at(at);
    let tree = (member.and_then(|i| judge.members.get(i)))
        .map_or_else(|| judge.el.ast.tree(), |member| member.ast.tree());
    // the elaborator's own refusal passes through whole (18.3)
    if let Why::RefusedOutside = why {
        let mut refusal = (judge.in_a_copy.take()).unwrap_or_else(|| {
            ElabError::internal(
                at,
                "the compiler of matches lost a refusal that came from outside it",
            )
        });
        if refusal.blames_the_text() {
            let _noted = (judge.el).deciding(|| Deciding::Finished(Box::new(refusal.clone())));
            let none = |_| false;
            let mut r = reader(judge, here, live, places, &[], &[], &label, at, true, &none);
            let case = r.skeleton(&label, false);
            let unnamed_parts = case != r.skeleton_with_blanks(&label);
            let case = Box::new(r.with_its_constructor(case));
            let aside = crate::matter::in_the_case(&case, unnamed_parts);
            let added = crate::matter::Added::InOneOfTheCasesCovered {
                case,
                unnamed_parts,
            };
            refusal
                .message
                .adding(|| Some(added), |message| message.add_aside(&aside));
        }
        return refusal;
    }
    // The verdict is reached: a premise said no. It is noted as it stands with no term written, so that a limit met while the terms are read back costs the print and not the refusal
    // (18.2: a refusal that is finished while more is sought to say). Not a refusal that waits: its check can be put off.
    let (code, kind) = code_and_kind(&why);
    let noted = (!matches!(why, Why::RestsOn { .. } | Why::WaitsOn { .. })).then(|| {
        let said = crate::m![
            "this match is refused (",
            code,
            "); a limit was met while the refusal was being written out, so its terms are not shown"
        ];
        let bare = ElabError::new(kind.clone(), at, said).came_out_of(tree);
        judge.el.deciding(|| Deciding::Finished(Box::new(bare)))
    });
    // A face is checked of a cube that a step has bound again, against a label that is older (14.5): the copy's dimensions are the label's, under new binders. They go by one name. (The dimensions of one
    // cube are bound one after another.)
    let mut places = places;
    if let Why::FaceNotMet {
        at: FaceAt {
            cube: CubeOrigin::Constructor(c),
            ..
        },
        entries,
        ..
    } = &why
        && let Some(cube) = entries.iter().find(|e| matches!(e.kind, EntryKind::Cube))
    {
        let dims = (judge.el.data_read(c.data)).map_or(0, |d| d.con(*c).dims);
        let mut left = names::dimensions_of(&label, *c);
        left.retain(|place| {
            !places
                .iter()
                .any(|(_, taken)| names::same_place(taken, place))
        });
        for (k, place) in (0..dims).zip(left) {
            let dimension = MVar(Lvl(cube.var.0.0 + k));
            if !places.iter().any(|(y, _)| *y == dimension) {
                places.push((dimension, place));
            }
        }
    }
    // (the type that the refusal quotes at a pattern of one clause, if it is one of these)
    let quoted = match &why {
        Why::NotData { scrutinee: t, .. }
        | Why::ExpectedRecord { slot: t, .. }
        | Why::LabelsDoNotFit { slot: t, .. }
        | Why::TupleArity { slot: t, .. } => Some(t.ty),
        Why::GoalIsAPretype { goal, .. } => Some(*goal),
        _ => None,
    };
    // (A missing case is a clause to write, whose names are its own. What an earlier equation has solved whole is shown as the variable that it was, below.)
    let defined = |slot: Slot| match &why {
        Why::MissingCase { .. } => false,
        Why::Stuck(stuck) => !(stuck.solved_whole.iter()).any(|solved| solved.slot == Some(slot)),
        _ => true,
    };
    let mut r = reader(
        judge,
        here,
        live,
        places,
        &hypotheses,
        &equations,
        &label,
        at,
        quoted.is_some() || (matches!(why, Why::FaceNotMet { .. }) && at != told_at),
        &defined,
    );
    if let Some(mut calls) = r.judge.calls_as_told.take() {
        r.here = r.here.at_a_leaf();
        let reach = r.here.reach();
        (calls.levels).retain(|l| reach.is_an_unnamed_hypothesis(Lvl(*l)));
        r.here.has_the_hypotheses(calls);
    }
    // (4.5's refusal names a slot of the label by its number: which place of the patterns that is, the label says)
    if let Why::NotExactSplit { column, .. } = &why {
        r.not_exact_at = names::place_of_the_slot(&label, Slot(*column));
    }
    let mut of = Box::new(m::Of {
        label: r.skeleton(&label, matches!(why, Why::MissingCase { .. })),
        written_as: form(label.form),
    });
    // (an argument that the equations have opened is shown as the text writes it, and not as `_`; an implicit one that the clauses pass over, as it is to be bound)
    if let (Why::Stuck(_), Form::Clauses) = (&why, label.form) {
        for (argument, name, _) in r.opened_arguments.clone() {
            (of.label).shows_the_decided_argument_as(argument, name);
        }
    }
    // (these two show the label as a case, and the second advises to write it)
    if let Why::Overlap { .. } | Why::MissingCase { .. } = &why {
        of.label = r.with_its_constructor(of.label.clone());
    }
    // (What an earlier equation has solved whole is live no more, so it stands among no places: where its slot stands, the label still says. Of a function's clauses alone, as `names` has it.)
    if let (Why::Stuck(stuck), Form::Clauses) = (&why, label.form) {
        for solved in &stuck.solved_whole {
            let place = solved
                .slot
                .and_then(|slot| names::place_of_the_slot(&label, slot));
            if let Some(place) = place {
                let named_in_the_text =
                    (r.judge).names_the_place(r.member, label.columns.len(), at, &place);
                // (the label shows what the equations have decided as `_`: where the clause writes a name for the whole argument, the case is shown as the clause has it)
                if let (true, true, Some(name)) = (
                    named_in_the_text,
                    place.path.is_empty(),
                    r.variable(solved.var),
                ) {
                    (of.label).shows_the_decided_argument_as(place.column as u32 + 1, name);
                }
                r.stands.push((
                    solved.var,
                    m::Stands {
                        argument: place.column as u32 + 1,
                        whole: place.path.is_empty(),
                        named_in_the_text,
                        part_of: None,
                    },
                ));
            }
        }
    }
    let told = Told {
        at,
        tree,
        code,
        kind,
    };
    // (a result type is quoted with the names of the tuples that the clause writes for its variables)
    let (why, quoted) = match why {
        Why::GoalIsAPretype { goal, node } => {
            let ([goal, _], _) = r.with_the_texts_tuples([goal, goal]);
            (Why::GoalIsAPretype { goal, node }, Some(goal))
        }
        why => (why, quoted),
    };
    let (shown_in, unnamed) = (r.here.clone(), r.unnamed.clone());
    let teller = Teller { r, of, told };
    let mut refusal = match why {
        // sections 4, 5, 8, 14, 15
        Why::Arity { .. }
        | Why::TooFewDimensions { .. }
        | Why::NonLinear { .. }
        | Why::Scope { .. }
        | Why::Overlap { .. }
        | Why::CoversNothing { .. }
        | Why::NotExactSplit { .. }
        | Why::WrongConstructor { .. }
        | Why::ConstructorOfTwoTypes { .. }
        | Why::ConstructorArity { .. }
        | Why::NoSuchField { .. }
        | Why::FieldNamedAgain { .. }
        | Why::NamedOutOfOrder { .. }
        | Why::Inaccessible { .. }
        | Why::MissingCase { .. }
        | Why::CaseLeftOut { .. }
        | Why::Unreachable { .. }
        | Why::StaysOver { .. }
        | Why::SplitInsideACube { .. }
        | Why::PatternAtAPretype { .. }
        | Why::NotDesigned { .. } => tree::tree(teller, why),
        // (Of the variables that stand in the quoted type: a binder of that type may be spelled like one that only the refusal's data show.)
        Why::NotData { .. }
        | Why::ExpectedRecord { .. }
        | Why::LabelsDoNotFit { .. }
        | Why::TupleArity { .. }
        | Why::GoalIsAPretype { .. } => {
            let mut refusal = tree::tree(teller, why);
            let written = quoted.and_then(|ty| {
                crate::elab::shows::read_back_to_show(&shown_in.k, judge.st, ty, &[])
            });
            let (ts, depth) = (judge.el.terms(), shown_in.lvl().0);
            unnamed.borrow_mut().retain(|one| {
                (written.zip(depth.checked_sub(one.level + 1)))
                    .is_some_and(|(t, index)| antt_text::print::occurs(ts, t, index))
            });
            (judge.el).say_what_the_text_cannot_name(&shown_in, &unnamed.borrow(), &mut refusal);
            refusal
        }
        // section 7
        Why::Stuck(_) => equations::equations(teller, why),
        // sections 11 and 12
        Why::NotStructural { .. }
        | Why::NoBelow { .. }
        | Why::ParametersInTheReach { .. }
        | Why::ReachNotMovable { .. }
        | Why::IndexLeaf { .. }
        | Why::CallHasNoHead { .. }
        | Why::ArgumentOfACallAtNoRecord { .. }
        | Why::CallDiffers { .. }
        | Why::CallsEquationFails { .. }
        | Why::NoRecursionVariable { .. }
        | Why::NoChoiceServes { .. }
        | Why::MutualBlock { .. }
        | Why::NoExpectedType
        | Why::GoalIsNoFunction { .. }
        | Why::GoalHasNoArgument { .. }
        | Why::HypothesisOnANestedPattern { .. }
        | Why::HypothesisOfNoRecursiveField { .. }
        | Why::HypothesisWhereNoMotiveIsWritten { .. }
        | Why::HypothesisBlank { .. } => {
            let mut refusal = recursion::recursion(teller, why);
            // (Of these, of the four above and of a face. A case that nobody wrote has no left side on which to name a variable, and a comparison of the text's tells of its variables itself. The few other refusals that show a term say nothing yet.)
            (judge.el).say_what_the_text_cannot_name(&shown_in, &unnamed.borrow(), &mut refusal);
            // (what only the refusal's data show, the case's label among them, is listed and not said)
            refusal.lists_as_not_in_scope(unnamed.borrow().iter().map(|one| one.name.clone()));
            refusal
        }
        // (the comparison tells of what its two sides show; this is for the type at which they were compared)
        Why::FaceNotMet { .. } => {
            let mut refusal = ends::ends(teller, why);
            (judge.el).say_what_the_text_cannot_name(&shown_in, &unnamed.borrow(), &mut refusal);
            refusal
        }
        // sections 13 and 14; no premise said no; 18.4
        Why::ClauseNotConfirmed { .. }
        | Why::WaitsOn { .. }
        | Why::Limit { .. }
        | Why::RestsOn { .. }
        | Why::Internal(_) => ends::ends(teller, why),
        Why::RefusedOutside => unreachable!("answered above"),
    };
    if refusal.blames_the_text() {
        (judge.el).say_what_a_form_waits_for(&shown_in, &mut refusal);
    }
    drop(noted);
    refusal
}
