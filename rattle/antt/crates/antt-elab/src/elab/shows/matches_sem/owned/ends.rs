// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sections 13 and 14, the ends at which no premise said no, and 18.4's faults.

use super::*;
use crate::matter::{
    boundary_mismatch as bm, clause_not_confirmed as cnc, depends_on_unadmitted as dou, internal,
};

/// Sections 13 and 14, the ends at which no premise said no, and 18.4's faults. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn ends<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
    let Teller { mut r, of, told } = teller;
    let at = told.at;
    match why {
        Why::ClauseNotConfirmed {
            clause,
            over,
            left,
            right,
            ty,
        } => {
            let text = r.compared_as_the_text_has_them(
                (left, right, Some(ty)),
                false,
                at,
                [SideIs::LeftHandSide, SideIs::RightHandSide],
            );
            let (clause, over) = (Box::new(r.clause(clause)), r.entries(over));
            r.closed_by_its_reason(&text, |compared| {
                told.error(
                    cnc::Finding::MatchClauseDoesNotHoldByComputation {
                        of: of.clone(),
                        clause: clause.clone(),
                        over: over.clone(),
                        compared,
                    }
                    .into(),
                )
            })
        }
        Why::FaceNotMet {
            at:
                FaceAt {
                    cube,
                    copy_of,
                    face,
                    kind,
                },
            differs,
            entries,
        } => {
            let (found, wanted, ty) = differs.into_parts();
            // (what the clause in hand writes as a tuple of names is shown so)
            let ([found, wanted], as_tuples) = r.with_the_texts_tuples([found, wanted]);
            let mut of = of;
            for (variable, parts, labels) in as_tuples {
                of.label.has_a_tuple_for(&variable, parts, labels);
            }
            let are = [SideIs::Found, SideIs::Required];
            // The face is a term of the message too: a dimension that it shows and the text writes as `_` is told of with the two values' variables, in words and as data. The refusal's context has
            // the text's names, of a function's clauses and of an `elim` expression's cases (`names`). Not in the statement of a clause, which has neither.
            // (It is shown from OUTSIDE itself: under `j = 0` the face `j = 0` is ⊤. The two values are shown under it, as they were compared.)
            let (face_shown, of_the_face) = (r.judge.el).show_val_metas(&r.here, r.judge.st, &face);
            let outside = r.assumes(face);
            let mut text = r.compared_as_the_text_has_them((found, wanted, ty), true, at, are);
            if matches!(of.written_as, m::Form::Clauses | m::Form::LocalElim) {
                text.shown.extend(of_the_face);
            }
            // In plain terms: the two with the match's index equations proved by `refl`, where that shows more than the two as they are quoted. Nothing is said while something is open in either.
            // (by the terms: `text.shown` leaves out what a print has cut)
            let (el, mut open) = (&*r.judge.el, crate::elab::shows::ShownMetas::default());
            (text.shown.printed.iter()).for_each(|(t, _)| open.note(&el.metas, el.terms(), *t));
            let proved = (open.is_empty() && text.shown.is_empty())
                .then(|| r.with_the_equations_proved((found, wanted)))
                .flatten()
                .map(|(found, wanted)| {
                    let [(found, _), (wanted, of_the_print)] = (r.judge.el)
                        .show_two_vals_metas_capped(&r.here, r.judge.st, ty, &found, &wanted);
                    // (of the value that is required: it is the one that a reader would write)
                    let by_clauses = matches!(of.written_as, m::Form::Clauses);
                    let unlike = r.printed_unlike_source(&of_the_print, by_clauses);
                    (ShownTerm::of(&found), ShownTerm::of(&wanted), unlike)
                });
            // (Two that are then printed alike differ in the proofs alone: that is said, and not "computes to `n`, and there it must be `n`".)
            let plainly = proved.and_then(|(found, wanted, (undeclared, in_antts_notation))| {
                let quoted = (text.first.print(), text.second.print());
                let plain = (found.part().print(), wanted.part().print());
                match (plain.0 == plain.1, plain == quoted) {
                    (true, _) => Some(bm::Plainly::PrintedAlike { both: found }),
                    (false, true) => None,
                    // (a value that names what nobody declared cannot be written at all: it is no plain term)
                    (false, false) if undeclared => None,
                    (false, false) => Some(bm::Plainly::Differ {
                        found,
                        required: wanted,
                        in_antts_notation,
                    }),
                }
            });
            let under_the_face = std::mem::replace(&mut r.here, outside);
            if let (CubeOrigin::Constructor(c), m::Form::LocalElim) = (&cube, &of.written_as) {
                of.label = r.as_the_case_of(of.label.clone(), *c, false);
            }
            let hypotheses = r.hypotheses_shown_as(text.shown.unnamed_hyps.iter());
            let proofs = r.proofs_shown_as(text.shown.unnamed_hyps.iter());
            let indexed = |c: ConRef| {
                let d = r.judge.el.data_read(c.data);
                d.is_some_and(|d| d.sorts[d.con(c).sort as usize].nindices > 0)
            };
            let moved = !hypotheses.is_empty()
                && !(r.judge.local.as_deref()).is_some_and(|cases| cases.with_a_motive)
                && matches!(kind, FaceKind::Composite | FaceKind::Coercion)
                && matches!(cube, CubeOrigin::Constructor(c) if indexed(c));
            let under_equations = (!proofs.is_empty() || plainly.is_some() || moved).then(|| {
                Box::new(bm::UnderEquations {
                    proofs,
                    plainly,
                    moved,
                })
            });
            let (cube, copy_of, face, entries) = (
                r.cube(cube),
                copy_of.map(|by| Box::new(asked(by))),
                ShownTerm::of(&face_shown),
                r.entries(entries),
            );
            // (`closed_by_its_reason` can compare the two values again)
            r.here = under_the_face;
            let mut refusal = r.closed_by_its_reason(&text, |compared| {
                let (of, cube, copy_of, face, entries, hypotheses, under_equations) = (
                    of.clone(),
                    cube.clone(),
                    copy_of.clone(),
                    face.clone(),
                    entries.clone(),
                    hypotheses.clone(),
                    under_equations.clone(),
                );
                told.error(
                    bm::Finding::MatchFaceNotMet {
                        of,
                        cube,
                        copied_by: copy_of,
                        face,
                        compared,
                        entries,
                        hypotheses,
                        under_equations,
                    }
                    .into(),
                )
                .with_sides_as_data(Some(text.second.clone()), Some(text.first.clone()))
            });
            // (they are two values, and are told as the session's own clause tells them: what is found first, then what is required)
            refusal.message.adding(
                || {
                    Some(matter::Added::WhereTheValuesDiffer {
                        found: ShownTerm::try_of(&text.first)?,
                        required: ShownTerm::try_of(&text.second)?,
                    })
                },
                |message| {
                    matter::begin_with_where_the_values_differ(message, &text.first, &text.second);
                },
            );
            // What the words explain by a legend the data list too: no text names a hypothesis or an equation's proof, so a term that shows one does not paste back.
            (refusal.related).extend(text.shown.unnamed_hyps.iter().map(|h| Related::NotInScope {
                name: crate::names::shown(h).into_owned(),
            }));
            refusal
        }
        Why::WaitsOn {
            meta,
            asked: by,
            values,
            under,
        } => {
            if let Some(face) = under {
                r.assumes(face);
            }
            // (Where the judgment could not say which: the first thing that is open in what the match looks into: a term's metavariable, or a level's.)
            let open = match (meta, values.first()) {
                (Some(meta), _) => Some(crate::elab::shows::meta::Undetermined::Meta(meta)),
                (None, Some(whole)) => r.first_open_in(whole.value),
                (None, None) => None,
            };
            let (meta, level) = match open {
                Some(crate::elab::shows::meta::Undetermined::Meta(meta)) => (Some(meta), None),
                Some(crate::elab::shows::meta::Undetermined::Level(p)) => (None, Some(p)),
                None => (None, None),
            };
            let in_an_elim = match (&of.written_as, open, values.first()) {
                (m::Form::LocalElim, Some(open), Some(whole)) => r
                    .looked_into_in_an_elim(open, whole.value, by)
                    .map(Box::new),
                _ => None,
            };
            let values = values.into_iter().map(|v| r.valued(v)).collect();
            // whose it is, "the implicit argument {A} of `f` (introduced at 3:9)", as data, with its place for the report's `related`
            let shown = ShownMetas {
                terms: meta.into_iter().collect(),
                levels: level.into_iter().collect(),
                ..ShownMetas::default()
            };
            let (reason, places) = r.judge.el.whose(&shown).into_reason();
            let refusal = told
                .error(
                    ci::Finding::MatchNeedsWhatIsStillOpen {
                        of,
                        asked: Box::new(asked(by)),
                        values,
                        in_an_elim,
                        // (It also notes where the metavariable stands behind a comparison that has FAILED.)
                        open: meta.map(|meta| {
                            Box::new(ci::WaitedFor {
                                undetermined: r.judge.el.undetermined_as_data(meta),
                                reason: reason.clone(),
                            })
                        }),
                        level: level.map(|p| {
                            let (shown_as, decided_by) = r.judge.el.undetermined_level_as_data(p);
                            Box::new(ci::WaitedForALevel {
                                shown_as,
                                decided_by,
                                reason,
                            })
                        }),
                    }
                    .into(),
                )
                .with_related(places);
            match (meta, level) {
                (Some(meta), _) => refusal.about(meta),
                (None, Some(level)) => refusal.about_a_level(level),
                (None, None) => refusal,
            }
        }
        // (it cannot be made: `Kernel`'s `Types::Limit` has no value)
        Why::Limit { limit, .. } => match limit {},
        Why::RestsOn {
            sort,
            wanted,
            asked: by,
        } => {
            let declaration = Box::new(r.sort(sort));
            // (by the name of its row in the table, as every other refusal for want of a declaration names it)
            let row = (r.judge.el.seen).row_of_kernel(&[crate::elab::shows::KernelRef::Sort(sort)]);
            let name = match row {
                Some(row) => row.name.to_string(),
                None => declaration.whole().unwrap_or("…").to_string(),
            };
            let finding = dou::Finding::MatchNeedsDerivedDefinitionsThatWereNotAdmitted {
                of,
                data_type: declaration,
                wanted: r.derived(wanted),
                asked: Box::new(asked(by)),
            };
            r.judge.el.rests_on(
                at,
                &name,
                crate::message::Message::of(matter::Matter::from(finding)),
            )
        }
        Why::Internal(fault) => told.error(match fault {
            Fault::KernelRefused {
                asked: by,
                state,
                refusal,
            } => internal::Finding::MatchInternalRejectedByTheKernel {
                of,
                asked: by.map(|by| Box::new(asked(by))),
                state: r.entries(state),
                refusal: refusal.held(),
            }
            .into(),
            Fault::StateBroken {
                invariant: which,
                state,
            } => internal::Finding::MatchInternalStateBreaksAnInvariant {
                of,
                invariant: invariant(which),
                state: r.entries(state),
            }
            .into(),
            Fault::NoWitness {
                value,
                before,
                client: c,
                part,
                headed_by,
            } => internal::Finding::MatchInternalNoWitnessFound {
                of,
                value: Box::new(r.valued(value)),
                before: Box::new(r.entry_of(before)),
                client: client(c),
                part: Box::new(r.valued(part)),
                headed_by: headed_by.map(|x| Box::new(r.entry_of(x))),
            }
            .into(),
            Fault::WitnessNames { witness, names } => {
                internal::Finding::MatchInternalWitnessNamesWhatItAvoids {
                    of,
                    witness: Box::new(r.valued(witness)),
                    names: Box::new(r.entry_of(names)),
                }
                .into()
            }
            Fault::WitnessDiffers(differs) => {
                internal::Finding::MatchInternalWitnessDiffersFromItsValue {
                    of,
                    compared: r.compared(differs, false),
                }
                .into()
            }
            Fault::IllTypedToAJudgment { value, asked: by } => {
                internal::Finding::MatchInternalValueIllTypedAtAJudgment {
                    of,
                    value: Box::new(r.valued(value)),
                    asked: by.map(|by| Box::new(asked(by))),
                }
                .into()
            }
            Fault::DerivedLacks { family, wanted } => {
                internal::Finding::MatchInternalDerivedDefinitionWanting {
                    of,
                    data_type: Box::new(r.sort(family)),
                    wanted: r.derived(wanted),
                }
                .into()
            }
            Fault::WalkAndTreeDiffer {
                clause,
                case,
                tree_refutes,
            } => internal::Finding::MatchInternalStatementAndTreeDifferOnACase {
                of,
                clause: Box::new(r.clause(clause)),
                case: Box::new(r.skeleton(&case, false)),
                tree_refutes,
            }
            .into(),
            Fault::LeafDiffers { differs, name } => {
                internal::Finding::MatchInternalStatementAndTermDifferAtAClausesBody {
                    of,
                    compared: r.compared(differs, false),
                    name: name.map(|x| Box::new(r.pat_var(x, at))),
                }
                .into()
            }
            Fault::NothingStopped => {
                internal::Finding::MatchInternalFirstStopAskedForWithNone { of }.into()
            }
        }),
        _ => unreachable!("sent elsewhere"),
    }
}
