// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sections 11 and 12: recursion, and the local `elim`.

use super::*;
use crate::ast::{ArgPat, Pat, PatHead};
use crate::matter::{
    cannot_infer as ci, constructor_arity as ca, expected_function_type as eft,
    expected_record as er, not_structural as ns, not_yet_supported as nys, scope,
    type_mismatch as tm,
};

/// A function of the `mutual` block that is compiled, by its number. (A block stands among a module's own declarations, never under a `where`: so its functions are items of the module, and have
/// whole names.)
fn member_named(r: &Reads<'_, '_, '_, '_, '_>, f: FunctionId) -> Option<NamedItem> {
    let token = r.judge.members.get(f.0 as usize)?.of.name;
    let name = r.spelled(r.judge.el.name(token));
    let whole = r.judge.el.whole_name_at(token);
    Some(r.judge.el.named_bare(&name, Some(&whole)))
}

/// Of each function of the block, those that it calls; `back`: those that call it. A hole may come to call any.
fn calls(r: &Reads<'_, '_, '_, '_, '_>, back: bool) -> Vec<Vec<usize>> {
    let members = &r.judge.members;
    let mut next = vec![Vec::new(); members.len()];
    for (caller, member) in members.iter().enumerate() {
        let callees = match member.ast.has_a_hole() {
            true => Vec::from_iter(0..members.len()),
            false => Vec::from_iter(member.of.calls.iter().map(|(call, _)| call.of.0 as usize)),
        };
        match back {
            true => callees.iter().for_each(|callee| next[*callee].push(caller)),
            false => next[caller] = callees,
        }
    }
    next
}

/// What `next` leads to from `from`, itself included, but for what was `met` before: each after all that it leads to, if that does not lead back.
fn led_to(next: &[Vec<usize>], from: usize, met: &mut [bool]) -> Vec<usize> {
    let (mut left, mut todo) = (Vec::new(), vec![(from, false)]);
    while let Some((f, done)) = todo.pop() {
        if done {
            left.push(f);
        } else if !std::mem::replace(&mut met[f], true) {
            todo.push((f, true));
            todo.extend(next[f].iter().map(|g| (*g, false)));
        }
    }
    left
}

/// Of each function of the block, whether `from` calls it, directly or through others, or is it. `back`: whether it calls `from`.
fn reached(r: &Reads<'_, '_, '_, '_, '_>, from: usize, back: bool) -> Vec<bool> {
    let mut met = vec![false; r.judge.members.len()];
    led_to(&calls(r, back), from, &mut met);
    met
}

/// The cut with those functions first, unless that is none or all of them.
fn cut_at(r: &Reads<'_, '_, '_, '_, '_>, first: &[bool]) -> Option<Box<m::Cut>> {
    let ([forth, back], mut met) = ([false, true].map(|b| calls(r, b)), vec![false; first.len()]);
    let left = Vec::from_iter((0..first.len()).flat_map(|f| led_to(&forth, f, &mut met)));
    met.fill(false);
    // (Kosaraju: each walk back is one cycle of calls, or one function, and callers come first)
    let mut cycles = Vec::from_iter(left.iter().rev().map(|f| led_to(&back, *f, &mut met)));
    cycles.iter_mut().for_each(|cycle| cycle.sort_unstable());
    let mut parts = [Vec::new(), Vec::new()];
    for f in cycles.into_iter().rev().flatten() {
        parts[usize::from(first[f])].extend(member_named(r, FunctionId(f as u32)));
    }
    let [then, first] = parts;
    (!first.is_empty() && !then.is_empty()).then(|| Box::new(m::Cut { first, then }))
}

/// The cut that puts `callee` and all that it calls first, if `caller` is not among them.
fn cut_before(r: &Reads<'_, '_, '_, '_, '_>, callee: usize, caller: usize) -> Option<Box<m::Cut>> {
    let first = reached(r, callee, false);
    cut_at(r, &first).filter(|_| !first[caller])
}

/// Sections 11 and 12: recursion, and the local `elim`. Any other variant is sent elsewhere by [`super::owned`], whose match is the exhaustive one.
pub(super) fn recursion<'v>(teller: Teller<'_, '_, '_, '_, 'v>, why: Why<K>) -> ElabError {
    let Teller { mut r, of, told } = teller;
    let at = told.at;
    match why {
        Why::NotStructural {
            call,
            columns,
            passed,
            bound_by_a_local_elim,
        } => {
            let columns = (columns.into_iter())
                .map(|column: Column<K>| m::Column {
                    place: r.pat_place(column.place),
                    does: descent(column.does),
                    barred_by: column.barred_by.map(|call| r.call(call)),
                })
                .collect();
            let mut passed_over = Vec::new();
            for Passed { candidate, why } in passed {
                let why = match why {
                    PassedWhy::NoHeadForm => m::PassedWhy::NoHeadForm,
                    PassedWhy::NoBelow(by) => m::PassedWhy::NoBelow {
                        closed_by: closed_by(by),
                    },
                };
                passed_over.push(m::Passed {
                    candidate: r.entry(candidate),
                    why,
                });
            }
            // (the function in whose clauses the refusal lies is the caller: the refusal stands at the call)
            let of_a_sibling = r.member.is_some_and(|caller| caller != call.of.0 as usize);
            let has_no_argument = (r.judge.members.iter())
                .flat_map(|member| member.of.calls.iter().zip(&member.of.written))
                .find(|((it, _), _)| it.at == call.at)
                .is_some_and(|((it, _), written)| {
                    // (an explicit argument that is left out reads as `Other`)
                    let explicit = |a| matches!(a, &antt_matches::text::CallArg::Other);
                    written.iter().all(Option::is_none) && it.args.iter().any(explicit)
                });
            let el = &r.judge.el;
            let has_dimensions = |g: &&crate::ast::GlobalId| match el.seen.row(**g).kernel {
                crate::elab::shows::KernelRef::Con(c) => {
                    (el.seen.data_read(c.data)).is_some_and(|data| data.con(c).dims > 0)
                }
                _ => false,
            };
            let path_constructor = (r.judge.members.iter().flat_map(|member| member.clauses))
                .filter(|it| it.span.start <= call.at.start && call.at.end <= it.span.end)
                .filter_map(|clause| match &clause.lhs {
                    crate::scope::ClauseLhs::Patterns { pats, .. } => Some(pats),
                    crate::scope::ClauseLhs::Alias => None,
                })
                .flatten()
                .flat_map(|(ArgPat::Explicit(p) | ArgPat::Named(_, p))| {
                    super::super::scan::pat_walk(p)
                })
                .find_map(|p| match p {
                    Pat::Con {
                        con: PatHead::Con(all),
                        ..
                    } => all
                        .first()
                        .filter(|_| all.iter().all(|g| has_dimensions(&g))),
                    _ => None,
                })
                .map(|g| Box::new(el.named_bare(el.seen.row(*g).name, None)));
            told.error(
                ns::Finding::MatchNotStructural {
                    of,
                    path_constructor,
                    parted: (r.member.filter(|_| of_a_sibling))
                        .and_then(|caller| cut_before(&r, call.of.0 as usize, caller)),
                    call: r.call(call),
                    of_a_sibling,
                    places: columns,
                    passed: passed_over,
                    bound_by_a_local_elim,
                    has_no_argument,
                }
                .into(),
            )
        }
        Why::NoBelow {
            call,
            pattern,
            depth,
            family,
            closed_by: by,
        } => told.error(
            ns::Finding::MatchCallTooDeepForItsType {
                of,
                call: r.call(call),
                pattern,
                depth,
                data_type: Box::new(r.sort(family)),
                closed_by: closed_by(by),
            }
            .into(),
        ),
        Why::ParametersInTheReach {
            y,
            first_of_the_reach,
            starts_there_for,
            parameter,
            not_before,
        } => told.error(
            ns::Finding::MatchParameterDependsOnWhatTheRecursionGeneralizes {
                of,
                recursed_on: Box::new(r.entry(y)),
                generalizes_from: Box::new(r.entry(first_of_the_reach)),
                starts_there_for: r.reach_start(starts_there_for),
                parameter: parameter + 1,
                not_before: r.not_before(*not_before),
            }
            .into(),
        ),
        Why::ReachNotMovable {
            starts_there_for,
            y,
            first_of_the_reach,
            entry,
        } => told.error(
            ns::Finding::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
                of,
                starts_there_for: r.reach_start(starts_there_for),
                recursed_on: Box::new(r.entry(y)),
                generalizes_from: Box::new(r.entry(first_of_the_reach)),
                entry: Box::new(r.entry(entry)),
            }
            .into(),
        ),
        Why::IndexLeaf { y, path, leaf } => told.error(
            ns::Finding::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable {
                of,
                recursed_on: Box::new(r.entry(y)),
                place: Box::new(r.target_place(path)),
                a_variable_at: r.subtype_of_the_variable(leaf.value).map(Box::new),
                holds: Box::new(r.valued(leaf)),
            }
            .into(),
        ),
        Why::CallHasNoHead {
            call,
            path,
            value,
            wanted,
        } => told.error(
            ns::Finding::MatchCallLacksTheConstructorOfThePattern {
                of,
                call: r.call(call),
                place: Box::new(r.pat_place(path)),
                value: Box::new(r.valued(value)),
                wanted: Box::new(r.con(wanted)),
            }
            .into(),
        ),
        Why::CallDiffers {
            call,
            place,
            differs,
            blank,
            above,
        } => {
            let at_a_pretype = differs.parts().2.is_some_and(|ty| r.is_a_pretype(ty));
            let left_out = r.leaves_out(&call, place.column as u32);
            let place = r.pat_place(place);
            let text = r.compared_of_the_text(differs, true, at, [SideIs::Found, SideIs::Expected]);
            let call = r.call(call);
            r.closed_by_its_reason(&text, |compared| {
                let finding = ns::Finding::MatchCallChangesAnArgumentThatTheRecursionKeeps {
                    of: of.clone(),
                    call: call.clone(),
                    argument: place.argument,
                    within: place.path.clone(),
                    compared,
                    blank,
                    left_out,
                    at_a_pretype,
                    by_an_outer_recursion: above,
                };
                told.error(finding.into())
                    .with_sides(Some(text.second.clone()), Some(text.first.clone()))
            })
        }
        Why::CallsEquationFails {
            call,
            position,
            type_at,
            differs,
            to_write_out,
        } => {
            let type_at = type_at.map(|place| Box::new(r.pat_place(place)));
            let text = r.compared_of_the_text(
                differs,
                type_at.is_some(),
                at,
                [SideIs::OfTheCall, SideIs::OfTheHypothesis],
            );
            let (call, to_write_out): (_, Vec<u32>) = (
                r.call(call),
                to_write_out.into_iter().map(|k| k + 1).collect(),
            );
            r.closed_by_its_reason(&text, |compared| {
                let (of, call, to_write_out) = (of.clone(), call.clone(), to_write_out.clone());
                told.error(
                    ns::Finding::MatchEquationOfACallFails {
                        of,
                        call,
                        index: position + 1,
                        type_at: type_at.clone(),
                        compared,
                        repeats_at: to_write_out,
                    }
                    .into(),
                )
            })
        }
        Why::NoRecursionVariable {
            member,
            barred,
            calls,
            called,
        } => told.error(
            nys::Finding::MatchMutualFunctionHasNoArgumentToRecurseOn {
                of,
                function: member_named(&r, member).expect("a member of the block that is refused"),
                barred: (barred.into_iter())
                    .map(|Barred { place, bar: why }| m::Barred {
                        argument: place.column as u32 + 1,
                        bar: bar(why),
                    })
                    .collect(),
                calls,
                called,
                parted: {
                    let [calls, called] = [false, true].map(|b| reached(&r, member.0 as usize, b));
                    let both = calls.iter().zip(called).filter(|(a, b)| **a && *b);
                    cut_at(&r, &calls).filter(|_| both.count() == 1)
                },
            }
            .into(),
        ),
        Why::NoChoiceServes { calls } => {
            let across = |pair: Across<K>| m::Across {
                from: pair.from.column as u32 + 1,
                from_barred: pair.from_barred.map(bar),
                to: pair.to + 1,
                to_barred: pair.to_barred.map(bar),
            };
            let calls = (calls.into_iter())
                .map(|pulls: Pulls<K>| m::Pulls {
                    parted: cut_before(&r, pulls.call.of.0 as usize, pulls.caller.0 as usize),
                    call: *r.call(pulls.call),
                    caller: member_named(&r, pulls.caller)
                        .expect("a member of the block that is refused"),
                    of_a_sibling: pulls.caller != pulls.call.of,
                    descends: pulls.descends.into_iter().map(across).collect(),
                })
                .collect();
            told.error(ns::Finding::MatchNoChoiceOfArgumentsServesTheCalls { of, calls }.into())
        }
        Why::MutualBlock {
            members,
            variables,
            which,
        } => {
            let names: Vec<NamedItem> = (members.iter())
                .filter_map(|f| member_named(&r, *f))
                .collect();
            let variables = r.entries(variables);
            // a member of the block by its number
            let named = |f: FunctionId| {
                (members.iter().position(|m| *m == f))
                    .and_then(|k| names.get(k).cloned())
                    .expect("a member of the block that is refused")
            };
            let (of, members_named) = (of.clone(), names.clone());
            // (it goes first with what it calls, or last with what calls it)
            let apart_from_the_first = |member: usize| {
                cut_before(&r, member, 0).or_else(|| {
                    let never = Vec::from_iter(reached(&r, member, true).iter().map(|it| !it));
                    cut_at(&r, &never).filter(|_| never[0])
                })
            };
            match which {
                MutualWhy::Signature => told.error(
                    nys::Finding::MatchMutualFunctionsRecurseOnUnrelatedTypes {
                        of,
                        members: members_named,
                        variables,
                        parted: r.member.and_then(apart_from_the_first),
                    }
                    .into(),
                ),
                MutualWhy::Parameters(differs, member) => {
                    let cut = apart_from_the_first(member.0 as usize);
                    let text = r.compared_of_the_text(
                        differs,
                        false,
                        at,
                        [SideIs::OfOneMember, SideIs::OfAnotherMember],
                    );
                    r.closed_by_its_reason(&text, |compared| {
                        told.error(
                            nys::Finding::MatchMutualFunctionsDifferInParameters {
                                of: of.clone(),
                                members: members_named.clone(),
                                variables: variables.clone(),
                                compared,
                                parted: cut.clone(),
                            }
                            .into(),
                        )
                    })
                }
                MutualWhy::LevelArguments => told.error(
                    nys::Finding::MatchMutualFunctionsDifferInLevelArguments {
                        of,
                        members: members_named,
                        variables,
                    }
                    .into(),
                ),
                MutualWhy::ParameterKinds {
                    position,
                    cannot_be_shared,
                } => told.error(
                    nys::Finding::MatchMutualFunctionsDifferInTheKindOfAParameter {
                        of,
                        members: members_named,
                        variables,
                        position: position + 1,
                        cannot_be_shared,
                    }
                    .into(),
                ),
                MutualWhy::Stays(entry) => {
                    let entry = Box::new(r.entry(entry));
                    told.error(
                        nys::Finding::MatchMutualFunctionHasADimensionOrAnArgumentAtAPretype {
                            of,
                            members: members_named,
                            variables,
                            entry,
                        }
                        .into(),
                    )
                }
                // (A finding that stood before this compiler, with the fields that it had.)
                MutualWhy::Universes { differs, first } => told.error(
                    tm::Finding::MutualFunctionsInDifferentUniverses {
                        function: named(differs),
                        first: Box::new(named(first)),
                        parted: apart_from_the_first(differs.0 as usize),
                    }
                    .into(),
                ),
            }
        }
        Why::ArgumentOfACallAtNoRecord { call, value, head } => {
            let (reason, asked) = r.stuck_on(head, value.ty);
            told.error(
                er::Finding::MatchArgumentOfACallIsAtNoRecordType {
                    of,
                    call: r.call(call),
                    value: Box::new(r.valued(value)),
                    head: head_kind(head),
                    reason,
                }
                .into(),
            )
            .with_related(asked)
        }
        Why::NoExpectedType => told.error(ci::Finding::MatchNoExpectedType { of }.into()),
        Why::GoalIsNoFunction { goal, head } => {
            let (reason, asked) = r.stuck_on(head, goal);
            // (what the context supplies is the report's `expected`)
            let goal = r.term(goal);
            let expected = goal.part();
            told.error(
                eft::Finding::MatchGoalIsNoFunction {
                    of,
                    goal,
                    head: head_kind(head),
                    reason,
                }
                .into(),
            )
            .with_related(asked)
            .with_sides_as_data(Some(expected), None)
        }
        Why::GoalHasNoArgument { goal, lacks } => {
            use crate::matter::clauses::BinderSort;
            use eft::NoArgumentToMatchOn as Lacks;
            let of_a_sort = |sort| {
                (
                    Lacks::OfABinderSort { sort },
                    (Reason(Vec::new()), Vec::new()),
                )
            };
            let (lacks, (reason, asked)) = match lacks {
                NoArgument::None { rest, head } => (
                    Lacks::None {
                        rest: r.term(rest),
                        head: head_kind(head),
                    },
                    r.stuck_on(head, rest),
                ),
                NoArgument::Dimension => of_a_sort(BinderSort::Interval),
                NoArgument::Cofibration => of_a_sort(BinderSort::Cofibrations),
                NoArgument::Proof => of_a_sort(BinderSort::Proofs),
                NoArgument::AtNoDataType { ty, head } => (
                    Lacks::AtNoDataType {
                        ty: r.term(ty),
                        head: head_kind(head),
                    },
                    r.stuck_on(head, ty),
                ),
            };
            let goal = r.term(goal);
            let expected = goal.part();
            told.error(
                eft::Finding::MatchGoalHasNoArgumentToMatchOn {
                    of,
                    goal,
                    lacks,
                    reason,
                }
                .into(),
            )
            .with_related(asked)
            .with_sides_as_data(Some(expected), None)
        }
        Why::HypothesisOnANestedPattern { named, pattern } => told.error(
            scope::Finding::MatchHypothesisOnANestedPattern {
                of,
                named: Box::new(r.pat_var(named, pattern)),
                pattern,
            }
            .into(),
        ),
        Why::HypothesisOfNoRecursiveField { named, field } => told.error(
            ca::Finding::MatchHypothesisOfNoRecursiveField {
                of,
                named: Box::new(r.pat_var(named, at)),
                field: Box::new(r.field_beside(field, named, at)),
            }
            .into(),
        ),
        Why::HypothesisWhereNoMotiveIsWritten { named, field } => told.error(
            ns::Finding::MatchHypothesisWhereNoMotiveIsWritten {
                of,
                named: Box::new(r.pat_var(named, at)),
                field: Box::new(r.field_beside(field, named, at)),
            }
            .into(),
        ),
        Why::HypothesisBlank {
            call,
            column,
            field,
            wanted,
        } => told.error(
            ci::Finding::MatchBlankOfAHypothesisUndecided {
                of,
                call: r.call(call),
                argument: column + 1,
                field: Box::new(r.valued(field)),
                wanted: r.term(wanted),
            }
            .into(),
        ),
        _ => unreachable!("sent elsewhere"),
    }
}
