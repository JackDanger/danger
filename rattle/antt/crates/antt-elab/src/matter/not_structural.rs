// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NotStructural`: a recursive call that antt cannot serve by an induction hypothesis. All but `RecursiveCallAtOtherLevels` are the compiler of matches' (the matches specification, 18.3).

use super::matches::{
    self, Across, Bar, Call, ClosedBy, Column, ComparedAt, Cut, Descent, Entry, EntryKind, Form,
    NotBefore, Of, Passed, PassedWhy, PatPlace, PatStep, Pulls, ReachStart, Sides, SkeletonHolds,
    Stands, TargetPlace, Valued, WrittenAs,
};
use super::reason::{Clause, Unnamed};
use super::{NamedItem, ShownTerm, Worded, Wording, matches_words};
use crate::span::Span;

const PASS_A_PART: &str = "write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call";

shaped! {
/// What is found.
pub enum Finding in NotStructural {
    /// A recursive call is left that no recursion serves: there is no argument on which the function can recurse and at which that call passes a proper part of the clause's pattern (the matches
    /// specification, 11.3, 12.6). If some call gets smaller nowhere, it is such a call, and it may stand in another clause than the case that `of` shows. In a `mutual` block: the first call
    /// that passes no proper part of any pattern of its clause (11.9.2).
    MatchNotStructural = "match-not-structural" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// it calls another function of the `mutual` block than the one in whose clause it stands
        of_a_sibling: bool,
        /// for each argument, and each field on the way, what the call does there; of a call in another clause than the case of `of`, for each argument on which that clause matches
        places: Vec<Column>,
        /// the arguments on which the recursion might have gone, each with why not
        passed: Vec<Passed>,
        /// the call passes a variable that is bound by a case of an `elim` on a variable of the clause
        bound_by_a_local_elim: bool,
        /// the call is the bare name, and the clauses take an explicit argument
        has_no_argument: bool,
        /// a path constructor in the patterns of the clause in which the call stands
        path_constructor: Option<Box<NamedItem>>,
        /// if the function that is called never calls the caller: the cut that puts it first
        parted: Option<Box<Cut>>,
    },
    /// Each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: under each choice one of them fails to pass, at the
    /// argument of the function that it calls, a proper part of the pattern at the argument of the function in whose clause it stands. As far as the text and the declarations tell, no smaller set of the block's calls has that fault (the
    /// matches specification, 11.9.2). The error's place is the first of the calls.
    MatchNoChoiceOfArgumentsServesTheCalls = "match-no-choice-of-arguments-serves-the-calls" {
        of: Box<Of>,
        /// the calls, in the order of the text, each with where it gets smaller; one alone gets smaller only at arguments on which its caller or its callee cannot recurse
        calls: Vec<Pulls>,
    },
    /// `(r → h)` names the hypothesis of a field whose type is another data type of the `mutual` block than the one for which the `elim … as` has its one motive (the matches specification, 12.4).
    MatchHypothesisWhereNoMotiveIsWritten = "match-hypothesis-where-no-motive-is-written" {
        of: Box<Of>,
        /// the name `h`
        named: Box<NamedItem>,
        /// the field `r`
        field: Box<Entry>,
    },
    /// A recursive call passes a part of the pattern that lies more than one constructor deep, and the data type supports no such recursion: it has an index or a path constructor, or stands in a
    /// `mutual` block (the matches specification, 11.4).
    MatchCallTooDeepForItsType = "match-call-too-deep-for-its-type" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// the pattern into which the call's argument goes down; at some makers the call, or the clause
        pattern: Span,
        /// how many constructors deep in the pattern the call's argument lies
        depth: u32,
        /// the data type of the argument on which the function would recurse
        data_type: Box<NamedItem>,
        /// why that type supports no recursion deeper than one constructor
        closed_by: ClosedBy,
    },
    /// A parameter of the type of the argument on which the function recurses depends on an argument that the recursion generalizes: one that the induction hypothesis binds again, so that a recursive
    /// call may pass another value for it (the matches specification, 11.5). `starts_there_for` says why the recursion generalizes from where it does.
    MatchParameterDependsOnWhatTheRecursionGeneralizes = "match-parameter-depends-on-what-the-recursion-generalizes" {
        of: Box<Of>,
        /// the argument on which the function recurses
        recursed_on: Box<Entry>,
        /// the first argument that the recursion generalizes
        generalizes_from: Box<Entry>,
        /// why it generalizes from there
        starts_there_for: Box<ReachStart>,
        /// from 1
        parameter: u32,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// Among the arguments that the recursion generalizes, those that the induction hypothesis binds again so that a recursive call may pass other values for them, is a dimension, or an argument at a
    /// pretype: neither can be bound again (the matches specification, 11.5, 14.8). `starts_there_for` says why the recursion generalizes from where it does.
    MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype = "match-recursion-generalizes-a-dimension-or-an-argument-at-a-pretype" {
        of: Box<Of>,
        /// why it generalizes from there
        starts_there_for: Box<ReachStart>,
        /// the argument on which the function recurses
        recursed_on: Box<Entry>,
        /// the first argument that the recursion generalizes
        generalizes_from: Box<Entry>,
        /// the dimension, or the argument at a pretype
        entry: Box<Entry>,
    },
    /// An index of the type of the argument on which the function recurses holds, beneath constructors and records, something that is neither a variable nor free of the function's arguments, or a
    /// variable at a pretype (the matches specification, 11.5).
    MatchIndexOfTheRecursionIsNeitherFixedNorAVariable = "match-index-of-the-recursion-is-neither-fixed-nor-a-variable" {
        of: Box<Of>,
        /// the argument on which the function recurses
        recursed_on: Box<Entry>,
        /// which index, and the way down in it
        place: Box<TargetPlace>,
        /// what stands there, with its type
        holds: Box<Valued>,
        /// Where that is a variable that stands at a cubical subtype of the index's type: the subtype. It is a pretype, so the recursion cannot bind the variable again.
        a_variable_at: Option<Box<ShownTerm>>,
    },
    /// On the way down to the part of the pattern that a recursive call passes, the pattern has a constructor where the call's own argument has another value (the matches specification, 11.8).
    MatchCallLacksTheConstructorOfThePattern = "match-call-lacks-the-constructor-of-the-pattern" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// the place in the patterns: the argument, and the way down so far
        place: Box<PatPlace>,
        /// what the call has there, with its type
        value: Box<Valued>,
        /// the constructor that the pattern has there
        wanted: Box<NamedItem>,
    },
    /// A recursive call passes, at an argument that stands before all that the recursion generalizes, something other than the clause has there (the matches specification, 11.8).
    MatchCallChangesAnArgumentThatTheRecursionKeeps = "match-call-changes-an-argument-that-the-recursion-keeps" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// which argument, from 1, the implicit ones counted
        argument: u32,
        /// the way down from that argument to a blank inside it; empty: the argument itself
        within: Vec<PatStep>,
        /// what the call passes, and what the clause has there
        compared: Box<ComparedAt>,
        /// the call writes a blank there, or leaves an implicit argument out
        blank: bool,
        /// the call writes nothing there
        left_out: bool,
        /// the argument's type is a pretype, so no order of the arguments lets a call change it
        at_a_pretype: bool,
        /// the call belongs to a recursion inside another one, and it is the outer one that keeps the argument, or a part of it
        by_an_outer_recursion: bool,
    },
    /// A recursive call in a tactic's list leaves an argument for the tactic to find, and the recursion keeps that argument as the clause has it (the matches specification, 11.2a).
    MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps = "match-call-leaves-to-a-tactic-an-argument-that-the-recursion-keeps" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// which argument, from 1, the implicit ones counted
        argument: u32,
    },
    /// A recursive call is made at other indices than the part of the pattern that it passes has: an equation between the two, which the induction hypothesis asks for, does not hold by `refl` at the
    /// call (the matches specification, 11.8, 12.4).
    MatchEquationOfACallFails = "match-equation-of-a-call-fails" {
        of: Box<Of>,
        /// the recursive call
        call: Box<Call>,
        /// from 1
        index: u32,
        /// Where it is no index that differs, but the type of what the call passes at this place. Then `compared` holds that type and the one that the induction hypothesis wants, and `index` says nothing.
        type_at: Option<Box<PatPlace>>,
        /// the index at the call, and that of the part of the pattern that the call passes
        compared: Box<ComparedAt>,
        /// the arguments, from 1, at which the call repeats the pattern
        repeats_at: Vec<u32>,
    },
    /// A recursive call writes level arguments other than the function's own level parameters, in their order. The error's place is the function's name with those arguments.
    RecursiveCallAtOtherLevels = "recursive-call-at-other-levels" {
        /// the function, as the call writes it
        function: NamedItem,
    },
}
}

/// A call of another function of the block, which never calls back.
fn need_not_be_in_the_block(to: &mut Wording, call: &Call, caller: &NamedItem, cut: &Cut) {
    let Some(callee) = &call.callee else {
        return;
    };
    to.words("`")
        .name(callee)
        .words("` never calls `")
        .name(caller)
        .words("`, directly or through another function, so the two need not share a `mutual` block. Inside one the call `")
        .quoted(&call.written)
        .words("` counts as recursive, and it does not get smaller as the block's recursion needs")
        .advice();
    matches_words::cut_the_block(to, cut, true);
}

impl Worded for Finding {
    /// Which call, or which argument of the recursion, and what stands against it. What to write or to declare elsewhere is the advice.
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::MatchNotStructural {
                of,
                call,
                of_a_sibling,
                places: columns,
                passed,
                bound_by_a_local_elim,
                has_no_argument,
                path_constructor,
                parted,
            } => {
                if let (Some(cut), Some(caller)) = (parted, &of.label.head) {
                    return need_not_be_in_the_block(to, call, caller, cut);
                }
                if let (true, Some(callee)) = (*has_no_argument, &call.callee) {
                    to.words("the call `")
                        .quoted(&call.written)
                        .words("` is not structural: the name stands here with no argument, so nothing gets smaller")
                        .advice()
                        .words("write `")
                        .name(callee)
                        .words("` with its arguments, in parentheses if the call is itself an argument: `(")
                        .name(callee)
                        .words(" …)`");
                    return;
                }
                // (`double = elim [ zero ↦ zero | suc n ↦ suc (suc (double n)) ]`: the clause has no pattern at all, so none can get smaller. The data does not say whether an `elim` stands in the body:
                // `f = λ n. f n` has no pattern either. So nothing is said of one but under an "if".)
                let no_pattern = of.label.arguments == 0 && matches!(of.written_as, Form::Clauses);
                // A place at which the call's text IS a proper part of the pattern, and where the index equations have decided what stands: `g n w (mk (cons x xs)) = g _ xs (mk xs)` at `S n w`,
                // `mk : (v : Vec n) → S n v`. The field is one with argument 2, so the pattern on it is a match on that argument, where the clause writes a variable (the matches specification,
                // 21.2.68). With it: the other arguments that the match has taken apart.
                let decided = columns.iter().find(|c| {
                    matches!(c.does, Descent::Descends)
                        && matches!(
                            of.label.at(&c.place).map(|place| &place.holds),
                            Some(SkeletonHolds::Decided { .. })
                        )
                });
                let elsewhere = |decided: &Column| -> Vec<u32> {
                    (of.label.columns_places().into_iter().zip(1..))
                        .filter(|(place, k)| {
                            *k != decided.place.argument
                                && matches!(place.holds, SkeletonHolds::Con { .. })
                        })
                        .map(|(_, k)| k)
                        .collect()
                };
                let smaller: Vec<&Column> = (columns.iter())
                    .filter(|c| matches!(c.does, Descent::Descends))
                    .collect();
                let at = |to: &mut Wording, c: &Column| {
                    matches_words::the_place(to, c.place.argument, &c.place.path)
                };
                to.words("the call `").quoted(&call.written);
                if let Some(decided) = decided {
                    to.words("` is not structural. What it passes at ");
                    matches_words::the_place(to, decided.place.argument, &decided.place.path);
                    to.words(" is a proper part of the pattern there; but the index equations decide what stands there, so that pattern is a match on another argument");
                    if let [one] = elsewhere(decided)[..] {
                        to.words(", argument ").number(u64::from(one));
                    }
                    to.words(", at which the clause writes no such pattern");
                } else if !smaller.is_empty() {
                    to.words("` gets smaller, but at no place where the recursion can go: ")
                        .list(&smaller, "; ", |to, c| {
                            to.words("at ");
                            at(to, c);
                            match &c.barred_by {
                                Some(other) => to
                                    .words(" the call `")
                                    .quoted(&other.written)
                                    .words("` neither gets smaller nor passes its clause's pattern again"),
                                None => to.words(" antt found no recursion that serves every call"),
                            };
                        });
                } else if no_pattern {
                    to.words("` is not structural: the function's clause writes no pattern, so no argument of the call is a part of one");
                } else if *of_a_sibling {
                    // (The arguments are another function's: each is held to every pattern of the clause, 11.9.1.)
                    to.words("` is not structural: nothing that it passes is a proper part of a pattern of the clause in which it stands");
                } else {
                    to.words("` is not structural: at no argument is what it passes a proper part of that argument's own pattern");
                }
                if no_pattern || !smaller.is_empty() {
                } else if *bound_by_a_local_elim {
                    to.words(". It passes a variable that a case of an `elim` binds, and only the clause's own patterns count");
                } else if *of_a_sibling {
                    to.words(
                        " (antt reads the text of the call against the patterns, and no value)",
                    );
                } else {
                    to.words(" (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again)");
                }
                for Passed { candidate, why } in passed {
                    to.words("; ").clause(candidate);
                    match why {
                        PassedWhy::NoHeadForm => {
                            to.words(" is passed over, since its type does not compute to a data type there");
                        }
                        PassedWhy::NoBelow { closed_by } => {
                            to.words(" is passed over, since another argument is split first and its type ")
                                .clause(closed_by);
                        }
                    }
                }
                // The implicit arguments at which the clause has a constructor's pattern and the call has that pattern again: left out at the call, such an argument is a blank, which "counts as the
                // pattern again" (11.2; the matches specification, 21.2.6). What to write is then the argument itself.
                let again = |k: usize| {
                    columns.iter().any(|c| {
                        c.place.argument as usize == k + 1
                            && c.place.path.is_empty()
                            && matches!(c.does, Descent::Repeats)
                    })
                };
                let left_out: Vec<&NamedItem> = (of.label.columns_places().into_iter().enumerate())
                    .filter(|(k, place)| {
                        matches!(place.holds, SkeletonHolds::Con { .. }) && again(*k)
                    })
                    .filter_map(|(_, place)| place.implicit.as_ref())
                    .collect();
                to.advice();
                if let Some(decided) = decided {
                    to.words("write the pattern that stands at ");
                    matches_words::the_place(to, decided.place.argument, &decided.place.path);
                    match elsewhere(decided)[..] {
                        [one] => to
                            .words(" at argument ")
                            .number(u64::from(one))
                            .words(" as well"),
                        _ => {
                            to.words(" at the argument that the equations make it one with as well")
                        }
                    };
                } else if let Some((c, other)) =
                    (smaller.iter()).find_map(|c| Some((c, c.barred_by.as_ref()?)))
                {
                    to.words("change the call `")
                        .quoted(&other.written)
                        .words("` so that at ");
                    at(to, c);
                    to.words(" it passes a proper part of its clause's pattern, or that pattern again; if it gets smaller only at a field inside the pattern, recurse in a function that takes the field as an argument of its own");
                } else if let Some(c) = smaller.first() {
                    to.words("make every recursive call pass, at ");
                    at(to, c);
                    to.words(", a proper part of its clause's pattern, or that pattern again");
                } else if let (Some(callee), false, false) =
                    (&call.callee, left_out.is_empty(), bound_by_a_local_elim)
                {
                    to.words("write the implicit argument that gets smaller at the call, set to a part of its pattern: ")
                        .list(&left_out, ", or ", |to, binder| {
                            to.words("`").name(callee).words(" ").braced_given(binder).words("`");
                        });
                } else if no_pattern {
                    to.words("write the function by clauses that match on the argument that gets smaller; or, if its body is an `elim [ … ]`, name the hypothesis in the case, `(r → h)`, and write `h` for the call");
                } else if let (true, Some(callee)) = (*of_a_sibling, &call.callee) {
                    if *bound_by_a_local_elim {
                        to.words("write the match by clauses, and ");
                    }
                    to.words("pass `")
                        .name(callee)
                        .words("`, at an argument on which it matches, a variable that a pattern of the clause binds at a recursive field");
                } else if *bound_by_a_local_elim {
                    // (Not `(r → h)`: that is the `elim`'s own recursion. It is admitted, and computes another function.)
                    to.words("write a clause for each case of the `elim`, with the case's pattern in place of the variable that the `elim` matches on: `f (suc n) = elim n [ … | suc m ↦ f m ]` becomes `f (suc (suc m)) = f m`");
                } else if let Some(path) = path_constructor {
                    to.words("if the call passes an end of `")
                        .name(path)
                        .words("`, or a part of one, write the call's value in its place (define it above if it is long): an end is no part of the pattern. Else ")
                        .words(PASS_A_PART);
                } else {
                    to.words(PASS_A_PART);
                }
            }
            Finding::MatchNoChoiceOfArgumentsServesTheCalls { calls, .. } => {
                if let Some((it, cut)) = calls.iter().find_map(|it| Some((it, it.parted.as_ref()?)))
                {
                    return need_not_be_in_the_block(to, &it.call, &it.caller, cut);
                }
                // "at argument 1 of `g`", of the function that is called
                let at_the_callees = |to: &mut Wording, call: &Pulls, argument: u32| {
                    to.words("at argument ").number(u64::from(argument));
                    if let Some(callee) = &call.call.callee {
                        to.words(" of `").name(callee).words("`");
                    }
                };
                if let [alone] = &calls[..] {
                    to.words("the call `")
                        .quoted(&alone.call.written)
                        .words("` is not structural: it gets smaller only where the recursion cannot go. ")
                        .list(&alone.descends, ". ", |to, pair| {
                            to.words("What it passes ");
                            at_the_callees(to, alone, pair.to);
                            to.words(" is a proper part of the pattern ");
                            match alone.of_a_sibling {
                                true => to
                                    .words("at argument ")
                                    .number(u64::from(pair.from))
                                    .words(" of `")
                                    .name(&alone.caller)
                                    .words("`"),
                                false => to.words("there"),
                            };
                            to.words(", but ");
                            match the_barred_side(alone, pair) {
                                Some((function, argument, bar)) => {
                                    matches_words::cannot_recurse_on(to, function, argument, bar);
                                }
                                None => {
                                    to.words("the recursion cannot go there");
                                }
                            }
                        })
                        .advice();
                    let mut sides = alone.descends.iter();
                    match sides.find_map(|pair| the_barred_side(alone, pair)) {
                        Some((function, argument, bar)) => {
                            matches_words::so_that_it_can_recurse_on(to, function, argument, bar);
                            if matches!(bar, Bar::NoConstructor) {
                                to.words(
                                    ", or pass the part of the pattern at an argument on which `",
                                )
                                .name(function)
                                .words("` matches");
                            }
                        }
                        None => {
                            to.words("pass a proper part of a pattern at an argument on which the function that is called matches");
                        }
                    }
                } else {
                    let free =
                        |pair: &&Across| pair.from_barred.is_none() && pair.to_barred.is_none();
                    to.words("each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: ")
                        .list(calls, "; ", |to, call| {
                            let pairs: Vec<&Across> = call.descends.iter().filter(free).collect();
                            to.words("`").quoted(&call.call.written).words("`");
                            if pairs.is_empty() {
                                to.words(" gets smaller at no argument on which `")
                                    .name(&call.caller)
                                    .words("` can recurse");
                            } else if call.of_a_sibling {
                                to.words(" passes, ").list(&pairs, ", or ", |to, pair| {
                                    at_the_callees(to, call, pair.to);
                                    to.words(", a proper part of the pattern at argument ")
                                        .number(u64::from(pair.from))
                                        .words(" of `")
                                        .name(&call.caller)
                                        .words("`");
                                });
                            } else {
                                to.words(" gets smaller at argument ")
                                    .list(&pairs, " or ", |to, pair| {
                                        to.number(u64::from(pair.from));
                                    })
                                    .words(" of `")
                                    .name(&call.caller)
                                    .words("`");
                            }
                        })
                        .advice()
                        .words("change one of the calls `")
                        .list(calls, "`, `", |to, call| {
                            to.quoted(&call.call.written);
                        })
                        .words("`, or the patterns of its clause, so that all of them get smaller along one argument of each function");
                }
            }
            Finding::MatchHypothesisWhereNoMotiveIsWritten { named, field, .. } => {
                to.words("`")
                    .name(named)
                    .words("` names the induction hypothesis of ")
                    .clause(&**field)
                    .words(", a field of another type of the `mutual` block that is matched on here. Nothing is computed at that type here: no motive is written for it, so its motive is the constant `Unit`, and there is no hypothesis to use")
                    .advice()
                    .words("write the recursion into the other type as another function of a `mutual` block, or give a motive for each type of the block and a case for each constructor of each: `elim e as P Q [ … ]`");
            }
            Finding::MatchCallTooDeepForItsType {
                call,
                depth,
                data_type,
                closed_by,
                ..
            } => {
                to.words("the call `")
                    .quoted(&call.written)
                    .words("` descends ")
                    .number(u64::from(*depth))
                    .words(" constructors deep, which `")
                    .name(data_type)
                    .words("` does not support, because the type ")
                    .clause(closed_by)
                    .advice()
                    .words("recurse one constructor at a time, through a helper function");
                if let (ClosedBy::Mutual, Some(callee)) = (closed_by, &call.callee) {
                    to.words(" that does the inner match and stands in a `mutual` block with `")
                        .name(callee)
                        .words("` (a `where` function cannot call it)");
                }
            }
            Finding::MatchParameterDependsOnWhatTheRecursionGeneralizes {
                of,
                recursed_on,
                generalizes_from,
                starts_there_for,
                parameter,
                not_before,
                ..
            } => {
                to.words("the recursion on ")
                    .clause(&**recursed_on)
                    .words(" must generalize every argument from ")
                    .clause(&**generalizes_from)
                    .words(" on");
                matches_words::why_the_reach_starts_there(to, of, starts_there_for);
                to.words(", and parameter ")
                    .number(u64::from(*parameter))
                    .words(" of its type depends on ");
                matches::hangs_on(to, not_before);
                if matches_words::write_the_variable_itself(to, starts_there_for, generalizes_from)
                {
                    return;
                }
                // (what the parameter hangs on can be declared earlier, unless it is the very entry at which the reach starts)
                match not_before.first() {
                    Some(first) if first.name != generalizes_from.name => {
                        to.advice()
                            .words("declare ")
                            .clause(first)
                            .words(" before ")
                            .clause(&**generalizes_from);
                    }
                    Some(_) => match &**starts_there_for {
                        ReachStart::Index { .. } => {
                            to.advice();
                            matches_words::the_index_as_a_variable(to);
                            to.words(" after ").clause(&**recursed_on);
                        }
                        ReachStart::Call { call, .. } => {
                            to.advice()
                                .words("pass ")
                                .clause(&**generalizes_from)
                                .words(" unchanged at the call `")
                                .quoted(&call.written)
                                .words("`: a recursion cannot change a parameter of the type that it goes by");
                        }
                        ReachStart::Block => {
                            to.advice()
                                .words("declare ")
                                .clause(&**generalizes_from)
                                .words(" as a module's parameter, or take the function out of the block");
                        }
                    },
                    None => {
                        to.advice()
                            .words("declare what the parameter depends on before ")
                            .clause(&**generalizes_from);
                    }
                }
            }
            Finding::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype {
                of,
                starts_there_for,
                recursed_on,
                generalizes_from,
                entry,
                ..
            } => {
                to.words("the recursion on ")
                    .clause(&**recursed_on)
                    .words(" must generalize every argument from ")
                    .clause(&**generalizes_from)
                    .words(" on");
                matches_words::why_the_reach_starts_there(to, of, starts_there_for);
                to.words(", and ").clause(&**entry).words(
                    " among them cannot be bound again (it stands at a pretype, or is a dimension that has a face or stands before such an argument)",
                );
                if matches_words::write_the_variable_itself(to, starts_there_for, generalizes_from)
                {
                    return;
                }
                // (a block generalizes all that it does not share, wherever it is declared)
                if matches!(**starts_there_for, ReachStart::Block) {
                    // (all at once: with the one alone moved, the next such argument draws the same refusal)
                    to.advice().words("declare ").clause(&**entry).words(
                        " as a module's parameter, and with it every other argument that is a dimension or stands at a pretype: `mod _ (…) where` around the `mutual` block",
                    );
                    return;
                }
                if let (ReachStart::Call { call, .. }, EntryKind::Variable, true) = (
                    &**starts_there_for,
                    &entry.kind,
                    entry.name == generalizes_from.name,
                ) {
                    to.advice();
                    if !(entry.stands.as_ref()).is_none_or(|stands| stands.named_in_the_text) {
                        to.words("name ")
                            .clause(&**entry)
                            .words(" on the left, and ");
                    }
                    to.words("in the call `")
                        .quoted(&call.written)
                        .words("` pass ")
                        .clause(&**entry)
                        .words(" itself: no order of the arguments lets a call change it");
                    return;
                }
                to.advice()
                    .words("declare ")
                    .clause(&**entry)
                    .words(" after ")
                    .clause(&**recursed_on);
                if entry.name != generalizes_from.name {
                    to.words(", or before ").clause(&**generalizes_from);
                }
                // (all at once: with the one alone moved, the next such argument that the recursion generalizes draws the same refusal)
                to.words("; and so every other argument among them that is a dimension or stands at a pretype");
            }
            Finding::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable {
                recursed_on,
                place,
                holds: leaf,
                a_variable_at,
                ..
            } => {
                // (a field that no clause names, as inside what a `pattern abbrev` stands for: its type is the constructor's, and no text can change it)
                let unnamed = |stands: &&Stands| !stands.whole && !stands.named_in_the_text;
                if let (Some(stands), None) =
                    (recursed_on.stands.as_ref().filter(unnamed), a_variable_at)
                {
                    to.words("this call is not structural: it gets smaller only at a field inside the pattern of argument ")
                        .number(u64::from(stands.argument))
                        .words(", on which antt cannot recurse, since index ")
                        .number(u64::from(place.index))
                        .words(" of that field's type is neither a variable nor free of the function's arguments")
                        .advice()
                        .words(PASS_A_PART);
                    return;
                }
                to.words("antt cannot recurse on ")
                    .clause(&**recursed_on)
                    .words(": index ")
                    .number(u64::from(place.index))
                    .words(" of its type holds `")
                    .term(&leaf.value);
                if let Some(subtype) = a_variable_at {
                    to.words("`, a variable at the pretype `")
                        .term(subtype)
                        .words("`: a recursion binds the variables in its argument's indices again, and one at a pretype cannot be bound again")
                        .advice()
                        .words("declare `")
                        .term(&leaf.value)
                        .words("` as a module's parameter, with whatever its type names, if every call passes it on as it is; else give it the type `")
                        .term(&leaf.ty)
                        .words("`");
                    return;
                }
                to.words("`, which is neither a variable nor free of the function's arguments")
                    .advice()
                    .words("put a new variable `v` at index ")
                    .number(u64::from(place.index))
                    .words(" of the type of ")
                    .clause(&**recursed_on)
                    .words(", and take the equation `Id _ v (")
                    .term(&leaf.value)
                    .words(")` as a further argument after ")
                    .clause(&**recursed_on);
            }
            Finding::MatchCallLacksTheConstructorOfThePattern {
                of,
                call,
                place,
                value,
                wanted,
                ..
            } => {
                to.words("in the call `").quoted(&call.written).words("`, ");
                matches_words::argument(to, of, call, place.argument);
                to.words(" is `")
                    .term(&value.value)
                    .words("`, where the pattern has the constructor `")
                    .name(wanted)
                    .words("`")
                    // (which of the two helps hangs on what the call is for, which antt does not know)
                    .advice_that_may_not_bear()
                    .words("pass a value that begins with `")
                    .name(wanted)
                    .words("` at ");
                matches_words::argument(to, of, call, place.argument);
                to.words(", or declare the argument on which the function recurses before it");
            }
            Finding::MatchCallChangesAnArgumentThatTheRecursionKeeps {
                of,
                call,
                argument: column,
                within,
                compared,
                blank,
                left_out,
                at_a_pretype,
                by_an_outer_recursion,
            } => {
                to.words("the call `").quoted(&call.written);
                if *by_an_outer_recursion {
                    to.words("` belongs to a recursion inside another one, and changes what the outer one holds fixed in ");
                    matches_words::argument(to, of, call, *column);
                    to.words(": it passes ")
                        .clause(&**compared)
                        .clause(&compared.reason)
                        .advice()
                        .words("move the inner recursion into a function of its own, or write out each blank in ");
                    matches_words::argument(to, of, call, *column);
                    to.words(" at the call `").quoted(&call.written).words("`");
                    return;
                }
                if let Some(last) = within.last() {
                    to.words("` leaves ");
                    matches_words::the_place(to, *column, within);
                    to.words(
                        " unwritten, which counts as passing it on unchanged, and changes it: it passes ",
                    )
                    .clause(&**compared)
                    .clause(&compared.reason)
                    .advice()
                    .words("write ");
                    matches_words::the_place(to, *column, within);
                    to.words(" out at the call");
                    if let (
                        PatStep::Con {
                            written: WrittenAs::Named { name },
                            ..
                        },
                        Sides::Demanded { actual, .. },
                    ) = (last, &compared.sides)
                    {
                        to.words(", as `").braced_given_as(name, actual).words("`");
                    }
                    to.words(
                        "; if that is refused too, declare the argument that gets smaller first",
                    );
                    return;
                }
                if *at_a_pretype && (*blank || *left_out) {
                    to.words("` leaves out ");
                    matches_words::argument(to, of, call, *column);
                    to.words(", which no recursion generalizes, since its type is a pretype")
                        .advice()
                        .words("write ");
                    matches_words::argument(to, of, call, *column);
                    to.words(" out at the call, as the clause has it (a `_` on the left needs a name first)");
                    return;
                }
                to.words("` changes ");
                matches_words::argument(to, of, call, *column);
                if *at_a_pretype {
                    to.words(
                        ", which no recursion generalizes, since its type is a pretype: it passes ",
                    )
                    .clause(&**compared)
                    .clause(&compared.reason)
                    .advice()
                    .words("pass ");
                    matches_words::argument(to, of, call, *column);
                    to.words(" on as the clause has it");
                    return;
                }
                to.words(", which stands before all that the recursion generalizes: it passes ")
                    .clause(&**compared);
                if *blank {
                    to.words("; the call leaves that argument unwritten");
                }
                to.clause(&compared.reason).advice();
                if *blank {
                    // What is to be written names variables that the clause does not bind: the label shows where each can be bound, be it at a constructor's implicit field.
                    let unbound: Vec<&NamedItem> = (compared.reason.0.iter())
                        .filter_map(|clause| match clause {
                            Clause::NotInScope { variables } => Some(variables),
                            _ => None,
                        })
                        .flatten()
                        .filter_map(|one| match one {
                            Unnamed::Variable { shown_as } | Unnamed::Dimension { shown_as } => {
                                Some(shown_as)
                            }
                            _ => None,
                        })
                        .collect();
                    let shown = |x: &&NamedItem| {
                        (of.label.places.iter()).any(|place| matches!(&place.holds, SkeletonHolds::Variable { name: Some(y) } if y.spelled() == x.spelled()))
                    };
                    let to_bind = !unbound.is_empty() && unbound.iter().all(shown);
                    if to_bind {
                        to.words("bind ")
                            .list(&unbound, ", ", |to, x| {
                                to.words("`").name(x).words("`");
                            })
                            .words(" on the left, as in `")
                            .clause(&of.label)
                            .words("`, and ");
                    }
                    to.words("write ");
                    matches_words::argument(to, of, call, *column);
                    to.words(" out at the call `")
                        .quoted(&call.written)
                        .words("`");
                    let binder = of.label.argument(*column).and_then(|p| p.implicit.as_ref());
                    if let (true, Sides::Demanded { actual, .. }) = (to_bind, &compared.sides) {
                        to.words(", as `");
                        match binder {
                            Some(binder) => to.braced_given_as(binder, actual),
                            None => to.term(actual),
                        };
                        to.words("`");
                    }
                    to.words(", or declare it after the first argument that the calls change");
                } else {
                    to.words("declare ");
                    matches_words::argument(to, of, call, *column);
                    to.words(" after the first argument that the calls change");
                }
                // (a dimension stays where such an argument follows it: the matches specification, 15.3)
                if compared.ty.is_none() {
                    to.words(", and after each argument whose type is a pretype (a cofibration, a cubical subtype); if such a type names it, pass it on as the clause has it instead");
                }
            }
            Finding::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps {
                of,
                call,
                argument,
            } => {
                to.words("the call `")
                    .quoted(&call.written)
                    .words("` leaves ");
                matches_words::argument(to, of, call, *argument);
                to.words(" for the tactic to find, but the induction hypothesis holds only at the value that this clause has there")
                    .advice()
                    .words("write ");
                matches_words::argument(to, of, call, *argument);
                to.words(" out at the call `")
                    .quoted(&call.written)
                    .words("`, or declare it after the argument that gets smaller");
            }
            Finding::RecursiveCallAtOtherLevels { function } => {
                to.words("this call of `")
                    .name(function)
                    .words("` gives level arguments other than `")
                    .name(function)
                    .words("`'s own level parameters; an induction hypothesis is not level-polymorphic, so a structural call is at the declaration's own levels");
            }
            Finding::MatchEquationOfACallFails {
                of,
                call,
                index,
                type_at,
                compared,
                repeats_at,
            } => {
                if let Some(place) = type_at {
                    to.words("the call `")
                        .quoted(&call.written)
                        .words("` does not fit the induction hypothesis: what it passes at ");
                    matches_words::the_place(to, place.argument, &place.path);
                    to.words(" has the type ")
                        .clause(&**compared)
                        .words(", since the call changes something that the recursion keeps as in the clause's pattern")
                        .clause(&compared.reason)
                        .advice()
                        .words("declare the argument that gets smaller before those that the call `")
                        .quoted(&call.written)
                        .words("` changes");
                    return;
                }
                // (in an `elim` expression the call is the name `(r → h)` itself, which is served whether the body uses it or not: 12.4)
                let a_name = matches!(of.written_as, Form::LocalElim);
                if a_name {
                    to.words("`")
                        .quoted(&call.written)
                        .words("` names a hypothesis that cannot be had: its field's type is no instance of the type that is matched on: index ");
                } else {
                    to.words("the call `")
                        .quoted(&call.written)
                        .words("` does not fit the induction hypothesis: its index ");
                }
                to.number(u64::from(*index))
                    .words(" gives ")
                    .clause(&**compared)
                    .clause(&compared.reason);
                if !repeats_at.is_empty() {
                    to.advice()
                        .words(if repeats_at.len() == 1 {
                            "write out argument "
                        } else {
                            "write out arguments "
                        })
                        .list(repeats_at, ", ", |to, k| {
                            to.number(u64::from(*k));
                        })
                        .words(" at the call `")
                        .quoted(&call.written)
                        .words("`");
                } else if a_name {
                    to.advice().words("write the field's pattern alone, or match at a type whose index is a variable, or write the motive: `elim e as (λ k x. …) [ … ]`");
                }
            }
        }
    }
}

/// For a pair of arguments between which a call gets smaller, the side on which the recursion cannot go, as the function, the argument's position, and the bar that forbids it.
/// The caller's side is checked first, then the callee's; `None` when neither side is barred (or the callee is unknown). A call reported on its own has a bar at every pair, or it would be accepted.
fn the_barred_side<'a>(call: &'a Pulls, pair: &'a Across) -> Option<(&'a NamedItem, u32, &'a Bar)> {
    match (&pair.from_barred, &pair.to_barred, &call.call.callee) {
        (Some(bar), ..) => Some((&call.caller, pair.from, bar)),
        (None, Some(bar), Some(callee)) => Some((callee, pair.to, bar)),
        _ => None,
    }
}

impl Finding {
    /// Of which match it is a refusal ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchNotStructural { of, .. }
            | Finding::MatchNoChoiceOfArgumentsServesTheCalls { of, .. }
            | Finding::MatchHypothesisWhereNoMotiveIsWritten { of, .. }
            | Finding::MatchCallTooDeepForItsType { of, .. }
            | Finding::MatchParameterDependsOnWhatTheRecursionGeneralizes { of, .. }
            | Finding::MatchRecursionGeneralizesADimensionOrAnArgumentAtAPretype { of, .. }
            | Finding::MatchIndexOfTheRecursionIsNeitherFixedNorAVariable { of, .. }
            | Finding::MatchCallLacksTheConstructorOfThePattern { of, .. }
            | Finding::MatchCallChangesAnArgumentThatTheRecursionKeeps { of, .. }
            | Finding::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps { of, .. }
            | Finding::MatchEquationOfACallFails { of, .. } => Some(of),
            Finding::RecursiveCallAtOtherLevels { .. } => None,
        }
    }
}
