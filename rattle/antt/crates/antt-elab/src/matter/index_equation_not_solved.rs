// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `IndexEquationNotSolved`: a match at an indexed family leaves an equation between indices that no step takes. (So far: what the compiler of matches finds; the matches specification, 18.3.)

use super::matches::{
    self, Arose, CubeOrigin, Entry, Equation, Form, FreePart, HeadKind, MayComputeBy, Near,
    NotBefore, Of, Side, SkeletonHolds, SkeletonPlace, SolvedWhole, ValueKind,
};
use super::reason::{Clause, Reason, Remedy};
use super::{NamedItem, Worded, Wording, matches_words};

shaped! {
/// What is found.
pub enum Finding in IndexEquationNotSolved {
    /// An argument whose type is a pretype has a type that depends on what is matched on, taken apart or recursed on. A match binds again whatever depends on what it takes apart, and nothing at a
    /// pretype can be bound again (the matches specification, 15.2; asked at 5.1, 8.1, 11.5, 14.6).
    MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn = "match-argument-at-a-pretype-depends-on-what-is-matched-on" {
        of: Box<Of>,
        /// the argument at a pretype
        entry: Box<Entry>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// Solving an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would change the type of an argument at a
    /// pretype, which cannot be bound again (the matches specification, 15.2).
    MatchEquationChangesTheTypeOfAnArgumentAtAPretype = "match-equation-changes-the-type-of-an-argument-at-a-pretype" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the argument at a pretype
        entry: Box<Entry>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
        /// the equation stands at a record type with a field, where a variable is solved whole
        at_a_record_type: bool,
    },
    /// The two sides of an index equation are one variable, or one component of one: the equation says nothing, and antt does not delete it, which would be axiom K (the matches specification,
    /// 7.10). (Where no step at all takes the equation, the same is told under `match-no-step-solves-the-equation`, by its field `near`: it is known only in the second run there.)
    MatchEquationSidesAreTheSame = "match-equation-sides-are-the-same" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would solve a field of the constructor by its
    /// other side, and that side, or the equation's type, depends on what has come to stand after the field (the matches specification, 7.5).
    MatchEquationSolvesAFieldByWhatStandsAfterIt = "match-equation-solves-a-field-by-what-stands-after-it" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
        /// The variables at record types that earlier equations of this case have solved whole, in that order. A whole solution leaves the constructor's fields where they stand; with the parts of
        /// such a variable as arguments, or a tuple or a record's pattern for it, the equations go by fields.
        solved_whole: Vec<SolvedWhole>,
    },
    /// Solving an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) for a variable would leave an argument
    /// where it stands whose type depends on that variable, or on what stands after it (the matches specification, 6.3; asked at 7.5 and 7.6).
    MatchSolvingAnEquationLeavesBehindWhatDependsOnIt = "match-solving-an-equation-leaves-behind-what-depends-on-it" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the argument that would be left where it stands
        entry: Box<Entry>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would solve, or take apart, a variable that
    /// stands before a dimension with faces, from behind that dimension: the values on the faces are stated over the variable (the matches specification, 14.4; asked at 7.5, 7.6, 8.2).
    MatchEquationSolvesAcrossADimensionWithFaces = "match-equation-solves-across-a-dimension-with-faces" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what brought the dimension in
        cube: CubeOrigin,
        /// what could be moved: the indexed argument first
        movable: Vec<Entry>,
        /// the equation stands at a record type with a field, where a variable is solved whole
        at_a_record_type: bool,
    },
    /// The type at which an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) stands depends on the variable
    /// that the equation would solve, or on what stands after it (the matches specification, 7.6).
    MatchTypeOfAnEquationDependsOnWhatItSolves = "match-type-of-an-equation-depends-on-what-it-solves" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) would solve a variable by its other side, and
    /// that side depends on the variable itself, or on what is bound after it (the matches specification, 7.6).
    MatchEquationSolvesAVariableByWhatStandsAfterIt = "match-equation-solves-a-variable-by-what-stands-after-it" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// what was asked, and the no: on what it depends, and what that stands after
        not_before: Box<NotBefore>,
        /// The implicit arguments that the equations have taken apart and no clause binds, by the signature's names. What is shown names them, and `of` has them bound.
        passed_over: Vec<NamedItem>,
    },
    /// An index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched on) stands at a record type, and one of its sides is no
    /// variable of the match, while antt cannot tell that it never becomes one, or a component of one: at other values of the variables from outside the match, where a sealed definition is unfolded,
    /// or once a hole is filled. There antt would solve that variable whole, so it can neither take the equation apart here nor solve it (the matches specification, 7.2b). It is a thing that antt
    /// cannot rule out, and no claim that it happens: of `gs p.1`, `gs` bound outside, no value of `gs` makes `p`.
    MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable = "match-side-of-an-equation-at-a-record-type-may-become-a-variable" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the side of which antt cannot tell; if it cannot tell of either, the constructor's
        side: Side,
        /// a variable of the match that nothing in the side rules out; if there are several, the first
        could_be: Box<Entry>,
        /// the first part of that side that may compute further; none if every part is a component of `could_be` already
        part: Option<Box<FreePart>>,
        /// Where that part is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty.
        reason: Reason,
    },
    /// antt has no step that solves, takes apart or refutes an index equation (in a constructor's case: between an index of the constructor's declared type and that index of the type that is matched
    /// on) as it stands (the matches specification, 7.1 to 7.7). `near` says what is nearly so.
    MatchNoStepSolvesTheEquation = "match-no-step-solves-the-equation" {
        of: Box<Of>,
        /// the index equation
        equation: Box<Equation>,
        /// the constructor in whose case the equation arose; none at an equation that a recursion puts
        constructor: Option<Box<NamedItem>>,
        /// where the equation arose
        arose: Arose,
        /// the variable or the field that the step would have solved, if one was chosen
        chosen: Option<Box<Entry>>,
        /// the head form of the equation's type
        ty_head: HeadKind,
        /// the head form of the side of the constructor's declared type
        target_head: ValueKind,
        /// the head form of the side of the type that is matched on
        scrutinee_head: ValueKind,
        /// What is near it. Sought in the second run of a refused declaration (the matches specification, 18.2). None means that nothing is near, or, before the second run, that it has not been sought yet.
        near: Option<Near>,
        /// Where a side is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty. Sought in the second run.
        reason: Reason,
    },
}
}

impl Worded for Finding {
    /// What cannot be done and why, then in which case and at which type. What to write is the advice: the command's lines put it first.
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn {
                of,
                entry,
                not_before,
            } => {
                // (What the type names: the variable that is matched on, or something that stands after it, which the match binds again. The entry itself cannot be declared before either.)
                let later = (not_before.first()).filter(|_| !matches_words::on_itself(not_before));
                to.clause(&**entry)
                    // (the premise is on its TYPE, and a dimension has none: so it is a variable at a pretype; the matches specification, 15.2)
                    .words(
                        " cannot be bound again (it stands at a pretype), and its type depends on ",
                    );
                match later {
                    Some(later) => to
                        .clause(later)
                        .words(", which stands after ")
                        .clause(&not_before.before)
                        .words(", which is matched on"),
                    None => to.clause(&not_before.before).words(", which is matched on"),
                };
                matches::in_the_case(to, of);
                to.advice();
                if let Some(later) = later {
                    to.words("declare ")
                        .clause(later)
                        .words(" before ")
                        .clause(&not_before.before)
                        .words(", or ");
                }
                to.words("name ")
                    .clause(&not_before.before)
                    .words(" whole and match on it in the body");
                matches_words::or_the_body_under_a_let(to);
            }
            Finding::MatchEquationChangesTheTypeOfAnArgumentAtAPretype {
                of,
                equation,
                constructor,
                entry,
                not_before,
                at_a_record_type,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": that would change the type of ")
                    .clause(&**entry)
                    .words(", which cannot be bound again (it stands at a pretype)");
                matches::where_it_arose(to, of, equation);
                if *at_a_record_type {
                    // (the entry's type names the variable, so it cannot be declared before it; the variable's parts can go by fields)
                    to.advice_that_may_not_bear();
                    matches_words::its_parts_as_arguments(to, &not_before.before);
                } else {
                    // (the entry's type names the variable or something after it, so the entry itself cannot be declared before it)
                    to.advice();
                    let before = &not_before.before;
                    if let Some(later) = not_before.first()
                        && !matches_words::on_itself(not_before)
                        && !not_before.first_is_typed_over_it()
                        && matches_words::declared_in_this_order(later, before)
                    {
                        to.words("declare ")
                            .clause(later)
                            .words(" before ")
                            .clause(before)
                            .words(", or ");
                    }
                    matches_words::match_in_a_helper_that_takes(to, constructor.as_deref());
                    to.words("it, the variables in its type and what depends on them, and ")
                        .clause(&**entry)
                        .words(" at a type that is no pretype, or not at all");
                }
            }
            Finding::MatchEquationSidesAreTheSame { of, equation, .. } => {
                matches::stuck(to, equation);
                matches::the_sides_are_one(to);
                matches::where_it_arose(to, of, equation);
                matches_words::at_two_indices(to);
            }
            Finding::MatchEquationSolvesAFieldByWhatStandsAfterIt {
                of,
                equation,
                not_before,
                solved_whole,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": the constructor's field ")
                    .clause(&not_before.before)
                    .words(" would be solved by the other side, which depends on ");
                matches::what_it_hangs_on(to, not_before);
                to.words(", and that has come to stand after the field");
                if let Some(whole) = solved_whole.first() {
                    to.words(": an earlier equation has solved ")
                        .clause(&whole.variable)
                        .words(" whole, which leaves the constructor's fields in the order in which they are declared");
                }
                matches::where_it_arose(to, of, equation);
                // "Declare it earlier" can be followed only for a whole argument: a field of a pattern is declared nowhere in the function's type.
                let an_argument = (not_before.first())
                    .is_none_or(|first| first.stands.as_ref().is_none_or(|stands| stands.whole));
                match (solved_whole.first(), an_argument) {
                    (Some(whole), _) => {
                        to.advice_that_may_not_bear();
                        matches_words::its_parts_as_arguments(to, &whole.variable);
                        // (a tuple pattern matches a `×` type alone: at a declared record it is refused)
                        to.words(match whole.at {
                            HeadKind::Record => ", or write a tuple or a record's pattern for ",
                            _ => ", or write a record's pattern for ",
                        })
                        .clause(&whole.variable);
                    }
                    (None, true) => {
                        to.advice().words("declare ");
                        matches_words::what_to_declare_earlier(to, not_before);
                        to.words(" before the argument whose index the field was found in");
                    }
                    (None, false) => {
                        to.advice_that_may_not_bear();
                        matches_words::the_index_as_a_variable(to);
                    }
                }
            }
            Finding::MatchSolvingAnEquationLeavesBehindWhatDependsOnIt {
                of,
                equation,
                entry,
                not_before,
                ..
            } => {
                let on_itself = matches_words::on_itself(not_before);
                matches::stuck(to, equation);
                to.words(": solving ")
                    .clause(&not_before.before)
                    .words(" leaves ")
                    .clause(&**entry)
                    .words(" where it is, and the type of ")
                    .clause(&**entry)
                    .words(" depends on ");
                if on_itself {
                    to.clause(&not_before.before).words(" itself");
                } else {
                    matches::what_it_hangs_on(to, not_before);
                    to.words(", which stands after ").clause(&not_before.before);
                }
                matches::where_it_arose(to, of, equation);
                to.advice().words("declare ");
                if on_itself {
                    to.clause(&**entry)
                        .words(" after the argument that is matched on here");
                } else {
                    matches_words::what_to_declare_earlier(to, not_before);
                    to.words(" before ").clause(&not_before.before);
                }
            }
            Finding::MatchEquationSolvesAcrossADimensionWithFaces {
                of,
                equation,
                constructor,
                chosen,
                cube,
                movable,
                at_a_record_type,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": ");
                match chosen {
                    Some(variable) => to.clause(&**variable),
                    None => to.words("what it would solve"),
                };
                to.words(" stands before a dimension that has faces, and nothing before such a dimension is solved from behind it");
                matches::where_it_arose(to, of, equation);
                // The two arguments by their numbers and by what the clauses match them with: the one that is matched here has left the state, and has no name but one that antt made up.
                let matched_by = |c: &NamedItem| {
                    (1..=of.label.arguments).find(|n| {
                        matches!(of.label.argument(*n), Some(SkeletonPlace { holds: SkeletonHolds::Con { constructor, .. }, .. })
                            if constructor.whole().is_some() && constructor.whole() == c.whole())
                    })
                };
                let indexed = constructor
                    .as_deref()
                    .and_then(|c| Some((matched_by(c)?, c)));
                let of_the_path = match cube {
                    CubeOrigin::Constructor { constructor } => {
                        matched_by(constructor).map(|n| (n, &**constructor))
                    }
                    _ => None,
                };
                if let Some(first) = movable.first() {
                    to.advice().words("declare ");
                    match (indexed, of_the_path) {
                        (Some((indexed, c)), Some((path, p))) => {
                            to.words("argument ")
                                .number(u64::from(path))
                                .words(", which the path constructor `")
                                .name(p)
                                .words("` matches, ");
                            // (not a field of this argument's own pattern: it cannot stand before itself)
                            let its_own_field = |it: &Entry| {
                                (it.stands.as_ref()).is_some_and(|s| !s.whole && s.argument == path)
                            };
                            if let Some(variable) = chosen.as_ref().filter(|it| !its_own_field(it))
                            {
                                to.words("before ").clause(&**variable).words(", or ");
                            }
                            to.words("after argument ")
                                .number(u64::from(indexed))
                                .words(", which `")
                                .name(c)
                                .words("` matches; or match it in the body by `elim`")
                        }
                        _ => to.clause(first).words(
                            " before the argument whose path constructor is matched, or match the latter in the body by `elim`",
                        ),
                    };
                    if let (true, Some(variable)) = (*at_a_record_type, chosen) {
                        to.words(", or ");
                        matches_words::its_parts_as_arguments(to, variable);
                    }
                }
            }
            Finding::MatchTypeOfAnEquationDependsOnWhatItSolves {
                of,
                equation,
                not_before,
                ..
            } => {
                matches::stuck(to, equation);
                to.words(": its type depends on ");
                if matches_words::on_itself(not_before) {
                    to.clause(&not_before.before).words(" itself");
                    matches::where_it_arose(to, of, equation);
                    to.advice_that_may_not_bear();
                    matches_words::the_index_as_a_variable(to);
                    to.words(", and decide that equation in the body");
                } else {
                    matches::what_it_hangs_on(to, not_before);
                    to.words(", which stands after ").clause(&not_before.before);
                    matches::where_it_arose(to, of, equation);
                    to.advice().words("declare ");
                    matches_words::what_to_declare_earlier(to, not_before);
                    to.words(" before ").clause(&not_before.before);
                }
            }
            Finding::MatchEquationSolvesAVariableByWhatStandsAfterIt {
                of,
                equation,
                constructor,
                not_before,
                passed_over,
                ..
            } => {
                matches::stuck(to, equation);
                {
                    to.words(": ")
                        .clause(&not_before.before)
                        .words(" would be solved by the other side, which depends on ");
                    if matches_words::on_itself(not_before) {
                        // (no cycle that 7.4 refutes: the variable does not stand under constructors alone there, or the type has no `Below`)
                        to.clause(&not_before.before).words(" itself");
                        matches::where_it_arose(to, of, equation);
                        to.advice_that_may_not_bear();
                        matches_words::the_index_as_a_variable(to);
                        to.words(", and decide that equation in the body");
                    } else if let Some(later) = not_before.first() {
                        let earlier = &not_before.before;
                        to.clause(later);
                        if matches_words::declared_in_this_order(later, earlier) {
                            to.words(", declared after ").clause(earlier);
                            if not_before.first_is_typed_over_it() {
                                to.words(", and whose type names ").clause(earlier);
                            }
                        } else if let Some(argument) =
                            matches_words::declared_after_the_whole(later, earlier)
                        {
                            to.words(", declared after argument ")
                                .number(u64::from(argument));
                            matches_words::what_is_no_argument(to, &[earlier]);
                        } else {
                            to.words(", which the match binds after ").clause(earlier);
                            matches_words::what_is_no_argument(to, &[later, earlier]);
                        }
                        matches::where_it_arose(to, of, equation);
                        for one in passed_over {
                            to.words("; `")
                                .name(one)
                                .words("` is an implicit argument, which no clause binds");
                        }
                        // (whether the type can be stated otherwise antt does not know)
                        match not_before.first_is_typed_over_it() {
                            true => to.advice_that_may_not_bear(),
                            false => to.advice(),
                        };
                        if !passed_over.is_empty() {
                            to.words("bind what is passed over, as in `")
                                .clause(&of.label)
                                .words("`; then ");
                        }
                        matches_words::bind_it_earlier(
                            to,
                            later,
                            earlier,
                            constructor.as_deref(),
                            not_before.first_is_typed_over_it(),
                        );
                    } else {
                        // (what it hangs on has not been sought: the first run's words, which a limit in the second can leave standing)
                        to.words("a later argument, bound after ")
                            .clause(&not_before.before);
                        matches::where_it_arose(to, of, equation);
                        to.advice()
                            .words("declare what the equation's other side depends on before ")
                            .clause(&not_before.before);
                    }
                }
            }
            Finding::MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable {
                of,
                equation,
                side,
                could_be,
                part,
                reason,
                ..
            } => {
                let the_side = match side {
                    Side::Target => &equation.target,
                    Side::Scrutinee => &equation.scrutinee,
                };
                matches::stuck(to, equation);
                to.words(": it stands at a record type; ");
                // WHY the part may compute further: the one reason that its head shows, and not a list of all that there are.
                if let Some(part) = part {
                    to.words("`").term(&part.term).words("` ");
                    match &part.by {
                        MayComputeBy::AnOuterVariable { variable } => to
                            .words("computes further at other values of `")
                            .name(variable)
                            .words("`, which is bound outside the match"),
                        MayComputeBy::ASealedDefinition { definition } => to
                            .words("computes further where `")
                            .name(definition)
                            .words("`, which is sealed here, is unfolded"),
                        MayComputeBy::ADefinitionWithHoles { definition } => to
                            .words("computes further once the holes are filled: `")
                            .name(definition)
                            .words("` stands by its signature alone, since it or its `mutual` block has holes, or it was refused"),
                        MayComputeBy::SomethingElse => to.words("may compute further"),
                    };
                    to.words("; ");
                }
                // (NOT "could then be": of `gs p.1` no value of `gs` makes `p`. What the rule knows is that nothing in the side rules the variable out.)
                to.words("antt cannot tell that `")
                    .term(the_side)
                    .words("` never becomes ")
                    .clause(&**could_be)
                    .words(" itself, or a part of it, which it would solve whole: so it can neither take the equation apart nor solve it");
                to.clause(reason);
                matches::where_it_arose(to, of, equation);
                to.advice_that_may_not_bear();
                // (a sketch wants its holes filled, and not its signature changed)
                if let Some(MayComputeBy::ADefinitionWithHoles { definition }) =
                    part.as_ref().map(|part| &part.by)
                {
                    (to.words("fill the holes of `").name(definition)).words("`, or mend its body");
                    return;
                }
                // A sealed definition: what opens it comes first, being a smaller change than the signature's. WHICH ways there are goes by what the reason found: an `unfolding` line is advised only
                // where one can name the definition; a native operation can be neither marked nor unfolded.
                if let Some(MayComputeBy::ASealedDefinition { definition }) =
                    part.as_ref().map(|part| &part.by)
                {
                    let remedy = reason.0.iter().find_map(|clause| match clause {
                        Clause::WaitsOn { remedy, .. } => Some(remedy),
                        _ => None,
                    });
                    match remedy {
                        Some(Remedy::Unfold { .. }) => {
                            to.words("mark `")
                                .name(definition)
                                .words("` `abbrev` where it is declared (it can be one if it unfolds nothing itself), put it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block), ");
                        }
                        Some(
                            Remedy::ALemma | Remedy::IfPassedOn { .. } | Remedy::NoNameToUnfoldItBy,
                        ) => {
                            to.words("if `")
                                .name(definition)
                                .words("` is yours to change, mark it `abbrev` where it is declared (it can be one if it unfolds nothing itself); else ");
                        }
                        Some(Remedy::Native { .. }) | None => {}
                    }
                }
                matches_words::its_parts_as_arguments(to, could_be);
                to.words(", or ");
                matches_words::the_index_as_a_variable(to);
            }
            Finding::MatchNoStepSolvesTheEquation {
                of,
                equation,
                constructor,
                near,
                reason,
                ..
            } => {
                let an_elim = matches!(of.written_as, Form::LocalElim);
                matches::stuck(to, equation);
                match near {
                    Some(Near::SidesAreOne | Near::SidesConvert) => matches::the_sides_are_one(to),
                    Some(Near::HeadsAtAnIndexedFamily) => {
                        to.words(": both sides have the same constructor, of an indexed family, and antt does not know it to be injective: for that its declared indices must be made of its own fields, none twice, and of constructors of types whose declaration has no index and no path constructor");
                    }
                    Some(Near::HeadsAtPathConstructors) => {
                        to.words(": both sides have a constructor, of a type with path constructors, whose constructors are neither injective nor disjoint");
                    }
                    Some(Near::CycleAtNoLiveVariable) => {
                        to.words(": it is a cycle, but at nothing that this match may solve or refute: a variable that is bound outside the match or stands at a pretype, or a term that is stuck");
                    }
                    None if an_elim => {
                        to.words(": neither side is a field of the constructor, and all that is in scope at an `elim` expression is bound outside the match, where nothing is solved");
                    }
                    None => {
                        to.words(": neither side is an argument of this match or a field of the constructor. A computation that is stuck is not solved, nor is what is bound outside the match (a module's parameter, an enclosing function's argument)");
                    }
                }
                // A forgotten `unfolding` line is the common cause, and a match on the index wants the line too: it leads the advice. Any other clause is a hint.
                let (mut shut, mut hints) = (Vec::new(), Vec::new());
                for clause in &reason.0 {
                    match clause {
                        Clause::WaitsOn {
                            definition,
                            remedy: Remedy::Unfold { in_a_body: true },
                            ..
                        } => shut.push(definition),
                        hint => hints.push(hint.clone()),
                    }
                }
                let ticked = |to: &mut Wording, definition: &&NamedItem| {
                    to.words("`").name(definition).words("`");
                };
                if !shut.is_empty() {
                    to.words(" — it is stuck on ")
                        .list(&shut, " and ", ticked)
                        .words(match shut.len() {
                            1 => ", which does not unfold here",
                            _ => ", which do not unfold here",
                        });
                }
                let native = hints.iter().find_map(|hint| match hint {
                    Clause::WaitsOn {
                        definition,
                        remedy: Remedy::Native { .. },
                        ..
                    } => Some(definition.whole() == Some("Prim.Native.Nat.◌+◌")),
                    _ => None,
                });
                let on_id = constructor.as_ref().and_then(|c| c.whole()) == Some("Prim.refl");
                to.clause(&Reason(hints));
                matches::where_it_arose(to, of, equation);
                if !shut.is_empty() {
                    to.advice()
                        .words("name ")
                        .list(&shut, " and ", ticked)
                        .words(" on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block); if the equation is still not solved, ");
                }
                match near {
                    Some(Near::SidesAreOne | Near::SidesConvert) => {
                        matches_words::at_two_indices(to)
                    }
                    // (whether the author can decide the equation is not antt's to know)
                    Some(Near::HeadsAtAnIndexedFamily) => {
                        to.advice_that_may_not_bear().words("write a function that matches at a variable index `k`, with a result `F k` (`F` defined by clauses on `k`), and apply it here; for an equation `e`, `elim e as (λ k _. F k) [ refl ↦ … ]`");
                    }
                    // (the match is on `Id` itself, so adding an equation would be circular)
                    Some(Near::HeadsAtPathConstructors) if on_id => {
                        to.advice_that_may_not_bear().words("name the equation `e`, define an `abbrev` family `F` by clauses on the type of its two sides (path constructors included), and write `elim e as (λ k _. F k) [ Prim.refl ↦ … ]`; no family tells apart two points that a path joins");
                    }
                    Some(Near::HeadsAtPathConstructors) => {
                        to.advice_that_may_not_bear();
                        matches_words::the_index_as_a_variable(to);
                        to.words(", and decide that equation in the body");
                    }
                    // (it bears where the variable is bound outside the match, 21.2.19; not at a pretype, nor at a stuck term)
                    Some(Near::CycleAtNoLiveVariable) => {
                        to.advice_that_may_not_bear().words(
                            "write the function by clauses, with that variable as an argument",
                        );
                    }
                    None if an_elim => {
                        to.advice().words("write a function by clauses, with the index's variable as an argument, or give the `elim` a motive: `elim e as (λ k _. …) [ … ]`");
                    }
                    None if on_id => {
                        to.advice();
                        if native.is_none() {
                            to.words("make what the index names an argument of the function, or ");
                        }
                        to.words("name the equation `e` and leave it unmatched: `grind` reads it, as in `absurd grind`, and `id_to_path e` (`std.Identity`) is a path, for `subst` or `rw`");
                    }
                    None if let Some(a_sum) = native => {
                        to.advice();
                        if a_sum {
                            to.words("for an index `n + 1` write `suc n`, in the constructors' types and in this signature alike; else ");
                        }
                        to.words("state the index as a variable `k`, with a path `k ≡ …` as a further argument, which `grind` reads");
                    }
                    None => {
                        to.advice()
                            .words("make what the index names an argument of the function, or ");
                        matches_words::the_index_as_a_variable(to);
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
            Finding::MatchArgumentAtAPretypeDependsOnWhatIsMatchedOn { of, .. }
            | Finding::MatchEquationChangesTheTypeOfAnArgumentAtAPretype { of, .. }
            | Finding::MatchEquationSidesAreTheSame { of, .. }
            | Finding::MatchEquationSolvesAFieldByWhatStandsAfterIt { of, .. }
            | Finding::MatchSolvingAnEquationLeavesBehindWhatDependsOnIt { of, .. }
            | Finding::MatchEquationSolvesAcrossADimensionWithFaces { of, .. }
            | Finding::MatchTypeOfAnEquationDependsOnWhatItSolves { of, .. }
            | Finding::MatchEquationSolvesAVariableByWhatStandsAfterIt { of, .. }
            | Finding::MatchSideOfAnEquationAtARecordTypeMayBecomeAVariable { of, .. }
            | Finding::MatchNoStepSolvesTheEquation { of, .. } => Some(of),
        }
    }
}
