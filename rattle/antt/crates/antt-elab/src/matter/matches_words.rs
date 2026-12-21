// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that the findings of a match share.

use super::matches::{
    Bar, Call, ClosedBy, ComparedAt, Cut, Entry, EntryKind, Equation, HeadKind, NotBefore, Of,
    PatPlace, PatStep, ReachStart, Rule, Sides, Skeleton, SkeletonHolds, SkeletonPlace, Stands,
    WrittenAs,
};
use super::{NamedItem, Worded, Wording};

impl Skeleton {
    /// The place of each column, in order. (The places are flat: a column's are itself and those of its parts.)
    pub(super) fn columns_places(&self) -> Vec<&SkeletonPlace> {
        let (mut found, mut at) = (Vec::new(), 0);
        for _ in 0..self.arguments {
            let Some(column) = self.places.get(at) else {
                break;
            };
            found.push(column);
            let mut left = 1;
            while left > 0 {
                let Some(place) = self.places.get(at) else {
                    return found;
                };
                left += place.holds.parts();
                left -= 1;
                at += 1;
            }
        }
        found
    }

    /// What stands at `place`: the column, and then a part for each step. None where the label has no such place, for instance because it has not been taken apart so far down.
    pub(super) fn at(&self, place: &PatPlace) -> Option<&SkeletonPlace> {
        // (the places after `at` that make up what stands there, itself counted)
        let size = |mut at: usize| {
            let (from, mut left) = (at, 1);
            while left > 0 {
                left += self.places.get(at)?.holds.parts();
                left -= 1;
                at += 1;
            }
            Some(at - from)
        };
        let mut at = 0;
        for _ in 1..place.argument {
            at += size(at)?;
        }
        for step in &place.path {
            let (nth, parts) = match (step, &self.places.get(at)?.holds) {
                (PatStep::Con { field, .. }, SkeletonHolds::Con { parts, .. }) => (*field, *parts),
                (
                    PatStep::Tuple { component },
                    holds @ (SkeletonHolds::Tuple { .. } | SkeletonHolds::Record { .. }),
                ) => (*component, holds.parts()),
                (PatStep::Field { field }, SkeletonHolds::Record { labels }) => {
                    let nth = labels.iter().position(|it| it == field)?;
                    (nth as u32 + 1, labels.len() as u32)
                }
                _ => return None,
            };
            if nth == 0 || nth > parts {
                return None;
            }
            at += 1;
            for _ in 1..nth {
                at += size(at)?;
            }
        }
        self.places.get(at)
    }

    /// Whether a pattern of the constructor `con` stands in it.
    pub(super) fn holds_a_pattern_of(&self, con: &NamedItem) -> bool {
        (self.places.iter()).any(|place| {
            matches!(&place.holds, SkeletonHolds::Con { constructor: held, .. } if held.whole().is_some() && held.whole() == con.whole())
        })
    }

    /// Whether it holds a constructor that no text can write where the match stands: it is shown as a mark, `‹out of reach …›`, and what holds it cannot be pasted.
    pub(crate) fn holds_what_cannot_be_written(&self) -> bool {
        (self.places.iter()).any(
            |place| matches!(&place.holds, SkeletonHolds::Con { constructor, .. } if constructor.is_out_of_reach()),
        )
    }
}

impl Worded for Skeleton {
    /// As a clause's left-hand side is written where the function's clauses stand, so that it can be pasted there ([`Wording::left_hand_side`]).
    fn word(&self, to: &mut Wording) {
        to.left_hand_side(self);
    }
}

impl SkeletonHolds {
    /// How many of the places that follow are its parts.
    pub(crate) fn parts(&self) -> u32 {
        match self {
            SkeletonHolds::Con { parts, .. } | SkeletonHolds::Tuple { parts } => *parts,
            SkeletonHolds::Record { labels } => labels.len() as u32,
            _ => 0,
        }
    }
}

impl SkeletonPlace {
    /// Whether a clause can leave it out: an implicit place at which it would write a blank.
    pub(super) fn may_be_left_out(&self) -> bool {
        let blank = matches!(
            self.holds,
            SkeletonHolds::Variable { name: None }
                | SkeletonHolds::Dimension { name: None }
                | SkeletonHolds::Decided { .. }
        );
        self.implicit.is_some() && blank
    }
}

impl Worded for Entry {
    /// `x` between backticks, where the text names it so. An argument that no clause names is said by its number, with the name that the message's terms show it by: "argument 2 (`x`)". What no
    /// name reaches is said by its kind.
    fn word(&self, to: &mut Wording) {
        match (&self.name, &self.kind) {
            (Some(name), _) => match &self.stands {
                Some(Stands {
                    argument,
                    whole: true,
                    named_in_the_text: false,
                    ..
                }) => to
                    .words("argument ")
                    .number(u64::from(*argument))
                    .words(" (`")
                    .name(name)
                    .words("`)"),
                _ => to.words("`").name(name).words("`"),
            },
            (None, EntryKind::Variable) => to.words("a variable that the text does not name"),
            (None, EntryKind::Hypothesis) => to.words("an induction hypothesis"),
            (None, EntryKind::Equation) => to.words("an index equation"),
            (None, EntryKind::Cube) => to.words("a dimension"),
        };
    }
}

impl Worded for Equation {
    /// `v = u` at `T`, the constructor's side first, as `Id` spells it.
    fn word(&self, to: &mut Wording) {
        to.words("`")
            .term(&self.target)
            .words("` = `")
            .term(&self.scrutinee)
            .words("` (at type `")
            .term(&self.ty)
            .words("`)");
    }
}

impl NotBefore {
    /// the entry on which it hangs, if that has been sought and found
    pub(super) fn first(&self) -> Option<&Entry> {
        self.hangs_on.as_ref().map(|on| &on.entry)
    }

    /// whether that entry's own type names `before`
    pub(super) fn first_is_typed_over_it(&self) -> bool {
        (self.hangs_on.as_ref()).is_some_and(|on| on.typed_over_before)
    }
}

impl Worded for ComparedAt {
    /// The two sides and the type. (The reason closes the whole sentence: whoever words the finding says it last.)
    fn word(&self, to: &mut Wording) {
        match &self.sides {
            Sides::Demanded { expected, actual } => {
                to.words("`")
                    .term(actual)
                    .words("`, where `")
                    .term(expected)
                    .words("` is wanted");
            }
            Sides::EitherWay { one, other } => {
                to.words("`")
                    .term(one)
                    .words("` and `")
                    .term(other)
                    .words("`");
            }
        }
        if let Some(at) = &self.ty {
            to.words(" (at type `").term(at).words("`)");
        }
    }
}

impl Worded for HeadKind {
    /// "its type is …"
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            HeadKind::Data => "a data type",
            HeadKind::Record => "a record type",
            HeadKind::DeclaredRecord => "a declared record",
            HeadKind::Pi => "a function type",
            HeadKind::Ext => "a path or extension type",
            HeadKind::Universe => "a universe",
            HeadKind::Subtype => "a cubical subtype",
            HeadKind::Former => "no type that has constructors",
            HeadKind::Stuck => "stuck: it does not compute to a type former here",
        });
    }
}

impl Worded for ClosedBy {
    /// "because the type …"
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            ClosedBy::Index => "has an index",
            ClosedBy::PathConstructor => "has a path constructor",
            ClosedBy::Mutual => "is declared in a `mutual` block that has a path constructor",
            ClosedBy::Host => "was declared by a program that asked for no derived definitions",
        });
    }
}

/// "declare `g` before the block", or the other part after it if that is the shorter list and `or_after` allows it.
pub(super) fn cut_the_block(to: &mut Wording, cut: &Cut, or_after: bool) {
    let (moved, place) = match or_after && cut.then.len() < cut.first.len() {
        false => (&cut.first, "` before the block"),
        true => (&cut.then, "` after the block"),
    };
    to.words("declare `")
        .list(moved, "`, `", |to, it| {
            to.name(it);
        })
        .words(place);
    if moved.len() > 1 {
        to.words(", in this order, with `mutual` only around those calling each other");
    }
}

/// [`cut_the_block`] with its reason.
pub(super) fn cut_the_block_since(to: &mut Wording, cut: &Cut) {
    cut_the_block(to, cut, true);
    to.words(": the block's functions do not all call each other");
}

/// "no clause of `g` writes a constructor at argument 1": why a function of a `mutual` block cannot recurse on an argument.
pub(super) fn cannot_recurse_on(to: &mut Wording, function: &NamedItem, argument: u32, bar: &Bar) {
    let n = u64::from(argument);
    match bar {
        Bar::NoConstructor => {
            to.words("no clause of `")
                .name(function)
                .words("` writes a constructor at argument ")
                .number(n);
        }
        Bar::NoDataType => {
            to.words("the type of argument ")
                .number(n)
                .words(" of `")
                .name(function)
                .words("` is no data type");
        }
        Bar::NoBelow {
            closed_by,
            in_every_clause,
        } => {
            to.words("a recursion on argument ")
                .number(n)
                .words(" of `")
                .name(function)
                .words("` would have to be the function's first match, because the type ")
                .clause(closed_by)
                .words(match in_every_clause {
                    true => ", and every clause writes a constructor at an earlier argument too, which is matched first",
                    false => ", and some clause writes no constructor there",
                });
        }
    }
}

/// What to write so that the function can recurse on the argument. It stands by itself: an advice is printed before what was found.
pub(super) fn so_that_it_can_recurse_on(
    to: &mut Wording,
    function: &NamedItem,
    argument: u32,
    bar: &Bar,
) {
    to.words(match bar {
        Bar::NoConstructor => "match on argument ",
        Bar::NoDataType => "write a variable at argument ",
        Bar::NoBelow {
            in_every_clause: true,
            ..
        } => "declare argument ",
        Bar::NoBelow {
            in_every_clause: false,
            ..
        } => "write a constructor at argument ",
    });
    to.number(u64::from(argument));
    to.words(match bar {
        Bar::NoConstructor => " in the clauses of `",
        Bar::NoDataType => " in the clauses of `",
        Bar::NoBelow {
            in_every_clause: true,
            ..
        } => " before the other arguments of `",
        Bar::NoBelow {
            in_every_clause: false,
            ..
        } => " in every clause of `",
    });
    to.name(function).words(match bar {
        Bar::NoDataType => "`, and match on an argument whose type is a data type",
        _ => "`",
    });
}

impl Worded for Rule {
    /// The step's name, for a sentence about antt's own working.
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            Rule::Root => "the initial state",
            Rule::Column => "the choice of an argument to split",
            Rule::IndirectSlot => "a pattern on what an equation decided",
            Rule::Split => "a split",
            Rule::AbsurdSplit => "an absurd split",
            Rule::Opening => "the opening of a tuple pattern",
            Rule::OneElement => "the step for a type with one element",
            Rule::Record => "the step for an equation at a record type",
            Rule::Refute => "the refutation of an equation",
            Rule::Field => "the solution of a constructor's field",
            Rule::Binder => "the solution of an argument",
            Rule::Heads => "the step for two sides with one constructor",
            Rule::Leaf => "a clause's body",
            Rule::Lowering => "the building of the term",
            Rule::Search => "the search for the argument of the recursion",
            Rule::Reach => "what the recursion generalizes",
            Rule::Ind | Rule::Rec => "the recursion",
            Rule::Call => "a recursive call",
            Rule::Mutual => "a `mutual` block of functions",
            Rule::LocalElim => "an `elim` expression",
            Rule::Statement => "the statement of a clause",
            Rule::InsideACube => "a split after a dimension",
            Rule::Face => "the check of a face",
            Rule::AbsurdSubtree => "an absurd case under a dimension",
        });
    }
}

/// "argument 2"; "component 1 of the tuple at argument 1"; "field 2 of `cons` in component 1 of the tuple at argument 1".
pub(super) fn the_place(to: &mut Wording, column: u32, within: &[PatStep]) {
    for (k, step) in within.iter().rev().enumerate() {
        match step {
            // (counted as an author counts: what the pattern writes without braces)
            PatStep::Con {
                constructor: con,
                written: WrittenAs::Named { name },
                ..
            } => to
                .words("the implicit field `")
                .name(name)
                .words("` of `")
                .name(con)
                .words("`"),
            PatStep::Con {
                constructor: con,
                written: WrittenAs::Nth { nth },
                ..
            } => to
                .words("field ")
                .number(u64::from(*nth))
                .words(" of `")
                .name(con)
                .words("`"),
            PatStep::Tuple { component } => to
                .words("component ")
                .number(u64::from(*component))
                .words(" of the tuple"),
            PatStep::Field { field } => {
                to.words("the field `").name(field).words("` of the record")
            }
        };
        to.words(if k + 1 == within.len() {
            " at "
        } else {
            " in "
        });
    }
    to.words("argument ").number(u64::from(column));
}

/// " — in the case `f (suc n) _`": where in the match, for the end of a sentence. (After a dash, as the clauses that follow a sentence are: the lines break there.)
pub(super) fn in_the_case(to: &mut Wording, of: &Of) {
    to.words(" — in the case `").clause(&of.label).words("`");
}

/// "`x`, which is one of them", once that has been sought; until then "one of them". After "depends on ".
pub(super) fn hangs_on(to: &mut Wording, no: &NotBefore) {
    match no.first() {
        Some(first) => to.clause(first).words(", which is one of them"),
        None => to.words("one of them"),
    };
}

/// The entry on which a no of "lives before" hangs, by its name; until it has been sought, in words.
pub(super) fn what_it_hangs_on(to: &mut Wording, no: &NotBefore) {
    match no.first() {
        Some(first) => to.clause(first),
        None => to.words("a later argument"),
    };
}

/// "argument 2 (`a`)": a column of `call` by its number, from 1 and with the implicit ones counted, and by its name where the label has a named variable there. The name is given only
/// where the call is of the label's own function: another member of a block has columns of its own, at which the label's names would mislead.
pub(super) fn argument(to: &mut Wording, of: &Of, call: &Call, column: u32) {
    to.words("argument ").number(u64::from(column));
    let of_itself = matches!(
        (&call.callee, &of.label.head),
        (Some(callee), Some(head)) if callee.spelled() == head.spelled()
    );
    let place = of_itself
        .then_some(column)
        .and_then(|n| of.label.argument(n));
    if let Some(SkeletonPlace {
        holds:
            SkeletonHolds::Variable { name: Some(name) } | SkeletonHolds::Dimension { name: Some(name) },
        ..
    }) = place
    {
        to.words(" (`").name(name).words("`)");
    }
}

/// ", since the call `f (suc a) t` passes something else at argument 1 (`a`)": why what a recursion generalizes begins where it does, after "from `a` on". (Not "changes": the call's TEXT is read
/// (11.2), and at a type with one element another text means the same.)
pub(super) fn why_the_reach_starts_there(to: &mut Wording, of: &Of, starts: &ReachStart) {
    match starts {
        ReachStart::Call { call, place, .. } => {
            to.words(", since the call `")
                .quoted(&call.written)
                .words("` passes something else at ");
            argument(to, of, call, place.argument);
        }
        ReachStart::Index { place } => {
            to.words(", since index ")
                .number(u64::from(place.index))
                .words(" of its type names that argument");
        }
        ReachStart::Block => {
            to.words(", since in a block of functions that is all that stands before it");
        }
    }
}

/// Where the reach starts at a call that writes another text for an argument whose type has one element, writes the whole advice and returns true; otherwise returns false.
pub(super) fn write_the_variable_itself(
    to: &mut Wording,
    starts: &ReachStart,
    first: &Entry,
) -> bool {
    let ReachStart::Call {
        call,
        one_element: true,
        ..
    } = starts
    else {
        return false;
    };
    to.advice()
        .words("in the call `")
        .quoted(&call.written)
        .words("` pass ")
        .clause(first)
        .words(" itself: its type has one element, so the call means the same");
    true
}

/// For the end of an advice to match in the body: a clause of names whose whole body is `elim y [ ]` IS a clause's match (3.8, 4.8), so the advice would be said of a text that follows it already.
pub(super) fn or_the_body_under_a_let(to: &mut Wording) {
    to.words("; a body that is nothing but `elim y [ ]` counts as such a match: write it under a `let`, as in `let z = … in elim y [ ]`");
}

/// Whether a no of "lives before" hangs on the very variable that it was asked of: then no order of the arguments helps.
pub(super) fn on_itself(no: &NotBefore) -> bool {
    (no.first()).is_some_and(|first| first.name == no.before.name)
}

/// [`what_it_hangs_on`] for an advice, which stands before the sentence and cannot point back to it.
pub(super) fn what_to_declare_earlier(to: &mut Wording, no: &NotBefore) {
    match no.first() {
        Some(first) => to.clause(first),
        None => to.words("what the equation's other side depends on"),
    };
}

/// Whether `later` and `earlier` are both whole arguments of the function, declared in that order: then, and only then, "declare `later` before `earlier`" can be followed. A field of a pattern, a
/// component of a tuple and a variable that the match has come to bind in another order than the text's are declared nowhere. (Where a field `d` of an earlier pattern has taken the place of an
/// implicit argument that it solved, declaring the later argument first leaves the refusal standing: `tests::matches_words_of_texts::a_crossing_at_a_field_of_an_earlier_pattern_is_mended_by_a_helper_and_not_by_the_order`.)
pub(super) fn declared_in_this_order(later: &Entry, earlier: &Entry) -> bool {
    match (&later.stands, &earlier.stands) {
        (Some(later), Some(earlier)) => {
            later.whole && earlier.whole && later.argument > earlier.argument
        }
        // (a refusal that was made with no clauses in hand says nothing of where they stand: it is taken as declared in this order)
        (None, None) => true,
        _ => false,
    }
}

/// Where `later` is a whole argument of the function, and `earlier` a component of a variable of an earlier argument, which the match has opened: that argument's number.
pub(super) fn declared_after_the_whole(later: &Entry, earlier: &Entry) -> Option<u32> {
    let (later, earlier) = (later.stands.as_ref()?, earlier.stands.as_ref()?);
    (earlier.part_of.is_some() && later.whole && later.argument > earlier.argument)
        .then_some(earlier.argument)
}

/// " (`d` is bound in the pattern of argument 2)": of each of `entries` that is no whole argument, what it is; for the end of a sentence that has named them.
pub(super) fn what_is_no_argument(to: &mut Wording, entries: &[&Entry]) {
    let mut said = false;
    for entry in entries {
        let Some(Stands {
            argument,
            whole: false,
            part_of,
            ..
        }) = &entry.stands
        else {
            continue;
        };
        to.words(if said { "; " } else { " (" }).clause(*entry);
        said = true;
        match part_of {
            Some(whole) => to
                .words(" is a component of `")
                .name(whole)
                .words("`, argument "),
            None => to.words(" is bound in the pattern of argument "),
        };
        to.number(u64::from(*argument));
    }
    to.words(if said { ")" } else { "" });
}

/// What a helper function is passed for `entry`, by its bare name: itself; for a component of a variable that the match opened, that variable. A part of an argument for which
/// the text has no name goes by the argument's number.
fn to_pass(to: &mut Wording, entry: &Entry) {
    if let Some(s) = &entry.stands
        && !s.whole
        && !s.named_in_the_text
        && s.part_of.is_none()
    {
        to.words("the part of argument ")
            .number(s.argument.into())
            .words(" that has no name yet (name it first)");
        return;
    }
    match (
        entry.stands.as_ref().and_then(|s| s.part_of.as_ref()),
        &entry.name,
    ) {
        (Some(name), _) | (None, Some(name)) => to.words("`").name(name).words("`"),
        (None, None) => to.clause(entry),
    };
}

/// The advice where `later` must be bound before `earlier`: whole, after [`Wording::advice`]. Where both are declared arguments in that order, their order in the signature, or a helper; otherwise the
/// helper alone. `constructor`: the pattern at which the equation arose. `typed_over_it`: the later one's type names the earlier. (Each remedy is followed, and the text then admitted, in
/// `tests::matches_words_of_texts`: `a_crossing_of_two_declared_arguments_is_mended_by_their_order_or_by_a_helper` and the two tests after it.)
pub(super) fn bind_it_earlier(
    to: &mut Wording,
    later: &Entry,
    earlier: &Entry,
    constructor: Option<&NamedItem>,
    typed_over_it: bool,
) {
    // (As they are declared the two cannot change places, in the signature or in a helper's. Where the type only SPELLS the earlier one, as an abbreviation that ignores its argument does, it can be stated
    // without; where it hangs on it in earnest there is no remedy of this kind (the matches specification, 21.2.13).
    // `tests::matches_words_of_texts::a_crossing_whose_later_argument_is_typed_over_the_earlier_says_so`.)
    if typed_over_it {
        to.words("first state the type of ")
            .clause(later)
            .words(" without ")
            .clause(earlier)
            .words(", if it can be; then ");
    }
    if declared_in_this_order(later, earlier) {
        to.words("declare ")
            .clause(later)
            .words(" before ")
            .clause(earlier)
            .words(", or keep the signature: ");
    }
    match_in_a_helper_that_takes(to, constructor);
    to_pass(to, later);
    to.words(" and then ");
    to_pass(to, earlier);
    to.words(" as arguments");
}

/// How the advice to match in a helper function begins. `constructor`: the pattern at which the equation arose.
pub(super) fn match_in_a_helper_that_takes(to: &mut Wording, constructor: Option<&NamedItem>) {
    match constructor {
        Some(c) => to
            .words("write a variable for the pattern `")
            .name(c)
            .words("`"),
        None => to.words("write a variable for the argument that is matched on here"),
    };
    to.words(", and match on that variable in a `where` function that takes ");
}

/// How every refusal of a stuck equation begins.
pub(super) fn stuck(to: &mut Wording, equation: &Equation) {
    to.words("cannot solve the index equation `")
        .term(&equation.target)
        .words("` = `")
        .term(&equation.scrutinee)
        .words("`");
}

/// And how it ends: in which case, and at which type.
pub(super) fn where_it_arose(to: &mut Wording, of: &Of, equation: &Equation) {
    to.words(" — in the case `")
        .clause(&of.label)
        .words("`, at type `")
        .term(&equation.ty)
        .words("`");
}

/// 7.10: deletion is not taken. What to write then: [`at_two_indices`].
pub(super) fn the_sides_are_one(to: &mut Wording) {
    to.words(": its two sides are equal already, and antt does not delete an equation (that would be axiom K)");
}

/// The advice after [`the_sides_are_one`].
pub(super) fn at_two_indices(to: &mut Wording) {
    to.advice().words(
        "state the function at two different indices, as at `Id A a b`, and use it at `a` and `a`",
    );
}

/// The advice where a variable at a record type cannot be solved whole: with its parts as arguments the equation goes by fields (the matches specification, 21.2.72 to 21.2.74).
pub(super) fn its_parts_as_arguments(to: &mut Wording, variable: &Entry) {
    to.words("declare the parts of ")
        .clause(variable)
        .words(" as arguments of their own");
}

/// The advice where an index cannot be worked on as it stands: it becomes a variable, and what it was an equation.
pub(super) fn the_index_as_a_variable(to: &mut Wording) {
    to.words(
        "state the index as a variable `k`, with an equation `Id _ k (…)` as a further argument",
    );
}
