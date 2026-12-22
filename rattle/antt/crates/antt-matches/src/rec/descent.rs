// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Call, column, pattern place (11.1); descends, repeats (11.2).
//!
//! Everything here reads the clauses' text and declarations. No value is read and no judgment is
//! asked: the operations of [`Sem`] that are used are [`Sem::declared`] and [`Sem::declared_by`],
//! which give declared facts (2.8).
//!
//! **A constructor's name can be overloaded,** so a pattern and a call hold candidates, and a type
//! picks among them. Along a place's path the step names the
//! constructor. "Written again" needs no pick: the two texts are held against each other, and must
//! share a candidate that has the names they write. "A proper part at X" (11.2) needs X's
//! declaration, which says which candidate is X's and which of its fields are recursive: so that half
//! is a function of its own, [`proper_part`], and whoever asks it brings X.

use std::collections::HashSet;
use std::rc::Rc;

use crate::sem::{Ask, At, Con, ConDecl, Declared, Recursive, Sem, Types};
use crate::state::{Down, Label, Parts, Slot};
use crate::text::{
    Call, CallArg, CallId, Clause, Function, Labels, Named, Pat, PatPlace, PatStep, Plicity,
};
use crate::why::Descent;

/// A call with the clause in whose body it stands.
pub(super) struct InClause<'f, T: Types> {
    /// The clause.
    pub clause: &'f Clause<T>,
    /// The call.
    pub call: &'f Call<T>,
}

impl<T: Types> Clone for InClause<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T: Types> Copy for InClause<'_, T> {}

/// Every call in a function's clauses, in the text's order, each with its clause.
pub(super) fn all_calls<T: Types>(f: &Function<T>) -> impl Iterator<Item = InClause<'_, T>> {
    f.clauses.iter().flat_map(|clause| {
        let in_it = move |call| InClause { clause, call };
        clause.calls.iter().map(in_it)
    })
}

/// The listed calls, in the text's order.
pub(super) fn calls<'f, T: Types>(f: &'f Function<T>, ids: &[CallId]) -> Vec<InClause<'f, T>> {
    let ids: HashSet<CallId> = ids.iter().copied().collect();
    all_calls(f).filter(|c| ids.contains(&c.call.id)).collect()
}

/// A pattern as a clause has it at a position: written, or left out, which is a blank (4.1).
pub(crate) enum Written<'a, T: Types> {
    /// Written.
    Pat(&'a Pat<T>),
    /// An implicit that is not written, or a field for which `..` stands.
    Unwritten,
}

/// A call's text at a position: written, or left out, which is a blank (11.1).
enum Given<'a, T: Types> {
    Text(&'a CallArg<T>),
    LeftOut,
}

/// The pattern under a name for its hypothesis: `(r → h)` is r's pattern (12.4).
fn under_its_name<T: Types>(mut p: &Pat<T>) -> &Pat<T> {
    while let Pat::WithHypothesis { field, .. } = p {
        p = field;
    }
    p
}

/// Where field k of a constructor stands in a text that writes explicit arguments in order and
/// implicit ones by name: c's dimensions count as its last fields, and are written last among the
/// explicit arguments (11.1).
enum Stands {
    /// Among the explicit arguments, at this position.
    Explicit(usize),
    /// It is an implicit field: written by name, or not at all.
    ByName,
}

fn stands<T: Types>(decl: &ConDecl<T>, k: usize) -> Stands {
    let explicit_before = |n: usize| decl.fields[..n].iter().filter(|f| !f.implicit).count();
    match decl.fields.get(k) {
        Some(field) if field.implicit => Stands::ByName,
        Some(_) => Stands::Explicit(explicit_before(k)),
        // A dimension: it stands after all the explicit fields.
        None => {
            let fields = decl.fields.len();
            Stands::Explicit(explicit_before(fields) + (k - fields))
        }
    }
}

/// Field k of a constructor pattern whose `nth` candidate is `decl`'s constructor. `None`: the text has
/// too few explicit arguments, which 4.6 refuses.
pub(crate) fn field_of_a_pattern<'a, T: Types>(
    decl: &ConDecl<T>,
    nth: usize,
    explicit: &'a [Pat<T>],
    named: &'a [Named<T>],
    k: usize,
) -> Option<Written<'a, T>> {
    match stands(decl, k) {
        Stands::Explicit(i) => explicit.get(i).map(Written::Pat),
        Stands::ByName => {
            let written = named
                .iter()
                .find(|n| !n.passed_over && n.positions.get(nth) == Some(&Some(k)));
            Some(written.map_or(Written::Unwritten, |n| Written::Pat(&n.pat)))
        }
    }
}

/// The part of a call's tuple or record value to which `step` leads.
fn field_of_a_value<'a, T: Types>(
    args: &'a [CallArg<T>],
    labels: &Labels<T>,
    step: PatStep<T>,
) -> Option<Given<'a, T>> {
    (labels.part_or_rest(args, step)).map(|it| it.map_or(Given::LeftOut, Given::Text))
}

/// The same of a call's constructor.
fn field_of_a_call<'a, T: Types>(
    decl: &ConDecl<T>,
    nth: usize,
    explicit: &'a [CallArg<T>],
    named: &'a [(Vec<Option<usize>>, CallArg<T>)],
    k: usize,
) -> Option<Given<'a, T>> {
    match stands(decl, k) {
        Stands::Explicit(i) => explicit.get(i).map(Given::Text),
        Stands::ByName => {
            let written = named
                .iter()
                .find(|(positions, _)| positions.get(nth) == Some(&Some(k)));
            Some(written.map_or(Given::LeftOut, |(_, arg)| Given::Text(arg)))
        }
    }
}

/// A clause's pattern at a column. A column is a binder of the declared telescope that a pattern can
/// fill: a `[φ]` binder is none, and a binder beyond the written list's end is explicit (3.8). A named
/// pattern of the clause itself has no candidates to pick among: its first position is its binder's
/// number in that telescope.
pub(super) fn column<'a, T: Types>(
    f: &Function<T>,
    clause: &'a Clause<T>,
    j: usize,
) -> Option<Written<'a, T>> {
    let (mut columns, mut explicit) = (0, 0);
    for (binder, plicity) in f.binders.iter().enumerate() {
        match plicity {
            Plicity::Constraint => continue,
            Plicity::Implicit if columns == j => {
                let written = clause
                    .named
                    .iter()
                    .find(|n| n.positions.first() == Some(&Some(binder)));
                return Some(written.map_or(Written::Unwritten, |n| Written::Pat(&n.pat)));
            }
            Plicity::Explicit if columns == j => break,
            Plicity::Implicit => {}
            Plicity::Explicit => explicit += 1,
        }
        columns += 1;
    }
    clause
        .explicit
        .get(explicit + (j - columns))
        .map(Written::Pat)
}

/// c's declaration, with c's position in it.
fn declaration<S: Sem>(
    s: &mut S,
    c: Con<S>,
    at: At<S>,
) -> Ask<Option<(Rc<Declared<S::T>>, usize)>> {
    let declared = s.declared_by(c, at)?;
    let position = declared.con(c).map(|(position, _)| position);
    Ok(position.map(|position| (declared, position)))
}

/// `p|π` (11.1): a clause's pattern at a place. `None`: it is not defined, since the clause's pattern
/// at π's column does not write the path's constructors.
pub(super) fn pattern_at<'a, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    clause: &'a Clause<S::T>,
    place: &PatPlace<S::T>,
    at: At<S>,
) -> Ask<Option<Written<'a, S::T>>> {
    let Some(mut here) = column(f, clause, place.column) else {
        return Ok(None);
    };
    for step in place.path.iter() {
        let Written::Pat(p) = here else {
            return Ok(None);
        };
        let next = match (under_its_name(p), step) {
            (
                Pat::Con {
                    cons,
                    explicit,
                    named,
                    ..
                },
                PatStep::Con(c, k),
            ) => match (cons.iter().position(|d| d == c), declaration(s, *c, at)?) {
                (Some(nth), Some((declared, i))) => {
                    field_of_a_pattern(&declared.cons[i], nth, explicit, named, *k)
                }
                _ => None,
            },
            (Pat::Tuple { parts, labels, .. }, _) => (labels.part_or_rest(parts, *step))
                .map(|part| part.map_or(Written::Unwritten, Written::Pat)),
            _ => None,
        };
        let Some(next) = next else {
            return Ok(None);
        };
        here = next;
    }
    Ok(Some(here))
}

/// `r|π` (11.1): the call's text at a place.
enum CallAtPlace<'a, T: Types> {
    /// A blank was met on the way, or stands there; and after how many steps the way last met a record's value.
    Blank(Option<usize>),
    /// The text there, and whether it lies in an argument that stands again.
    Text(&'a CallArg<T>, bool),
    /// Something else was met on the way.
    Undefined,
}

fn call_at<'a, S: Sem>(
    s: &mut S,
    call: &'a Call<S::T>,
    place: &PatPlace<S::T>,
) -> Ask<CallAtPlace<'a, S::T>> {
    let Some(mut here) = call.args.get(place.column) else {
        return Ok(CallAtPlace::Undefined);
    };
    let (mut again, mut by_a_label) = (false, None);
    for (steps, step) in place.path.iter().enumerate() {
        let next = match (here, step) {
            (CallArg::Blank, _) => return Ok(CallAtPlace::Blank(by_a_label)),
            (
                CallArg::Con {
                    cons,
                    explicit,
                    named,
                },
                PatStep::Con(c, k),
            ) => match (
                cons.iter().position(|d| d == c),
                declaration(s, *c, call.at)?,
            ) {
                (Some(nth), Some((declared, i))) => {
                    field_of_a_call(&declared.cons[i], nth, explicit, named, *k)
                }
                _ => None,
            },
            (CallArg::Tuple(args, labels), _) => {
                by_a_label = labels.written().map(|_| steps).or(by_a_label);
                field_of_a_value(args, labels, *step)
            }
            _ => None,
        };
        here = match next {
            Some(Given::Text(CallArg::Again(next))) => {
                again = true;
                &next[0]
            }
            Some(Given::Text(next)) => next,
            None if !again => return Ok(CallAtPlace::Undefined),
            Some(Given::LeftOut) | None => return Ok(CallAtPlace::Blank(by_a_label)),
        };
    }
    Ok(match here {
        CallArg::Blank => CallAtPlace::Blank(by_a_label),
        text => CallAtPlace::Text(text, again),
    })
}

/// The blanks of the call's text at column j, from the left, each with its place and its slot: as far as the text and `label` go down together
/// through point constructors and tuples.
pub(super) fn blanks_at<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    call: &Call<S::T>,
    j: usize,
) -> Ask<Vec<(PatPlace<S::T>, Slot)>> {
    let whole = call.args.get(j).zip(label.columns.get(j));
    let whole = whole.map(|(text, slot)| (PatPlace::column(j), *slot, Given::Text(text)));
    let (mut todo, mut blanks): (Vec<_>, _) = (whole.into_iter().collect(), Vec::new());
    while let Some((place, slot, given)) = todo.pop() {
        match (given, &label.row(slot).parts) {
            (Given::Text(CallArg::Blank) | Given::LeftOut, _) => blanks.push((place, slot)),
            (
                Given::Text(CallArg::Con {
                    cons,
                    explicit,
                    named,
                }),
                Parts::Con(c, parts),
            ) => {
                if let Some(nth) = cons.iter().position(|d| d == c)
                    && let Some((declared, i)) = declaration(s, *c, call.at)?
                    && declared.cons[i].dims == 0
                {
                    todo.extend(parts.iter().enumerate().rev().filter_map(|(k, part)| {
                        let given = field_of_a_call(&declared.cons[i], nth, explicit, named, k)?;
                        Some((place.then(PatStep::Con(*c, k)), *part, given))
                    }));
                }
            }
            (Given::Text(CallArg::Tuple(args, labels)), whole @ Parts::Tuple(parts, _))
                if args.len() == parts.len() || labels.rest() =>
            {
                todo.extend(whole.steps().rev().filter_map(|(step, part)| {
                    let given = field_of_a_value(args, labels, step)?;
                    Some((place.then(step), part, given))
                }));
            }
            _ => {}
        }
    }
    Ok(blanks)
}

/// Whether the text r is the pattern p, constructor for constructor and binder for binder (11.2).
///
/// "A blank reads as the pattern again": a blank inside a constructor or a tuple that the call writes, a
/// `_` or an implicit left out, is whatever the pattern writes at that field, named or not. (Where
/// `r|π` itself is a blank the call repeats, and this function is not asked.) A part that a `pattern abbrev`
/// determines, in either text, is passed over. 11.8's step 3 compares the values in any case.
pub(super) fn same<T: Types>(r: &CallArg<T>, p: &Written<'_, T>) -> bool {
    // A loop: a text nests as deep as it is written. The pairs that are still to be held together.
    let mut pairs: Vec<(&CallArg<T>, Option<&Pat<T>>)> = vec![(
        r,
        match p {
            Written::Pat(p) => Some(p),
            Written::Unwritten => None,
        },
    )];
    while let Some((r, p)) = pairs.pop() {
        let p = match (r, p) {
            (CallArg::Blank, _) => continue,
            (_, None) => return false,
            (_, Some(p)) => under_its_name(p),
        };
        match (r, p) {
            (CallArg::Variable(x, 0), Pat::Variable { name, .. }) if x == name => {}
            (CallArg::Variable(x, 0), Pat::Dimension { name, .. }) if Some(*x) == *name => {}
            (
                CallArg::Con {
                    cons: called,
                    explicit: given,
                    named: given_by_name,
                },
                Pat::Con {
                    cons,
                    explicit,
                    named,
                    ..
                },
            ) => {
                let position =
                    |positions: &[Option<usize>], nth: usize| positions.get(nth).copied().flatten();
                let named = || named.iter().filter(|n| !n.passed_over);
                // A candidate that the two share and that has every name that they write: by it a name of
                // the one text is found in the other. (A name is one field of a candidate, so all such
                // candidates pair the names alike, and their order decides nothing.)
                let shared = cons.iter().enumerate().find_map(|(i, c)| {
                    let j = called.iter().position(|d| d == c)?;
                    (named().all(|n| position(&n.positions, i).is_some())
                        && (given_by_name.iter()).all(|(at, _)| position(at, j).is_some()))
                    .then_some((i, j))
                });
                let Some((i, j)) = shared else {
                    return false;
                };
                if given.len() != explicit.len() {
                    return false;
                }
                pairs.extend(still_to_pair(given, explicit));
                // An implicit that the pattern writes: the call writes it again, or leaves it out.
                for n in named() {
                    let k = position(&n.positions, i);
                    let again = (given_by_name.iter()).find(|(at, _)| position(at, j) == k);
                    pairs.extend(again.map(|(_, r)| (r, Some(&n.pat))));
                }
                // An implicit that the call writes and the pattern does not.
                for (at, r) in given_by_name {
                    let k = position(at, j);
                    if !named().any(|n| position(&n.positions, i) == k) {
                        pairs.push((r, None));
                    }
                }
            }
            (CallArg::Tuple(args, given), Pat::Tuple { parts, labels, .. })
                if args.len() == parts.len() || labels.rest() || given.rest() =>
            {
                for (k, part) in parts.iter().enumerate() {
                    let Some(r) = given.part_or_rest(args, labels.step(k)) else {
                        return false;
                    };
                    pairs.extend(still_to_pair(r, std::slice::from_ref(part)));
                }
                // A field that the call writes and the pattern does not.
                let beside = (args.iter().enumerate())
                    .filter(|(k, _)| labels.part(parts, given.step(*k)).is_none())
                    .filter(|(_, r)| !matches!(r, CallArg::Again(_)));
                pairs.extend(beside.map(|(_, r)| (r, None)));
            }
            _ => return false,
        }
    }
    true
}

/// The parts of two texts, side by side, but for an argument that stands again and an empty record.
fn still_to_pair<'r, 'p, T: Types + 'r>(
    given: impl IntoIterator<Item = &'r CallArg<T>>,
    parts: &'p [Pat<T>],
) -> impl Iterator<Item = (&'r CallArg<T>, Option<&'p Pat<T>>)> {
    let determined = |r: &CallArg<T>, p: &Pat<T>| match p {
        Pat::Blank {
            determined: true, ..
        } => true,
        Pat::Tuple { parts, labels, .. } if parts.is_empty() && !labels.rest() => true,
        _ => matches!(r, CallArg::Again(_)),
    };
    (given.into_iter().zip(parts))
        .filter(move |(r, p)| !determined(r, p))
        .map(|(r, p)| (r, Some(p)))
}

/// Whether r is a proper part of p at X (11.2), and by which steps: for a field k of p's constructor
/// that is declared recursive, r is `pₖ` or a proper part of `pₖ`. The fields are tried in the
/// declaration's order, each before what lies beneath it. It gives the steps, outermost first, and
/// how many arguments the part `z t̄` of an infinitary field is applied to.
pub(super) fn proper_part<S: Sem>(
    s: &mut S,
    x: &Rc<Declared<S::T>>,
    r: &CallArg<S::T>,
    p: &Pat<S::T>,
    at: At<S>,
) -> Ask<Option<(Vec<Down<S::T>>, usize)>> {
    // A loop: a pattern nests as deep as the text does. The fields that are still to be tried, the next one last:
    // a field's own fields are put on top of its later siblings, so each is tried before what lies beneath it,
    // and all that before the next.
    let mut to_try = recursive_fields(x, p, &[]);
    to_try.reverse();
    while let Some(field) = to_try.pop() {
        if field.recursive.binders > 0 {
            // An infinitary field: pₖ is a variable z, and the part is z with an argument for each
            // of the field's binders.
            if let (Written::Pat(q), CallArg::Variable(z, n)) = (&field.part, r)
                && let Pat::Variable { name, .. } = under_its_name(q)
                && z == name
                && *n == field.recursive.binders
            {
                return Ok(Some((field.steps, *n)));
            }
            continue;
        }
        if same(r, &field.part) {
            return Ok(Some((field.steps, 0)));
        }
        if let Written::Pat(q) = field.part {
            // The field's type ends in X, or in a sort of X's `mutual` signature.
            let inner = if field.of.mutual() {
                s.declared(field.of.signature[field.recursive.member], at)?
            } else {
                field.of
            };
            to_try.extend(recursive_fields(&inner, q, &field.steps).into_iter().rev());
        }
    }
    Ok(None)
}

/// A recursive field of a pattern's constructor.
struct RecursiveField<'a, T: Types> {
    /// The data type whose constructor it is a field of.
    of: Rc<Declared<T>>,
    /// pₖ.
    part: Written<'a, T>,
    recursive: Recursive,
    /// The steps down to it, outermost first.
    steps: Vec<Down<T>>,
}

/// The fields of p's constructor that are declared recursive, in the declaration's order; none where p is no
/// pattern of a constructor of x's. `above` are the steps down to p.
fn recursive_fields<'a, T: Types>(
    x: &Rc<Declared<T>>,
    p: &'a Pat<T>,
    above: &[Down<T>],
) -> Vec<RecursiveField<'a, T>> {
    let Pat::Con {
        cons,
        explicit,
        named,
        ..
    } = under_its_name(p)
    else {
        return Vec::new();
    };
    let Some((nth, _, decl)) = x.pick(cons) else {
        return Vec::new();
    };
    (decl.fields.iter().enumerate())
        .filter_map(|(k, field)| {
            let recursive = field.recursive?;
            let part = field_of_a_pattern(decl, nth, explicit, named, k)?;
            let mut steps = above.to_vec();
            steps.push(Down {
                con: decl.con,
                field: k,
                nth: recursive.nth,
            });
            Some(RecursiveField {
                of: x.clone(),
                part,
                recursive,
                steps,
            })
        })
        .collect()
}

/// Whether r keeps p at X (11.3): one constructor, and at each recursive field p's variable again.
pub(super) fn keeps<T: Types>(x: &Rc<Declared<T>>, r: &CallArg<T>, p: &Pat<T>) -> bool {
    let (
        CallArg::Con {
            cons,
            explicit,
            named,
        },
        Some((_, _, decl)),
    ) = (r, x.pick(candidates(p)))
    else {
        return false;
    };
    let Some(nth) = cons.iter().position(|c| *c == decl.con) else {
        return false;
    };
    let again = |field: &RecursiveField<'_, T>| {
        let k = field.steps[0].field;
        matches!(
            (field_of_a_call(decl, nth, explicit, named, k), &field.part),
            (Some(Given::Text(CallArg::Variable(x, 0))), Written::Pat(Pat::Variable { name, .. })) if x == name
        )
    };
    let fields = recursive_fields(x, p, &[]);
    let declared = decl.fields.iter().filter(|f| f.recursive.is_some());
    fields.len() == declared.count() && fields.iter().all(again)
}

/// Where no type is in hand: whether r keeps p at the data type of some candidate of p's.
pub(super) fn keeps_by_some_candidate<S: Sem>(
    s: &mut S,
    r: &CallArg<S::T>,
    p: &Pat<S::T>,
    at: At<S>,
) -> Ask<bool> {
    for c in candidates(p) {
        if keeps(&s.declared_by(*c, at)?, r, p) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What the text alone says of a call at a place (11.2).
pub(super) enum Reads<'a, T: Types> {
    /// It repeats: `r|π` is a blank, or is `p|π` written again.
    Repeats,
    /// It does neither: `r|π` or `p|π` is not defined, or `p|π` is no constructor's pattern, and so has
    /// no proper part.
    Neither,
    /// It descends if r is a proper part of p at the type of what stands there, and does neither
    /// otherwise: [`proper_part`].
    Other {
        /// `r|π`.
        r: &'a CallArg<T>,
        /// `p|π`.
        p: &'a Pat<T>,
    },
}

/// Whether some clause's tuple or record's pattern, after so many steps of `place`, has the label of the next: only there is a call's record value read (11.1).
/// A `..` has it if the call's value has the pattern's other labels, since the pattern may stand at another type.
fn taken_apart<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    call: &Call<S::T>,
    place: &PatPlace<S::T>,
    steps: usize,
) -> Ask<bool> {
    let whole = PatPlace {
        column: place.column,
        path: place.path[..steps].into(),
    };
    let CallAtPlace::Text(CallArg::Tuple(args, given), _) = call_at(s, call, &whole)? else {
        unreachable!("the way met a record's value there")
    };
    for clause in &f.clauses {
        if let Some(Written::Pat(p)) = pattern_at(s, f, clause, &whole, call.at)?
            && let Pat::Tuple { parts, labels, .. } = under_its_name(p)
            && let Some(part) = labels.part_or_rest(parts, place.path[steps])
            && (part.is_some()
                || (0..parts.len()).all(|k| given.part_or_rest(args, labels.step(k)).is_some()))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The first half of 11.2, which needs no type.
pub(super) fn reads<'a, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    c: InClause<'a, S::T>,
    place: &PatPlace<S::T>,
) -> Ask<Reads<'a, S::T>> {
    let (r, again) = match call_at(s, c.call, place)? {
        CallAtPlace::Blank(Some(steps)) if !taken_apart(s, f, c.call, place, steps)? => {
            return Ok(Reads::Neither);
        }
        CallAtPlace::Blank(_) => return Ok(Reads::Repeats),
        CallAtPlace::Undefined => return Ok(Reads::Neither),
        CallAtPlace::Text(r, again) => (r, again),
    };
    Ok(match pattern_at(s, f, c.clause, place, c.call.at)? {
        Some(p) if same(r, &p) => Reads::Repeats,
        Some(Written::Pat(p)) if again && a_part_by_some_candidate(s, r, p, c.call.at)? => {
            Reads::Other { r, p }
        }
        _ if again => Reads::Repeats,
        None => Reads::Neither,
        // Only a constructor's pattern has a proper part.
        Some(Written::Pat(p)) if matches!(under_its_name(p), Pat::Con { .. }) => {
            Reads::Other { r, p }
        }
        Some(_) => Reads::Neither,
    })
}

/// Whether a call repeats at a place (11.2).
pub(super) fn repeats<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    c: InClause<'_, S::T>,
    place: &PatPlace<S::T>,
) -> Ask<bool> {
    Ok(matches!(reads(s, f, c, place)?, Reads::Repeats))
}

/// Where no type is in hand: whether r is a proper part of p at the data type of some candidate of p's. If not, it is
/// one at no X.
pub(super) fn a_part_by_some_candidate<S: Sem>(
    s: &mut S,
    r: &CallArg<S::T>,
    p: &Pat<S::T>,
    at: At<S>,
) -> Ask<bool> {
    let Pat::Con { cons, .. } = under_its_name(p) else {
        return Ok(false);
    };
    for c in cons {
        let x = s.declared_by(*c, at)?;
        if proper_part(s, &x, r, p, at)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What a call does at a place where no type is in hand. For a refusal's words.
pub(super) fn does<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    c: InClause<'_, S::T>,
    place: &PatPlace<S::T>,
) -> Ask<Descent> {
    Ok(match reads(s, f, c, place)? {
        Reads::Repeats => Descent::Repeats,
        Reads::Other { r, p } if a_part_by_some_candidate(s, r, p, c.call.at)? => Descent::Descends,
        Reads::Neither | Reads::Other { .. } => Descent::Neither,
    })
}

/// A place of its own clause's patterns at which a call descends. None: no node can serve it. For a refusal's words.
pub(super) fn descends_somewhere<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    c: InClause<'_, S::T>,
) -> Ask<Option<PatPlace<S::T>>> {
    let columns = (0..c.call.args.len()).rev();
    let mut to_look: Vec<PatPlace<S::T>> = columns.map(PatPlace::column).collect();
    // Each pair of texts once: the candidates of an overloaded name lead to the same pairs, by twice as many places at each level.
    let mut seen = HashSet::new();
    while let Some(place) = to_look.pop() {
        let (CallAtPlace::Text(r, _), Some(Written::Pat(p))) = (
            call_at(s, c.call, &place)?,
            pattern_at(s, f, c.clause, &place, c.call.at)?,
        ) else {
            continue;
        };
        // (address: both are borrowed for longer than the set)
        if !seen.insert((std::ptr::from_ref(r), std::ptr::from_ref(p))) {
            continue;
        }
        match (does(s, f, c, &place)?, under_its_name(p)) {
            (Descent::Descends, _) => return Ok(Some(place)),
            (Descent::Neither, Pat::Con { cons, .. }) => {
                for con in cons {
                    if let Some((declared, i)) = declaration(s, *con, c.call.at)? {
                        let fields = 0..declared.cons[i].fields.len();
                        to_look.extend(fields.map(|k| place.then(PatStep::Con(*con, k))));
                    }
                }
            }
            (Descent::Neither, Pat::Tuple { parts, labels, .. }) => {
                to_look.extend((0..parts.len()).map(|k| place.then(labels.step(k))));
            }
            _ => {}
        }
    }
    Ok(None)
}

/// Whether a call's text names, at any depth, a variable that a local `elim` of the clause's body binds:
/// such a variable is part of no pattern of the function, so a call cannot descend on it (12.6). For a
/// refusal's words.
pub(super) fn names_a_local<T: Types>(r: &CallArg<T>) -> bool {
    let mut to_read = vec![r];
    while let Some(r) = to_read.pop() {
        match r {
            CallArg::Local => return true,
            CallArg::Con {
                explicit, named, ..
            } => to_read.extend(explicit.iter().chain(named.iter().map(|n| &n.1))),
            CallArg::Tuple(args, _) => to_read.extend(args),
            CallArg::Blank | CallArg::Variable(..) | CallArg::Again(_) | CallArg::Other => {}
        }
    }
    false
}

/// Whether a pattern writes the constructor c: it is a constructor's pattern, and c is among its candidates.
pub(super) fn writes<T: Types>(p: &Pat<T>, c: T::Con) -> bool {
    matches!(under_its_name(p), Pat::Con { cons, .. } if cons.contains(&c))
}

/// The candidates of a constructor's pattern: what the name that it writes can be (4.6, 18.7). Empty where the pattern is
/// no constructor's.
pub(super) fn candidates<T: Types>(p: &Pat<T>) -> &[T::Con] {
    match under_its_name(p) {
        Pat::Con { cons, .. } => cons,
        _ => &[],
    }
}

/// Whether a pattern is a constructor's.
pub(super) fn is_a_constructors<T: Types>(p: &Pat<T>) -> bool {
    matches!(under_its_name(p), Pat::Con { .. })
}

/// A call of a SIBLING, in a clause of the function f (11.9.1): it descends from the place `from`, of f, to
/// the column `to`, of the sibling, if its text at that column is defined, is no blank, and is a proper part of
/// the clause's pattern at `from`. This is the half of that which needs no type; across two functions nothing
/// "repeats".
pub(super) fn reads_across<'a, S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    c: InClause<'a, S::T>,
    from: &PatPlace<S::T>,
    to: usize,
) -> Ask<Reads<'a, S::T>> {
    let r = match c.call.args.get(to) {
        None | Some(CallArg::Blank) => return Ok(Reads::Neither),
        Some(r) => r,
    };
    Ok(match pattern_at(s, f, c.clause, from, c.call.at)? {
        Some(Written::Pat(p)) if is_a_constructors(p) => Reads::Other { r, p },
        _ => Reads::Neither,
    })
}

/// Whether a call descends at some place beneath `above` in its own clause (11.3, the pool): at a field of the
/// constructor that the clause writes at `above`, or deeper. No type is in hand, so "a proper part" is read at
/// the data type of a candidate of the pattern's; an overloaded name is followed under each of its candidates.
pub(super) fn descends_beneath<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    c: InClause<'_, S::T>,
    above: &PatPlace<S::T>,
) -> Ask<bool> {
    // A loop: a pattern nests as deep as the text does. The places beneath which it is still to be looked.
    let mut to_look = vec![above.clone()];
    // Each pair of texts once: the candidates of an overloaded name lead to the same pairs, by twice as many places at each level.
    let mut seen = HashSet::new();
    while let Some(above) = to_look.pop() {
        let Some(Written::Pat(p)) = pattern_at(s, f, c.clause, &above, c.call.at)? else {
            continue;
        };
        let r = match call_at(s, c.call, &above)? {
            // (address: borrowed for longer than the set)
            CallAtPlace::Text(r, _) => Some(std::ptr::from_ref(r)),
            CallAtPlace::Blank(_) | CallAtPlace::Undefined => None,
        };
        // (address: the same)
        if !seen.insert((std::ptr::from_ref(p), r)) {
            continue;
        }
        let beneath: Vec<PatPlace<S::T>> = match under_its_name(p) {
            Pat::Con { cons, .. } => {
                let mut places = Vec::new();
                for con in cons {
                    if let Some((declared, i)) = declaration(s, *con, c.call.at)? {
                        let fields = 0..declared.cons[i].fields.len();
                        places.extend(fields.map(|k| above.then(PatStep::Con(*con, k))));
                    }
                }
                places
            }
            Pat::Tuple { parts, labels, .. } => (0..parts.len())
                .map(|k| above.then(labels.step(k)))
                .collect(),
            _ => Vec::new(),
        };
        for place in beneath {
            if let Reads::Other { r, p } = reads(s, f, c, &place)?
                && a_part_by_some_candidate(s, r, p, c.call.at)?
            {
                return Ok(true);
            }
            to_look.push(place);
        }
    }
    Ok(false)
}
