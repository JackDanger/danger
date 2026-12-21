// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refute (7.4): conflict and cycle. Either closes the case: its outcome is *refuted* (5.3).

use std::rc::Rc;

use super::{InHand, Sides, after_the_equation, what_stays};
use crate::deriv::{Conflict, ConflictParts, Cycle, CycleLayer, CycleParts, DataHead, Frame, Step};
use crate::judge::{self, AllStay, Head, LivesBefore, MoreThanOne};
use crate::sem::{
    Ask, Asked, Con, Declared, Open, Premise, Rule, Sem, Side, TypeHead, Typed, Types, V, Var,
};
use crate::state::State;
use crate::why::Made;

const RULE: Rule = Rule::Refute;

/// T's head form, if it is a data type Y in whose signature no constructor is a path constructor: the first half of the
/// guards of 7.4 and of 7.7, read from the declaration.
pub(super) fn data_with_no_path<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    rule: Rule,
) -> Made<S, Option<(DataHead<S::T>, Rc<Declared<S::T>>)>> {
    let TypeHead::Data {
        sort, levels, ps, ..
    } = head
    else {
        return Ok(None);
    };
    let ty = Typed::a_type(hand.q.equation.ty);
    let declared = st.asked(
        s.declared(*sort, hand.at),
        s,
        Asked::new(rule, Premise::Declared),
        &[ty],
        hand.at,
    )?;
    if declared.paths_in_the_signature {
        return Ok(None);
    }
    let data = DataHead {
        sort: *sort,
        levels: levels.clone(),
        ps: ps.clone(),
        // T's own level, which the equation carries (3.6, 9.5).
        level: hand.q.equation.level,
    };
    Ok(Some((data, declared)))
}

/// ī of `Y ps ī`.
pub(super) fn indices_of<T: Types>(head: &TypeHead<T>) -> Vec<T::V> {
    match head {
        TypeHead::Data { indices, .. } => indices.iter().map(|i| i.value).collect(),
        _ => Vec::new(),
    }
}

/// Refute (7.4). The two guards exclude each other: two heads against a side that is a variable
/// (7.11).
pub(super) fn refute<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    sides: &mut Sides<S::T>,
) -> Made<S, Option<Step<S::T>>> {
    let Some((data, declared)) = data_with_no_path(s, st, hand, head, RULE)? else {
        return Ok(None);
    };
    let plain = declared.no_confusion == Open::Open;
    let target = sides.head(s, st, hand, Side::Target, RULE)?;
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    match (&*target, &*scrutinee) {
        (Head::Con { con: c, .. }, Head::Con { con: d, .. }) if c != d => {
            let (frame, stays) = premises(s, st, hand)?;
            let parts = ConflictParts {
                q: hand.q.clone(),
                data,
                heads: (*c, *d),
                indices: (!plain).then(|| indices_of(head)),
                frame,
            };
            Ok(Some(Step::Conflict(Conflict::new(stays, parts))))
        }
        _ if !plain => Ok(None),
        (Head::Variable(x), Head::Con { con, fields }) => {
            let at = &sides.at;
            cycle(
                s,
                st,
                hand,
                data,
                &declared,
                at,
                Side::Target,
                *x,
                *con,
                fields,
            )
        }
        (Head::Con { con, fields }, Head::Variable(x)) => cycle(
            s,
            st,
            hand,
            data,
            &declared,
            &sides.at,
            Side::Scrutinee,
            *x,
            *con,
            fields,
        ),
        _ => Ok(None),
    }
}

/// What both terms need: `Π Ξ. G`, Ξ being every movable entry after q; and 15.2's premise, with q in
/// hand. No state is left, so nothing is bound again and no witness is wanted.
fn premises<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
) -> Made<S, (Frame<S::T>, AllStay<S::T>)> {
    let goal_level = hand.goal_level(s, st, RULE)?;
    let (xi, from) = after_the_equation(st, hand);
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;
    let frame = Frame {
        xi: st.entries(&xi),
        goal: st.goal,
        goal_level,
    };
    Ok((frame, stays))
}

/// The cycle (7.4). *Guard:* Y has a `Below`; one side IS a live variable x of Δ; the search from the
/// other side, `con fields`, finds x. `side` is the side on which x stands.
fn cycle<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    data: DataHead<S::T>,
    declared: &Declared<S::T>,
    at: &MoreThanOne<S::T>,
    side: Side,
    x: Var<S>,
    con: Con<S>,
    fields: &[Typed<V<S>>],
) -> Made<S, Option<Step<S::T>>> {
    let Some(position) = st.position(x) else {
        return Ok(None);
    };
    if declared.below != Open::Open || declared.mutual() {
        return Ok(None);
    }
    // The search asks "lives before x" in a GUARD, whose "no" must refuse nothing. So its copy takes every
    // entry from x on, including what stays. A final segment always has a well-typed copy (6.1), so no
    // premise is asked here. A field that names something that stays gets a "no", and the search goes by
    // its head form.
    let from = judge::whole_from(st, st.delta[position].key());
    let guard = Asked::new(RULE, Premise::Guard);
    let mut search = Search {
        declared,
        at,
        x,
        from: &from,
        passed_over: Vec::new(),
    };
    let Found::At(mut path) = st.asked(
        search.among_the_fields_of(s, con, fields),
        s,
        guard,
        fields,
        hand.at,
    )?
    else {
        return Ok(None);
    };
    // The search gives the innermost layer first; `CycleParts` takes the outermost first.
    path.reverse();
    let passed_over = search.passed_over;
    let (frame, stays) = premises(s, st, hand)?;
    let parts = CycleParts {
        q: hand.q.clone(),
        data,
        side,
        x,
        path,
        frame,
    };
    Ok(Some(Step::Cycle(Cycle::new(stays, passed_over, parts))))
}

/// 7.4's search.
struct Search<'a, S: Sem> {
    declared: &'a Declared<S::T>,
    /// T, which is Y: a data type, so it has more than one element.
    at: &'a MoreThanOne<S::T>,
    x: Var<S>,
    from: &'a AllStay<S::T>,
    passed_over: Vec<LivesBefore<S::T>>,
}

/// What a search from a value with a head constructor comes to.
enum Found<S: Sem> {
    /// x, at the end of this way, the innermost layer first.
    At(Vec<CycleLayer<S::T>>),
    /// The fields ran out.
    Nowhere,
    /// A direct recursive field that does not live before x, is no live variable of Δ and has no head constructor,
    /// or a head constructor that is not Y's, has ended the whole search (7.4).
    Ended,
}

impl<S: Sem> Search<'_, S> {
    /// The direct recursive fields are visited in order, depth first.
    fn among_the_fields_of(
        &mut self,
        s: &mut S,
        con: Con<S>,
        fields: &[Typed<V<S>>],
    ) -> Ask<Found<S>> {
        // The recursion goes as deep as the value does, so the stack is probed.
        s.probe_stack();
        // Y has a `Below`, so it is alone in its signature (18.6, D1): a recursive field stands at Y itself, and a head
        // constructor there is Y's. Were it another's, the guard says no.
        let Some((_, decl)) = self.declared.con(con) else {
            return Ok(Found::Ended);
        };
        for (position, field) in fields.iter().enumerate() {
            let Some(recursive) = decl.fields[position].recursive else {
                continue;
            };
            if recursive.binders > 0 {
                continue;
            }
            // Asked before the head form, so that a literal is not walked to its end. It changes no
            // answer: such a field cannot hold x.
            if let Some(yes) = judge::holds_before(s, *field, self.x, self.from)? {
                self.passed_over.push(yes);
                continue;
            }
            // Built only where it is kept.
            let layer = || CycleLayer {
                con,
                fields: fields.to_vec(),
                position,
                nth: recursive.nth,
            };
            // (A direct recursive field of Y, which has no index, stands at T.)
            match judge::value_head(s, field.value, self.at)? {
                Head::Variable(y) if y == self.x => return Ok(Found::At(vec![layer()])),
                // Another live variable of Δ, or a component of one: it cannot hold x, and conversion and an instance
                // keep the answer. It is passed over.
                Head::Variable(_) | Head::Component { .. } => {}
                Head::Con { con, fields } => match self.among_the_fields_of(s, con, &fields)? {
                    Found::At(mut path) => {
                        path.push(layer());
                        return Ok(Found::At(path));
                    }
                    Found::Nowhere => {}
                    Found::Ended => return Ok(Found::Ended),
                },
                Head::Other => return Ok(Found::Ended),
            }
        }
        Ok(Found::Nowhere)
    }
}

/// For a refusal's words alone (18.3, `ACycleAtNoLiveVariable`): whether one of these fields, or a
/// field of one with a head constructor, converts with `small`. It looks `layers` deep and no deeper,
/// so that a literal is not walked to its end; what it misses is a word of advice.
pub(super) fn holds<S: Sem>(
    s: &mut S,
    fields: &[Typed<V<S>>],
    small: Typed<V<S>>,
    at: &MoreThanOne<S::T>,
    layers: usize,
) -> Ask<bool> {
    // Depth first, as the fields stand; each with how many layers may still be gone down from it.
    let mut to_ask: Vec<(Typed<V<S>>, usize)> = Vec::new();
    if layers > 0 {
        to_ask.extend(fields.iter().rev().map(|field| (*field, layers)));
    }
    while let Some((field, left)) = to_ask.pop() {
        if judge::types_convert(s, field.ty, small.ty)?.is_err() {
            continue;
        }
        if judge::converts(s, field.value, small.value, small.ty)?.is_ok() {
            return Ok(true);
        }
        // (The field's type converts with `small`'s, which is T.)
        if let Head::Con { fields, .. } = judge::value_head(s, field.value, at)? {
            // The fields of the last layer are not asked.
            if left > 1 {
                to_ask.extend(fields.iter().rev().map(|field| (*field, left - 1)));
            }
        }
    }
    Ok(false)
}
