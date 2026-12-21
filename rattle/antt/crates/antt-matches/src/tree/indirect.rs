// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern at an indirect slot (4.7).
//!
//! "A solution or an opening can give a slot a value that is not its own variable: the text then asks
//! for a split at a position whose variable has left Δ, and **no split is made there**." The PATTERN
//! picks the row first, then a head form; the first row that fits is taken.
//!
//! The slots are taken in the order of columns, and at each slot all the clauses alive at once: a
//! slot has one value, so one question answers for them all, and a slot's parts are made once.

use super::cases::spread;
use super::{Alive, clause_at, first_at, has_no_part, held_to_the_fields, is_con, is_tuple};
use crate::judge::{self, Elements, Formed, Head};
use crate::sem::{Asked, At, Con, Premise, Rule, Sem, Sort, Typed, Types, V, Var};
use crate::state::{Parts, Slot, State};

use crate::text::{Function, Pat, PatStep};
use crate::unify;
use crate::why::{HeadKind, Invariant, Made, Why};

/// 4.7, applied to every unsolved constraint at an indirect slot, and to those that it makes in
/// their stead, until each stands at a direct slot. `None`: they all do.
///
/// `Some((w, at))` is row 6: a constructor pattern, at `at`, has met a component of the live variable
/// w, which is to be opened as a node of the tree. The rule is then applied again at the node beneath,
/// where every slot holds its new value. What this call has done so far stands in `st` and `alive`.
pub(crate) fn indirect<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &mut State<S::T>,
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, Option<(Var<S>, At<S>)>> {
    loop {
        let met = st.label.in_order().into_iter().find(|&slot| {
            st.label.row(slot).own.is_none()
                && alive.iter().any(|a| a.open_at(slot).next().is_some())
        });
        let Some(slot) = met else {
            return Ok(None);
        };
        // (a tuple of no part asks nothing here)
        (alive.iter_mut()).for_each(|a| drop(a.take(slot, has_no_part)));
        let Some(at) = (alive.iter()).find_map(|a| a.open_at(slot).next().map(Pat::at)) else {
            continue;
        };
        let held = st.label.brought_up(s, slot);
        let (value, ty) = st.carried(held, s, at)?;
        // A dimension has no type (3.5), and no rule makes a dimension's slot indirect: a pattern at one
        // is refused at its direct slot (15.5 (a)).
        let t = Typed {
            value,
            ty: ty.unwrap_or(value),
        };
        if let Some(at) = first_at(alive, slot, is_tuple) {
            tuples(s, st, slot, t, at, alive)?;
        }
        if let Some(at) = first_at(alive, slot, is_con)
            && let Some(w) = constructors(s, f, st, slot, t, at, alive)?
        {
            return Ok(Some((w, at)));
        }
    }
}

/// Rows 1 and 2: the tuple patterns at `slot`, whose value is t : A. Only A's head form is asked:
/// "Nothing is opened, also where t IS a live variable".
fn tuples<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    slot: Slot,
    t: Typed<V<S>>,
    at: At<S>,
    alive: &mut [Alive<S::T>],
) -> Made<S, ()> {
    let by = Asked::new(Rule::IndirectSlot, Premise::TypeHead);
    let written = alive.iter().flat_map(|a| a.open_at(slot)).collect();
    let Formed::Record { fields, tele, .. } =
        held_to_the_fields(s, st, (None, t), (by, at), written)?
    else {
        unreachable!("it has said yes of a record type")
    };
    // Row 1: `t.fⱼ /? pⱼ`, each at a new, indirect slot.
    let mut values = Vec::new();
    let mut parts = Vec::new();
    for &field in &fields {
        let ty = s.tele_type(&tele, &values);
        let ty = st.asked(
            ty,
            s,
            Asked::new(Rule::IndirectSlot, Premise::Carrying),
            &[t],
            at,
        )?;
        let value = s.project(t.value, field);
        let value = st.asked(
            value,
            s,
            Asked::new(Rule::IndirectSlot, Premise::Carrying),
            &[t],
            at,
        )?;
        values.push(value);
        parts.push(st.label.add_whole(value, Some(ty), None, false));
    }
    st.label.row_mut(slot).parts = Parts::Tuple(parts, unify::labels(s, &fields, at));
    (alive.iter_mut()).for_each(|a| a.hand_on_the_parts(&st.label, slot));
    Ok(())
}

/// Rows 3 to 7: the constructor patterns at `slot`, whose value is t : A. `Some(w)` is row 6.
///
/// "A constructor pattern is met at a data type, which has more than one element or none, so rows 5 and
/// 6 are well defined." That A is one is asked first: at any other head form, and at none, the pattern is refused
/// as 5.1 refuses it at a direct slot. t's own head form is asked at a data type alone (2.3).
fn constructors<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &mut State<S::T>,
    slot: Slot,
    t: Typed<V<S>>,
    at: At<S>,
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, Option<Var<S>>> {
    let not_data = |s: &mut S, st: &State<S::T>, head| {
        let why = Why::NotData {
            x: None,
            scrutinee: t,
            pattern: at,
            head,
        };
        st.refused(s, why, at)
    };
    let by = Asked::new(Rule::IndirectSlot, Premise::TypeHead);
    let (sort, data) = match st.formed(s, t.ty, by, at, |s| not_data(s, st, HeadKind::Stuck))? {
        (Formed::Data { sort, .. }, Elements::MoreThanOne(data)) => (sort, data),
        (head, _) => return Err(not_data(s, st, HeadKind::from(&head)).into()),
    };
    let head = judge::value_head(s, t.value, &data);
    match st.asked(
        head,
        s,
        Asked::new(Rule::IndirectSlot, Premise::ValueHead),
        &[t],
        at,
    )? {
        Head::Con { con, fields } => {
            at_a_constructor(s, f, st, slot, t, sort, at, con, &fields, alive)?;
            Ok(None)
        }
        // Row 5.
        Head::Variable(w) => {
            let own = own_slot_or_this(st, slot, w);
            for a in alive {
                a.send_on(slot, own);
            }
            Ok(None)
        }
        // Row 6.
        Head::Component { of, .. } => Ok(Some(of)),
        // Row 7. 2.3's `con` is a point constructor, so a path constructor's value answers *other*.
        Head::Other => {
            let why = Why::Inaccessible {
                slot: t,
                pattern: at,
            };
            Err(st.refused(s, why, at).into())
        }
    }
}

/// Rows 3 and 4: t's head form is `c ā`, at the data type `sort`.
fn at_a_constructor<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &mut State<S::T>,
    slot: Slot,
    t: Typed<V<S>>,
    sort: Sort<S>,
    at: At<S>,
    c: Con<S>,
    fields: &[Typed<V<S>>],
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, ()> {
    // c's declaration: row 3 reads from it which of c's fields are implicit.
    let declared = s.declared(sort, at);
    let declared = st.asked(
        declared,
        s,
        Asked::new(Rule::IndirectSlot, Premise::Declared),
        &[t],
        at,
    )?;
    // A value whose head form is the constructor c stands at c's data type (2.3): anything else is antt's own fault.
    let Some((_, decl)) = declared.con(c) else {
        return Err(st.broken(s, Invariant::Slots, at).into());
    };
    // Row 4: "the clause is **not alive** in this case". A clause that is no copy is alive on no other path, so it
    // now reaches no leaf, and 4.9 refuses it. A pattern none of whose candidates is the type's is told as at a
    // split (18.7).
    for a in alive.iter() {
        for pat in a.open_at(slot) {
            let Pat::Con {
                cons, at: pat_at, ..
            } = pat
            else {
                continue;
            };
            if cons.contains(&c) {
                continue;
            }
            let why = match declared.pick(cons) {
                Some(_) if a.is_a_copy() => continue,
                Some(_) => Why::Unreachable {
                    clause: clause_at(f, a.clause),
                    case: Box::new(st.label_now(s, *pat_at)?),
                    refuted_by: None,
                    step: None,
                    dropped_by: vec![t],
                },
                None => Why::WrongConstructor {
                    candidates: cons.clone(),
                    place: *pat_at,
                    family: sort,
                    ty: t.ty,
                },
            };
            return Err(st.refused(s, why, *pat_at).into());
        }
    }
    let another = |pat: &Pat<S::T>| matches!(pat, Pat::Con { cons, .. } if !cons.contains(&c));
    alive.retain(|a| !a.open_at(slot).any(another));
    // Row 3: `āⱼ /? pⱼ`, each at a new, indirect slot.
    let parts: Vec<Slot> = (fields.iter().zip(&decl.fields))
        .map(|(field, d)| (st.label).add_whole(field.value, Some(field.ty), None, d.implicit))
        .collect();
    st.label.row_mut(slot).parts = Parts::Con(c, parts.clone());
    for a in alive {
        for (pat, place) in a.take(slot, is_con) {
            if let Pat::Con {
                cons,
                explicit,
                named,
                at: pat_at,
            } = &pat
            {
                let nth = cons.iter().position(|con| *con == c).unwrap_or(0);
                let written = spread(s, &st.label, decl, nth, explicit, named, *pat_at)?;
                for (k, (&part, pat)) in parts.iter().zip(written).enumerate() {
                    a.constrain(part, pat, place.then(PatStep::Con(c, k)));
                }
            }
        }
    }
    Ok(())
}

/// Row 5: w's own slot, which is direct. A variable with no slot of its own (an index variable of a
/// `rec` node; a component that 8.2 opened) takes as its own the leftmost slot among those at which a
/// clause alive has a constructor pattern that row 5 sends to it at this node.
///
/// That is the slot at hand, since [`indirect`] takes the slots from the left; no other slot is asked
/// what it holds (2.10).
fn own_slot_or_this<T: Types>(st: &mut State<T>, at_hand: Slot, w: T::Var) -> Slot {
    st.label.slot_of(w).unwrap_or_else(|| {
        st.label.row_mut(at_hand).own = Some(w);
        at_hand
    })
}
