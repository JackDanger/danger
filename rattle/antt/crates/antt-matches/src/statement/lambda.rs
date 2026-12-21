// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Λ, the telescope of a clause's statement (13.2), held as a [`State`] from which nothing leaves (13.4).
//!
//! `delta` is ALL of Λ, live and dead, in Λ's order; [`State::dead`] lists the dead. While a constructor pattern's
//! equations are taken they stand at `delta`'s end, after the pattern's fields, as entries like a tree's. They are no
//! binders of Λ: no binder is typed over one, because the binder of the pattern in hand stays live until the
//! pattern's own solution (13.3, 3), and each has left by the time that Λ is read off.
//!
//! So "lives before" is asked in Λ's order with ρ copying every binder from w on, live or dead (13.4, 3), by the
//! very functions that ask it of a tree's state: they go by position in `delta`. What differs is the change of
//! state, and that is [`bind_again`].
//!
//! **σ̂ goes by places** (13.2): every binder stands for one place of the clause's patterns, or for one entry of Λᵍ,
//! and is sent to the value that the label has there ([`value_at`], [`sigma_hat`]).

use std::rc::Rc;

use crate::judge::Formed;
use crate::sem::{Ask, Asked, At, Bound, Hint, Premise, Rule, Sem, Typed, Types, V, Var};
use crate::state::{
    BoundAgain, Cube, Entry, Equation, FieldNow, Label, Role, Slot, State, Variable,
};
use crate::text::{PatPlace, PatStep};
use crate::why::{Invariant, Made};

/// [`State::bind_again`] in a statement (13.4, items 5 and 6): **nothing leaves Λ.**
///
/// 1. Each entry of `xi` (keys, in Λ's order), live or dead, gets a copy, at its type under `puts` and the copies
///    made so far. No binder is asked whether its type changes.
/// 2. Each binder listed in `leave` is dead from now on. It keeps its place and its type. Its slot turns indirect,
///    and if it was an unsolved field of the case in hand, that field is solved.
/// 3. The copies are appended at the end, in order. A live binder's copy takes over the place (the slot, the
///    case's field), and the old binder is dead; a dead binder's copy is dead.
/// 4. The whole substitution goes through what is read under σ̂: the equations' sides, the goal, every slot's value.
///    **The type of a binder that stands already is left as it is:** every name that it spells is bound before it.
///
/// An equation is no binder of Λ (13.4, 2): one that is listed in `leave` does leave, and one in `xi` is bound
/// again as in a tree, with nothing left behind.
pub(crate) fn bind_again<S: Sem>(
    st: &mut State<S::T>,
    s: &mut S,
    mut puts: Vec<(Var<S>, V<S>)>,
    leave: &[Var<S>],
    xi: &[Var<S>],
    by: Asked,
) -> Ask<BoundAgain<S::T>> {
    let in_xi = |e: &Entry<S::T>| xi.contains(&e.key());
    let old: Vec<Entry<S::T>> = st.delta.iter().filter(|e| in_xi(e)).cloned().collect();
    let mut new: Vec<Entry<S::T>> = Vec::with_capacity(old.len());
    for entry in &old {
        match entry {
            Entry::Variable(v) => {
                let so_far = s.bind(&puts);
                let ty = s.under_type(v.bound.ty, &so_far)?;
                let bound = Bound::fresh(s, ty, Hint::Like(v.bound.var));
                puts.push((v.bound.var, bound.value));
                new.push(Entry::Variable(Variable { bound, ..v.clone() }));
            }
            Entry::Cube(c) => {
                let hints: Vec<Hint<S::T>> = c.dims.iter().map(|d| Hint::Like(d.0)).collect();
                let dims = s.fresh_dims(&hints);
                puts.extend(c.dims.iter().zip(&dims).map(|(was, new)| (was.0, new.1)));
                new.push(Entry::Cube(Cube {
                    dims,
                    copied_by: Some(by),
                    ..c.clone()
                }));
            }
        }
    }
    let rho = s.bind(&puts);

    // What is read under σ̂. (An equation that is neither bound again nor leaves keeps its binder.)
    let leaves = |e: &Entry<S::T>| leave.iter().any(|x| e.binds(*x));
    for entry in &mut new {
        if let Entry::Variable(v) = entry
            && let Role::Equation(e) = &mut v.role
        {
            carry(s, e, &rho)?;
        }
    }
    for entry in &mut st.delta {
        if in_xi(entry) || leaves(entry) {
            continue;
        }
        if let Entry::Variable(v) = entry
            && let Role::Equation(e) = &mut v.role
        {
            v.bound.ty = s.under_type(v.bound.ty, &rho)?;
            carry(s, e, &rho)?;
        }
    }
    st.goal = s.under_type(st.goal, &rho)?;
    // (in a statement every slot is brought up to date at every step: a walk is as long as one clause's patterns are deep)
    let rho = Rc::new(rho);
    st.label.trail.push(rho.clone());
    for slot in 0..st.label.rows.len() {
        st.label.brought_up(s, Slot(slot as u32))?;
    }

    // Who is dead, and who stands for what.
    for x in leave {
        let_go(st, *x);
    }
    for (was, now) in old.iter().zip(&new) {
        if is_an_equation(was) {
            continue;
        }
        let was_dead = st.is_dead(was.key());
        for (x, copy) in binders(was).into_iter().zip(binders(now)) {
            if was_dead {
                st.dead.push(copy);
            } else {
                hand_over(st, x, copy);
                st.dead.push(x);
            }
        }
    }
    st.delta
        .retain(|e| !(is_an_equation(e) && (in_xi(e) || leaves(e))));
    st.delta.extend(new.iter().cloned());
    Ok(BoundAgain { old, new, rho })
}

/// An equation's T and its two sides, through a substitution.
fn carry<S: Sem>(s: &mut S, e: &mut Equation<S::T>, rho: &crate::sem::Rho<S::T>) -> Ask<()> {
    e.ty = s.under_type(e.ty, rho)?;
    for side in [&mut e.target, &mut e.scrutinee] {
        side.value = s.under(side.value, rho)?;
        side.ty = s.under_type(side.ty, rho)?;
    }
    Ok(())
}

/// x is solved, split or opened: it is dead, unless it is an equation, which is no binder of Λ.
fn let_go<T: Types>(st: &mut State<T>, x: T::Var) {
    let equation = (st.delta.iter()).any(|e| e.binds(x) && is_an_equation(e));
    if equation {
        return;
    }
    for row in &mut st.label.rows {
        if row.own == Some(x) {
            row.own = None;
        }
    }
    if let Some(case) = &mut st.case {
        for field in &mut case.fields {
            field.for_each_var(&mut |f| {
                if f.holds(x) {
                    *f = FieldNow::Solved;
                }
            });
        }
    }
    st.dead.push(x);
}

/// A live binder's copy takes over the place: its slot, and its field of the case in hand.
fn hand_over<T: Types>(st: &mut State<T>, was: T::Var, copy: T::Var) {
    for row in &mut st.label.rows {
        if row.own == Some(was) {
            row.own = Some(copy);
        }
    }
    if let Some(case) = &mut st.case {
        for field in &mut case.fields {
            field.for_each_var(&mut |f| match f {
                FieldNow::Unsolved(x) | FieldNow::Spared(x) if *x == was => *x = copy,
                _ => {}
            });
        }
    }
}

pub(super) fn is_an_equation<T: Types>(entry: &Entry<T>) -> bool {
    matches!(
        entry,
        Entry::Variable(Variable {
            role: Role::Equation(_),
            ..
        })
    )
}

/// An entry's binders: a variable's one, a cube's dimensions.
pub(super) fn binders<T: Types>(entry: &Entry<T>) -> Vec<T::Var> {
    match entry {
        Entry::Variable(v) => vec![v.bound.var],
        Entry::Cube(c) => c.dims.iter().map(|d| d.0).collect(),
    }
}

// ---------------------------------------------------------------------------------------------
// 13.2: places
// ---------------------------------------------------------------------------------------------

/// Whether `place` is `prefix`, or lies beneath it.
pub(super) fn begins_with<T: Types>(place: &PatPlace<T>, prefix: &PatPlace<T>) -> bool {
    place.column == prefix.column && place.path.starts_with(&prefix.path)
}

/// Whether the two are one place.
pub(super) fn same_place<T: Types>(a: &PatPlace<T>, b: &PatPlace<T>) -> bool {
    a.path.len() == b.path.len() && begins_with(a, b)
}

/// What a binder of Λ stands for (13.2).
pub(super) enum StandsFor<T: Types> {
    /// A place of the clause's patterns, or a component beneath one.
    Place(PatPlace<T>),
    /// An entry of Λᵍ, by its number in the order of the bringing in (15.4), and which of its dimensions.
    BroughtIn(u32, usize),
}

/// Every binder of Λ, live and dead, in Λ's order, with what it stands for. None: a binder stands for nothing, which
/// is antt's own fault.
pub(super) fn all_binders<T: Types>(st: &State<T>) -> Option<Vec<(T::Var, StandsFor<T>)>> {
    let mut all = Vec::new();
    for entry in &st.delta {
        let brought_in = entry.brought_in();
        let places: Vec<Option<PatPlace<T>>> = match entry {
            Entry::Variable(v) => vec![v.place.clone()],
            Entry::Cube(c) => c.places.clone(),
        };
        for (k, (x, place)) in binders(entry).into_iter().zip(places).enumerate() {
            all.push((
                x,
                match (place, brought_in) {
                    (Some(place), _) => StandsFor::Place(place),
                    (None, Some(nth)) => StandsFor::BroughtIn(nth, k),
                    (None, None) => return None,
                },
            ));
        }
    }
    Some(all)
}

/// The value that a label has at a place (13.2). `places` is the clause's own list of which slot each place of its
/// patterns has got ([`crate::tree::Alive::places`]). A place that is no pattern's is a component that 8.2 or 4.7 has
/// opened beneath one: its value is the projection, field by field, of the value at the last place above it
/// that a pattern has. `st` is the state whose label it is, for a refusal's sake.
pub(super) fn value_at<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    places: &[(PatPlace<S::T>, Slot)],
    place: &PatPlace<S::T>,
    at: At<S>,
) -> Made<S, V<S>> {
    let label: &Label<S::T> = &st.label;
    // (A column has its slot from the start, also an implicit one that the clause does not write.)
    let Some(column) = label.columns.get(place.column) else {
        return Err(st.broken(s, Invariant::Slots, at).into());
    };
    let column = (PatPlace::column(place.column), *column);
    let (known, slot) = places
        .iter()
        .filter(|(known, _)| begins_with(place, known))
        .max_by_key(|(known, _)| known.path.len())
        .unwrap_or(&column);
    let (mut value, mut ty) = st.carried(label.read(s, *slot), s, at)?;
    for step in &place.path[known.path.len()..] {
        // (What was opened stands at a record type, and a head form that shows is kept: 2.9.)
        let (PatStep::Tuple(k, _), Some(record)) = (step, ty) else {
            return Err(st.broken(s, Invariant::Slots, at).into());
        };
        let by = Asked::new(Rule::Statement, Premise::TypeHead);
        let no_record = |s: &mut S| st.broken(s, Invariant::Slots, at);
        let Formed::Record { fields, tele, .. } = st.formed(s, record, by, at, no_record)?.0 else {
            return Err(no_record(s).into());
        };
        if *k >= fields.len() {
            return Err(no_record(s).into());
        }
        let whole = Typed { value, ty: record };
        let next = (|| {
            let mut earlier = Vec::new();
            for f in &fields[..*k] {
                earlier.push(s.project(value, *f)?);
            }
            Ok((s.project(value, fields[*k])?, s.tele_type(&tele, &earlier)?))
        })();
        let by = Asked::new(Rule::Statement, Premise::Carrying);
        let (part, part_ty) = st.asked(next, s, by, &[whole], at)?;
        (value, ty) = (part, Some(part_ty));
    }
    Ok(value)
}

/// The present value of an entry of Λᵍ, or of Δᵍ: that of the live entry with its number (15.4).
pub(super) fn brought_in_now<T: Types>(st: &State<T>, nth: u32, dim: usize) -> Option<T::V> {
    let entry = (st.delta.iter()).find(|e| e.brought_in() == Some(nth) && !st.is_dead(e.key()))?;
    match entry {
        Entry::Variable(v) => Some(v.bound.value),
        Entry::Cube(c) => c.dims.get(dim).map(|d| d.1),
    }
}

/// σ̂ : Λ → Λ (13.2), as what it puts: each DEAD binder to the value of its place under σ. A live binder is its
/// place's value, and is left out.
pub(super) fn sigma_hat<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    places: &[(PatPlace<S::T>, Slot)],
    at: At<S>,
) -> Made<S, Vec<(Var<S>, V<S>)>> {
    // (a leaf's own state has no dead binder; and its hypotheses stand for no place)
    if st.dead.is_empty() {
        return Ok(Vec::new());
    }
    let Some(all) = all_binders(st) else {
        return Err(st.broken(s, Invariant::Slots, at).into());
    };
    let mut puts = Vec::new();
    for (x, stands_for) in all {
        if !st.is_dead(x) {
            continue;
        }
        let value = match stands_for {
            StandsFor::Place(place) => value_at(s, st, places, &place, at)?,
            StandsFor::BroughtIn(nth, dim) => match brought_in_now(st, nth, dim) {
                Some(value) => value,
                None => return Err(st.broken(s, Invariant::Slots, at).into()),
            },
        };
        puts.push((x, value));
    }
    Ok(puts)
}
