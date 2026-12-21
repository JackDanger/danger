// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The opening at a node of the tree (8.1): what the text owes, and where the clauses go. The change
//! of state is [`crate::unify::open`]'s, which 8.2 shares; the term is [`crate::lower::opening`]'s.
//!
//! A record's variable is opened in the tree in two places only (8.3): at a tuple pattern at a direct
//! slot, where 4.5 puts the node; and where a constructor pattern meets a component of it (4.7, row 6).

use std::rc::Rc;

use super::{Alive, is_labeled, node};
use crate::judge::Formed;
use crate::sem::{Asked, At, MayWrite, Premise, Rule, Sem, Tm, Typed, V, Var};
use crate::state::{Fields, NodeKind, NodeRecord, Part, State};

use crate::text::{Function, Pat, Unserved};
use crate::why::{HeadKind, Made, Misfit, Why};
use crate::{faces, judge, lower, split, unify};

/// `open x { tree }` (8.1). `at` is the pattern on whose account x is opened.
///
/// Premises, in this order: T's head form is a record type, which each pattern at x's slot fits; the type of every variable after x that stays lives before x (15.2); G is
/// a Kan type (15.4), which [`crate::unify::open`] asks after the node is recorded. Then x leaves
/// Δ, the components stand where x stood, everything goes through `[⟨c̄⟩/x]`, and every clause alive
/// goes into the one case.
pub(super) fn open<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    mut st: State<S::T>,
    x: Var<S>,
    at: At<S>,
    mut alive: Vec<Alive<S::T>>,
    unserved: Unserved,
) -> Made<S, Tm<S>> {
    let by = |premise| Asked::new(Rule::Opening, premise);
    let position = st.position(x).expect("the variable to be opened is live");
    let x_typed = st.variable(x).expect("it is a variable").bound.typed();
    let slot = st.label.slot_of(x);

    let written: Vec<_> = (slot.into_iter())
        .flat_map(|slot| alive.iter().flat_map(move |a| a.open_at(slot)))
        .collect();
    let by_labels = written.iter().any(|p| is_labeled(p));
    let asked = (by(Premise::TypeHead), at);
    let head = held_to_the_fields(s, &st, (Some(x), x_typed), asked, written)?;
    let place = st.variable(x).and_then(|x| x.place.clone());
    let fields = match (head, place, slot) {
        (
            Formed::Record {
                declared: Some((record, _)),
                ..
            },
            Some(place),
            Some(slot),
        ) if by_labels => Some(Rc::new(Fields {
            place,
            slot,
            rest_on: s.fields_rest_on(record),
        })),
        _ => None,
    };

    let stays = judge::what_stays(s, &st, x, by(Premise::Stays), &st.copy_from(x, None, &[]));
    let stays = match st.asked(stays, s, by(Premise::Stays), &[x_typed], at)? {
        Ok(stays) => stays,
        Err((entry, no)) => {
            let entry = &st.delta[st.position(entry.var).expect("what stays is live")];
            let why = Why::StaysOver {
                entry: st.tell(entry),
                not_before: Box::new(no.told(&st)),
            };
            return Err(st.refused(s, why, at).into());
        }
    };

    // 3.5: the node is recorded before x leaves Δ, with the telescope and the label as they stand.
    // Once x is opened (8.1), c̄ stand at `position..`, and their rows are appended to the telescope.
    let record = NodeRecord {
        kind: NodeKind::Opening(fields),
        at,
        telescope: split::telescope(&st, position, &[]),
        columns: st.columns_now(),
    };
    s.holds(record.weight());
    let record = st.record_node(record);

    s.scope(|s| {
        let opening = unify::open(s, &mut st, x, stays, true, by(Premise::Carrying), at)?;
        for k in 0..opening.parts().components.len() {
            let rows = split::present(&st.label, &st.delta[position + k], Part::Component(k));
            st.node_mut(record).telescope.extend(rows);
        }
        // 8.1: a clause that writes the tuple at x's slot hands its parts to the components' slots. One
        // that writes a name or a blank there needs nothing done here.
        if let Some(slot) = slot {
            (alive.iter_mut()).for_each(|a| a.hand_on_the_parts(&st.label, slot));
        }
        let rebound = &opening.parts().rebound;
        let start = faces::any_has_a_face(rebound).then(|| st.copied(s));
        let label = st.label.copied(s);
        let rest = node(s, f, st, alive, unserved)?;
        let rest = match start {
            Some(start) => faces::check_each(s, &start, rebound, rest, at)?,
            None => rest,
        };
        let term = lower::opening(s, &opening, rest);
        let lowering = Asked::new(Rule::Lowering, Premise::Emission);
        Ok(label.asked(term, s, lowering, &[x_typed], at)?)
    })
}

/// What the patterns `written` at a slot owe to its type (8.1; 4.7, rows 1 and 2; 13.3, 4): the head form is a record type; a tuple stands at a × type
/// of its arity; a record's pattern names each field once, or with `..` at most once, where the declaration lets it. `x`: the slot's own variable. `at`: the text on whose account the type is asked.
pub(crate) fn held_to_the_fields<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    (x, slot): (Option<Var<S>>, Typed<V<S>>),
    (by, at): (Asked, At<S>),
    written: Vec<&Pat<S::T>>,
) -> Made<S, Formed<S::T>> {
    let no_record = |s: &mut S, head, pattern, labeled| {
        let why = Why::ExpectedRecord {
            x: x.map(|x| st.told_of(x)),
            slot,
            pattern,
            head,
            labeled,
        };
        st.refused(s, why, pattern)
    };
    let labeled = (written.iter().find(|p| super::is_tuple(p))).is_some_and(|p| is_labeled(p));
    let (head, _) = st.formed(s, slot.ty, by, at, |s| {
        no_record(s, HeadKind::Stuck, at, labeled)
    })?;
    let Formed::Record {
        fields, declared, ..
    } = &head
    else {
        return Err(no_record(s, HeadKind::from(&head), at, labeled).into());
    };
    let its = unify::labels(s, fields, at);
    for pat in written {
        let Pat::Tuple { parts, labels, at } = pat else {
            continue;
        };
        let Some(named) = labels.written() else {
            // Other fields than a × type's go by their labels, in whatever order they stand, and a tuple's parts go by their places.
            if !parts.is_empty() && (declared.is_some() || its.written().is_some()) {
                return Err(no_record(s, HeadKind::from(&head), *at, false).into());
            }
            if parts.len() != fields.len() {
                let why = Why::TupleArity {
                    x: x.map(|x| st.told_of(x)),
                    slot,
                    pattern: *at,
                    found: parts.len() as u32,
                    wanted: fields.len() as u32,
                };
                return Err(st.refused(s, why, *at).into());
            }
            continue;
        };
        let label_at = |k: usize| labels.part(named, its.step(k)).map(|it| it.1);
        let may: Vec<MayWrite> = (0..fields.len())
            .map(|k| match declared {
                Some((record, _)) => s.may_write(*record, k, label_at(k)),
                None => MayWrite::APattern,
            })
            .collect();
        let hidden = (0..fields.len()).filter(|k| may[*k] == MayWrite::Nothing);
        let named_hidden = (hidden.clone()).find_map(|k| Some((fields[k], label_at(k)?)));
        let hidden: Vec<_> = hidden.map(|k| fields[k]).collect();
        let left_out = (0..fields.len()).find(|k| label_at(*k).is_none());
        // (as many labels as fields, and none left out: no label is stray or stands twice)
        let in_doubt =
            || (0..named.len()).filter(|_| left_out.is_some() || named.len() != fields.len());
        let again = in_doubt().find(|k| named[..*k].iter().any(|it| it.0 == named[*k].0));
        let stray = in_doubt().find(|k| its.part(fields, labels.step(*k)).is_none());
        let no_blank = |k: &usize| {
            let part = labels.part(parts, its.step(*k));
            may[*k] == MayWrite::ABlank && !matches!(part, None | Some(Pat::Blank { .. }))
        };
        let (misfit, pattern) = match (declared, again, stray, left_out) {
            (Some((record, _)), ..) if !hidden.is_empty() && !labels.rest() => {
                (Misfit::Hidden(*record, hidden), *at)
            }
            (Some((record, _)), ..) if let Some((field, label)) = named_hidden => {
                (Misfit::NamesAHiddenOne(*record, field), label)
            }
            (_, Some(k), ..) => (Misfit::Twice(named[k].0), named[k].1),
            (_, _, Some(k), _) => (Misfit::NoSuchField(named[k].0), named[k].1),
            (.., Some(k)) if !labels.rest() => (Misfit::LeftOut(fields[k]), *at),
            _ => match (0..fields.len()).find(no_blank) {
                Some(k) => (
                    Misfit::TakesImplicits(fields[k]),
                    label_at(k).unwrap_or(*at),
                ),
                None => continue,
            },
        };
        let why = Why::LabelsDoNotFit {
            slot,
            pattern,
            fields: fields.clone(),
            misfit,
        };
        return Err(st.refused(s, why, pattern).into());
    }
    Ok(head)
}
