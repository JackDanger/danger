// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a call is served (11.8).

use std::ops::Range;

use super::{at_or_beneath, descent, taken_at};
use crate::judge::{self, Differs, Elements, Formed};
use crate::lower;
use crate::sem::{
    Ask, Bound, Hint, Rho, SegEntry, Segment, Sem, Tm, Typed, Types, V, ValueHead, Var,
};
use crate::state::{
    ColumnThen, Label, NodeKind, NodeRecord, Nodes, Part, Present, Recursion, Served, served_among,
};
use crate::text::{Call, CallArg, PatPlace, PatStep};
use crate::why::{CallAt, Ended, FailedOf, Fault, HeadKind, Invariant, Made, Why, as_asked};

/// How a call is served (11.8, 19.8). Finding a recursive call is the elaborator's; serving it is
/// this crate's.
///
/// `nodes` is the handle that [`crate::sem::Leaf`] gave. `call` is the call as text. `args` are
/// its arguments' values, **one for each column**: an implicit one and a blank at its value, a
/// column that the call leaves out at the variable of its η-expansion (11.1). `applied` are
/// the arguments t̄ of a part `z t̄` of an infinitary field, which no judgment can take out of the
/// part's value; [`super::descends_at`] says where they stand and how many there are.
///
/// **Nothing is settled here.** A stop goes out as it came and no refusal is made of it (11.8's
/// last paragraph); the function keeps no state, and may be called again for the same call.
pub fn serve<S: Sem>(
    s: &mut S,
    nodes: &Nodes<S::T>,
    call: &Call<S::T>,
    args: &[Typed<V<S>>],
    applied: &[Typed<V<S>>],
) -> Ask<Result<Tm<S>, FailedOf<S>>> {
    as_asked(the_calls_term(s, nodes, call, args, applied))
}

/// The node 𝒩 that 11.3 gave the call to.
struct Server<'a, T: Types> {
    record: &'a NodeRecord<T>,
    recursion: &'a Recursion<T>,
    served: &'a Served<T>,
    /// A `rec` node (11.7); otherwise `ind` (11.6).
    rec: bool,
}

fn server<'a, T: Types>(nodes: &'a Nodes<T>, call: &Call<T>) -> Option<Server<'a, T>> {
    nodes.list.iter().find_map(|record| {
        let (recursion, rec) = match &record.kind {
            NodeKind::Ind(recursion) => (recursion, false),
            NodeKind::Rec(recursion) => (recursion, true),
            NodeKind::Split | NodeKind::Opening(_) => return None,
        };
        let served = served_among(&recursion.serves, call.id)?;
        Some(Server {
            record,
            recursion,
            served,
            rec,
        })
    })
}

/// The refusals' common parts.
struct Telling<'a, T: Types> {
    label: &'a Label<T>,
    call: &'a Call<T>,
}

impl<T: Types> Telling<'_, T> {
    fn call(&self) -> CallAt<T> {
        CallAt::of(self.call)
    }

    fn failed<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>) -> FailedOf<S> {
        self.label.refused(s, why, self.call.at)
    }

    fn refused<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>) -> Ended<T, S::Here> {
        self.failed(s, why).into()
    }

    /// The node's record lacks what its maker owes it, or a present value lacks the constructor that
    /// the clause's own pattern has there: antt's own fault (18.4).
    fn fault<S: Sem<T = T>>(&self, s: &mut S) -> FailedOf<S> {
        let fault = Fault::StateBroken {
            invariant: Invariant::Slots,
            state: Vec::new(),
        };
        self.failed(s, Why::Internal(fault))
    }

    /// [`Telling::fault`], as how the call's serving ends.
    fn broken<S: Sem<T = T>>(&self, s: &mut S) -> Ended<T, S::Here> {
        self.fault(s).into()
    }
}

fn row<T: Types>(record: &NodeRecord<T>, part: Part) -> Option<&Present<T>> {
    record.telescope.iter().find(|present| present.part == part)
}

/// 11.8, 2: from the value at the place's column, down along the path: at a step `c.k` by the head
/// form, which must be c, or the call is refused; at a step `.k` by the projection of that label.
fn what_the_call_has<S: Sem>(
    s: &mut S,
    telling: &Telling<'_, S::T>,
    args: &[Typed<V<S>>],
    place: &PatPlace<S::T>,
) -> Made<S, Typed<V<S>>> {
    let Some(mut here) = args.get(place.column).copied() else {
        return Err(telling.broken(s));
    };
    let mut so_far = PatPlace::column(place.column);
    let no_record = |s: &mut S, slot, head| {
        let why = Why::ArgumentOfACallAtNoRecord {
            call: telling.call(),
            value: slot,
            head,
        };
        telling.failed(s, why)
    };
    for step in place.path.iter() {
        here = match *step {
            PatStep::Con(wanted, k) => {
                let no_head = |s: &mut S, path: &PatPlace<S::T>| {
                    let why = Why::CallHasNoHead {
                        call: telling.call(),
                        path: path.clone(),
                        value: here,
                        wanted,
                    };
                    telling.failed(s, why)
                };
                // The step wants a constructor: if the value's type is not a data type, or its form is not yet settled,
                // the call has no head there and is refused without reading the value.
                let (_, Elements::MoreThanOne(data)) =
                    judge::formed_unsettled(s, here.ty, |s| no_head(s, &so_far))??
                else {
                    return Err(no_head(s, &so_far).into());
                };
                match judge::value_head_for_a_call(s, here.value, &data)? {
                    // (A place's step names a field of the constructor's declaration: one that the value lacks
                    // is antt's own fault, not the call's.)
                    ValueHead::Con { con, fields } | ValueHead::PathCon { con, fields }
                        if con == wanted =>
                    {
                        match fields.get(k) {
                            Some(field) => *field,
                            None => return Err(telling.broken(s)),
                        }
                    }
                    _ => return Err(no_head(s, &so_far).into()),
                }
            }
            PatStep::Tuple(..) => {
                let at_none = |s: &mut S| no_record(s, here, HeadKind::Stuck);
                // (The call's earlier arguments can make the type another one than the pattern's.)
                match judge::formed_unsettled(s, here.ty, at_none)??.0 {
                    Formed::Record { fields, tele, .. }
                        if let Some(k) =
                            step.position(fields.len(), |k| s.label_of(fields[k], k)) =>
                    {
                        let mut earlier = Vec::new();
                        for f in &fields[..k] {
                            earlier.push(s.project(here.value, *f)?);
                        }
                        Typed {
                            value: s.project(here.value, fields[k])?,
                            ty: s.tele_type(&tele, &earlier)?,
                        }
                    }
                    head => return Err(no_record(s, here, HeadKind::from(&head)).into()),
                }
            }
        };
        so_far = so_far.then(*step);
    }
    Ok(here)
}

/// 11.8, 6. The term hands on the hypotheses of the nodes above `record` as they are, and each holds only at what its node keeps and at its own part. So θ must fix those:
/// as they stood at `record`, under θ, they are what they are now. The first that is not, with its place.
#[allow(clippy::type_complexity)]
fn moved_under_a_hypothesis<'n, S: Sem>(
    s: &mut S,
    telling: &Telling<'_, S::T>,
    nodes: &'n Nodes<S::T>,
    record: &NodeRecord<S::T>,
    theta: &Rho<S::T>,
) -> Made<S, Option<(Option<&'n PatPlace<S::T>>, Differs<S::T>)>> {
    let trail = &nodes.label.trail;
    let then = row(record, Part::InHand).map_or(0, |y| y.held.made_after());
    let compared = |s: &mut S, called, now, types: Option<(V<S>, V<S>)>| match types {
        Some((of_the_call, ty)) => match judge::types_convert(s, of_the_call, ty)? {
            Ok(_) => judge::converts(s, called, now, ty),
            differ => Ok(differ),
        },
        None => judge::dims_equal(s, called, now),
    };
    for node in (nodes.list.iter()).take_while(|node| !std::ptr::eq(&***node, record)) {
        let (NodeKind::Ind(recursion) | NodeKind::Rec(recursion)) = &node.kind else {
            continue;
        };
        // The recursive fields of the constructor that stands for the node's variable here, if one does.
        let mut recursive = None;
        if let Some(c) = taken_at(&nodes.label, &recursion.place) {
            let declared = s.declared_by(c, telling.call.at)?;
            let (_, decl) = declared.con(c).expect("a constructor of its type");
            let fields = decl.fields.iter().enumerate();
            let fields = fields.filter(|(_, field)| field.recursive.is_some());
            recursive = Some(fields.map(|(k, _)| k).collect::<Vec<usize>>());
        }
        // (a node that serves no call has its hypotheses for faces alone, which the kernel holds: 11.4)
        if recursion.serves.is_empty() || recursive.as_ref().is_some_and(Vec::is_empty) {
            continue;
        }
        let rec = matches!(node.kind, NodeKind::Rec(_));
        for (nth, kept) in node.telescope.iter().enumerate() {
            // (θ sends what `record` keeps to what it is now)
            let still = |it: &Present<S::T>| it.was == kept.was && it.part == Part::Before;
            let by_its_fields = match kept.part {
                Part::Before if record.telescope.get(nth).is_some_and(still) => continue,
                Part::Before => None,
                Part::Field(k) if row(node, Part::Hypothesis(k)).is_some() => None,
                Part::InHand if rec => recursive.as_ref(),
                _ => continue,
            };
            let (was, was_ty) = kept.held.read(s, &trail[..then])?;
            let (called, (now, ty)) = (s.under(was, theta)?, kept.held.read(s, trail)?);
            let of_the_call = was_ty.map(|ty| s.under_type(ty, theta)).transpose()?;
            let mut pairs = vec![(called, now, of_the_call.zip(ty))];
            if let (Some(recursive), Some((of_the_call, ty))) = (by_its_fields, pairs[0].2) {
                let mut fields = |value, ty| -> Made<S, _> {
                    let formed = judge::formed_unsettled(s, ty, |s| telling.fault(s))??;
                    let (_, Elements::MoreThanOne(data)) = formed else {
                        return Err(telling.broken(s));
                    };
                    Ok(judge::value_head_for_a_call(s, value, &data)?)
                };
                // (a type with a `Below` has no path constructor)
                if let (ValueHead::Con { con, fields: a }, ValueHead::Con { con: c, fields: b }) =
                    (fields(called, of_the_call)?, fields(now, ty)?)
                    && con == c
                {
                    let pair = |&k: &usize| (a[k].value, b[k].value, Some((a[k].ty, b[k].ty)));
                    pairs = recursive.iter().map(pair).collect();
                }
            }
            for (called, now, types) in pairs {
                if let Err(differs) = compared(s, called, now, types)? {
                    return Ok(Some((kept.place.as_ref(), differs)));
                }
            }
        }
    }
    Ok(None)
}

/// Whether a column's value, as it stood at the node, hangs on nothing that the node binds again.
fn is_kept<S: Sem>(s: &mut S, telescope: &[Present<S::T>], column: ColumnThen<S::T>) -> Ask<bool> {
    let mut entries = Vec::new();
    for row in telescope {
        if matches!(row.part, Part::Reach | Part::InHand | Part::After) {
            let (var, itself) = (row.was, s.var(row.was));
            let value = s.eval(&itself)?;
            entries.push(match row.was_ty {
                Some(ty) => SegEntry::Variable(Bound { var, value, ty }),
                None => SegEntry::Cube(vec![(var, value)]),
            });
        }
    }
    let Some(ty) = column.ty else {
        return Ok(false);
    };
    let value = column.value;
    judge::converts_with_its_copy(s, Typed { value, ty }, &Segment { entries })
}

fn the_calls_term<S: Sem>(
    s: &mut S,
    nodes: &Nodes<S::T>,
    call: &Call<S::T>,
    args: &[Typed<V<S>>],
    applied: &[Typed<V<S>>],
) -> Made<S, Tm<S>> {
    let telling = Telling {
        label: &nodes.label,
        call,
    };
    let Some(Server {
        record,
        recursion,
        served: entry,
        rec,
    }) = server(nodes, call)
    else {
        // No node above the leaf has it: 11.3, 6. The tree refuses such a call before the body is
        // read, so this is met only by a call that the elaborator did not list among the clause's calls.
        let why = Why::NotStructural {
            call: telling.call(),
            columns: Vec::new(),
            passed: Vec::new(),
            bound_by_a_local_elim: false,
        };
        return Err(telling.refused(s, why));
    };
    // In a block of functions declared together (11.9.7) the call is of a member fₖ, which may be
    // another than the fᵢ at whose leaf it stands. The node keeps each member's root telescope,
    // columns and indices: it is fₖ's that steps 2 to 5 go by. The part and the hypothesis are
    // fᵢ's own.
    let member = match &recursion.block {
        Some(block) => match block.get(entry.of) {
            Some(member) => Some(member),
            None => return Err(telling.broken(s)),
        },
        None => None,
    };
    let (telescope, columns, indices_then, goal_then) = match member {
        Some(member) => (
            &member.telescope,
            &member.columns,
            &member.indices,
            member.goal,
        ),
        None => (
            &record.telescope,
            &record.columns,
            &recursion.indices,
            recursion.goal,
        ),
    };
    if args.len() != columns.len() || applied.len() != entry.applied {
        return Err(telling.broken(s));
    }

    // The part: y's present value, followed down the steps at which the call descends. The splits
    // between 𝒩 and the leaf have given that value the shape of the clause's pattern.
    // At an `ind` node it is a field of the case itself, and is read as that: under a face of the body, a path
    // constructor's value is what its face says.
    let (from, steps) = match (rec, &entry.steps[..]) {
        (false, [down]) => (Part::Field(down.field), &[][..]),
        (_, steps) => (Part::InHand, steps),
    };
    let Some(from) = row(record, from) else {
        return Err(telling.broken(s));
    };
    let trail = &nodes.label.trail;
    let (value, Some(ty)) = from.held.read(s, trail)? else {
        return Err(telling.broken(s));
    };
    let mut part = Typed { value, ty };
    for down in steps {
        // (y's present value, and each part of it on the way down, stands at X.)
        let (_, Elements::MoreThanOne(data)) =
            judge::formed_unsettled(s, part.ty, |s| telling.fault(s))??
        else {
            return Err(telling.broken(s));
        };
        part = match judge::value_head_for_a_call(s, part.value, &data)? {
            ValueHead::Con { con, fields } | ValueHead::PathCon { con, fields }
                if con == down.con && down.field < fields.len() =>
            {
                fields[down.field]
            }
            _ => return Err(telling.broken(s)),
        };
    }
    for t in applied {
        let Formed::Pi { cod, .. } = judge::formed_unsettled(s, part.ty, |s| telling.fault(s))??.0
        else {
            return Err(telling.broken(s));
        };
        part = Typed {
            value: s.apply(part.value, t.value)?,
            ty: s.inst(cod, t.value)?,
        };
    }

    // 1: the projection, read from the place at which the call descends.
    let hypothesis = match (rec, &entry.steps[..]) {
        (true, [_, ..]) => row(record, Part::Below),
        (false, [down]) => row(record, Part::Hypothesis(down.field)),
        // A call is served where it descends, so by a step at least; at an `ind` node by just one (11.4).
        (true, []) | (false, _) => None,
    };
    let Some(hypothesis) = hypothesis else {
        return Err(telling.broken(s));
    };
    let (hypothesis, _) = hypothesis.held.read(s, trail)?;
    let mut pr = s.quote(hypothesis)?;
    if rec {
        let last = entry.steps.len() - 1;
        for (j, down) in entry.steps.iter().enumerate() {
            let component = if j == last {
                2 * down.nth
            } else {
                2 * down.nth + 1
            };
            pr = s.proj_nth(pr, component);
        }
    }
    let mut applied_tms = Vec::new();
    for t in applied {
        applied_tms.push(s.quote(t.value)?);
    }
    pr = lower::apply(s, pr, applied_tms);
    // fₖ is member j at its sort; where the sort has one member there is no tuple, and no `.j`.
    if let Some(j) = member.and_then(|member| member.component) {
        pr = s.proj_nth(pr, j);
    }

    // 2: what the call has, for each entry that 𝒩 binds again; and θ (3), which sends y to the part,
    // each of those entries to what was found, and every other entry of 𝒩's telescope to its present
    // value.
    let mut sends = Vec::new();
    let (mut sigma, mut after) = (Vec::new(), Vec::new());
    for present in telescope {
        let value = match present.part {
            Part::InHand => part.value,
            Part::Reach | Part::After => {
                let (value, ty) = match &present.place {
                    Some(place) => {
                        let has = what_the_call_has(s, &telling, args, place)?;
                        (has.value, Some(has.ty))
                    }
                    None => (present.held.read(s, trail)?.0, None),
                };
                let list = if present.part == Part::Reach {
                    &mut sigma
                } else {
                    &mut after
                };
                list.push((present, value, ty));
                value
            }
            // A member's own rows are as they stood at its root. What stands before its reach is a
            // parameter column, under the block's one binder for that position, which is an entry
            // of fᵢ's state too: its present value is in fᵢ's record.
            Part::Before if member.is_some() => {
                let ours = (record.telescope.iter()).find(|ours| ours.was == present.was);
                ours.unwrap_or(present).held.read(s, trail)?.0
            }
            Part::Before | Part::Stays | Part::BroughtIn => present.held.read(s, trail)?.0,
            // What a case or the node itself has bound: the label as it stood at 𝒩 names none.
            Part::Index(_)
            | Part::Equation(_)
            | Part::Field(_)
            | Part::Hypothesis(_)
            | Part::Below
            | Part::Component(_) => continue,
        };
        sends.push((present.was, value));
    }
    let theta = s.bind(&sends);

    // 3: the columns are compared, from the left, each at the column's type under θ. **It halts before y's own
    // column, for 5's `refl`s.** That column's type under θ is `X ps ē[θ]`, and the part's is `X ps v̄`: until the
    // `refl`s have said that the two are one, neither what the call wrote nor the part is known to have the type at
    // which they would be compared; and a later column can be typed over y.
    let Some(in_hand) = (telescope.iter())
        .find(|present| present.part == Part::InHand)
        .and_then(|y| y.place.as_ref())
        .filter(|place| place.column < columns.len())
    else {
        // A node on a variable at no place serves no call (11.3, 1).
        return Err(telling.broken(s));
    };
    let own = in_hand.column;
    // **It halts too before the first column that may name what 𝒩 binds again,** other than as that entry itself: θ's values are not yet known to
    // have their entries' types, so such a column cannot be read under θ. There the types are asked first.
    let taken = || (sigma.iter().chain(&after)).filter_map(|it| it.0.place.as_ref());
    let may_name = (taken().filter(|place| !place.path.is_empty())).chain(&recursion.solved);
    let halts = may_name.map(|place| place.column).min();
    // `position` numbers the equations first and then the arguments whose types are asked, those of s̄
    // before those of d̄; they are asked in another order: s̄'s, the equations, d̄'s.
    let fails =
        |position: usize, type_at: Option<&PatPlace<S::T>>, differs| Why::CallsEquationFails {
            call: telling.call(),
            position: position as u32,
            type_at: type_at.cloned(),
            differs,
            to_write_out: entry.repeats.clone(),
        };
    let equations = indices_then.len();
    // The call is refused, for `why`. If it has a blank in these columns that differs from what 𝒩 keeps there, that is told instead: whole
    // columns first. Where 𝒩 keeps all that stands at π, `p|π[θ]` is the label's present value, and wants nothing of θ.
    let refused = |s: &mut S, why, which: Range<usize>| -> Made<S, ()> {
        let mut blanks = Vec::new();
        for j in which {
            blanks.extend(descent::blanks_at(s, &nodes.label, call, j)?);
        }
        blanks.sort_by_key(|(place, _)| !place.path.is_empty());
        for (place, slot) in blanks {
            let meets = |other| at_or_beneath(&place, other) || at_or_beneath(other, &place);
            if taken().chain([in_hand]).any(meets)
                || recursion.solved.iter().any(meets)
                    && !(place.path.is_empty() && is_kept(s, telescope, columns[place.column])?)
            {
                continue;
            }
            let has = what_the_call_has(s, &telling, args, &place)?;
            if let (kept, Some(ty)) = nodes.label.read(s, slot)?
                && judge::types_convert(s, has.ty, ty)?.is_ok()
                && let Err(differs) = judge::converts(s, has.value, kept, ty)?
            {
                let why = Why::CallDiffers {
                    call: telling.call(),
                    place,
                    differs,
                    blank: true,
                    above: false,
                };
                return Err(telling.refused(s, why));
            }
        }
        Err(telling.refused(s, why))
    };
    let first_halt = halts.map_or(own, |halts| halts.min(own));
    let not_yet_compared = halts.map_or(0..0, |_| first_halt..columns.len());
    let the_columns_agree = |s: &mut S, which: Range<usize>| -> Made<S, ()> {
        for j in which {
            let (r, p) = (&args[j], &columns[j]);
            let demanded = s.under(p.value, &theta)?;
            let compared = match p.ty {
                Some(ty) => {
                    let ty = s.under_type(ty, &theta)?;
                    judge::converts(s, r.value, demanded, ty)?
                }
                None => judge::dims_equal(s, r.value, demanded)?,
            };
            if let Err(differs) = compared {
                let why = Why::CallDiffers {
                    call: telling.call(),
                    place: PatPlace::column(j),
                    differs,
                    blank: matches!(call.args.get(j), Some(CallArg::Blank)),
                    above: false,
                };
                let which = match member {
                    // (the label is the caller's, and at a block's root nothing inside a column is kept)
                    Some(_) => 0..0,
                    None if not_yet_compared.contains(&j) => not_yet_compared.clone(),
                    None => j..j + 1,
                };
                return refused(s, why, which);
            }
        }
        Ok(())
    };
    the_columns_agree(s, 0..first_halt)?;

    // 5, in the motive's order. An argument with no place is asked to have the type that P gives it there; each
    // `refl` is asked: ē[ρ ≔ s̄]ₖ ≡ v̄ₖ, v̄ being the indices in the head form of the part's type.
    let Formed::Data { indices, .. } =
        judge::formed_unsettled(s, part.ty, |s| telling.fault(s))??.0
    else {
        return Err(telling.broken(s));
    };
    if indices.len() != indices_then.len() {
        return Err(telling.broken(s));
    }
    let mut asked = 0;
    let mut has_its_type = |s: &mut S, present: &Present<S::T>, has| -> Made<S, ()> {
        let has = match &present.place {
            Some(_) if halts.is_none() => return Ok(()),
            Some(_) => has,
            None => present.held.read(s, trail)?.1,
        };
        asked += 1;
        if let (Some(has), Some(was)) = (has, present.was_ty) {
            let given = s.under_type(was, &theta)?;
            if let Err(differs) = judge::types_convert(s, has, given)? {
                let why = fails(equations + asked - 1, present.place.as_ref(), differs);
                return refused(s, why, not_yet_compared.clone());
            }
        }
        Ok(())
    };
    for (present, _, has) in &sigma {
        has_its_type(s, present, *has)?;
    }
    for (k, (e, v)) in indices_then.iter().zip(&indices).enumerate() {
        let (side, ty) = (s.under(e.value, &theta)?, s.under_type(e.ty, &theta)?);
        if let Err(differs) = judge::converts(s, side, v.value, ty)? {
            refused(s, fails(k, None, differs), not_yet_compared.clone())?;
        }
    }
    // 3 goes on, as far as it can; then the rest of 5, and the rest of 3.
    let halts = halts.unwrap_or(columns.len());
    the_columns_agree(s, first_halt..halts)?;
    for (present, _, has) in &after {
        has_its_type(s, present, *has)?;
    }
    the_columns_agree(s, halts..columns.len())?;
    if let Some((place, differs)) = moved_under_a_hypothesis(s, &telling, nodes, record, &theta)? {
        let column = place.map_or(own, |place| place.column);
        let why = Why::CallDiffers {
            call: telling.call(),
            place: PatPlace::column(column),
            differs,
            blank: matches!(call.args.get(column), Some(CallArg::Blank)),
            above: true,
        };
        return Err(telling.refused(s, why));
    }

    // 4: the term follows the motive's order: pr s̄ refl̄ d̄. What 15.4 brought into Δ at the root
    // stands last and is no column: d̄ stops before it, and the call's term is a function of it.
    // P binds a variable by a Π, and each cube by an extension type over all its dimensions
    // (9.3): the kernel has an application for each, and the term says which.
    let (mut term, mut spine) = (pr, Vec::new());
    for (rows, equations) in [(&sigma, equations), (&after, 0)] {
        let mut rows = rows.iter().peekable();
        while let Some((present, value, _)) = rows.next() {
            let Some(cube) = present.cube else {
                spine.push(s.quote(*value)?);
                continue;
            };
            let mut dims = vec![s.quote(*value)?];
            while let Some((_, value, _)) = rows.next_if(|(next, ..)| next.cube == Some(cube)) {
                dims.push(s.quote(*value)?);
            }
            term = lower::apply(s, term, std::mem::take(&mut spine));
            term = s.ext_app(term, dims);
        }
        spine.extend((0..equations).map(|_| s.refl()));
    }
    let term = lower::apply(s, term, spine);
    let brought_in: Vec<&Present<S::T>> = (telescope.iter())
        .filter(|present| present.part == Part::BroughtIn)
        .collect();
    Ok(as_a_function_of(s, term, &brought_in, sends, goal_then)?)
}

/// 11.8, 4: "the call's term is a function of them, as `f r̄` is". P binds a dimension of Δᵍ as a line (15.4: a motive
/// lands in a universe, and a Π at 𝕀 is a pretype), while `f r̄` is a function from 𝕀. So where Δᵍ has a dimension the
/// term is η-expanded: `the (Π Δᵍ. G[θ]) (λ Δᵍ. term Δᵍ)`. The type is stated because a λ is checked and not inferred,
/// and the body applies the call. `sends` is θ; `goal` is G as it stood at the node.
fn as_a_function_of<S: Sem>(
    s: &mut S,
    term: Tm<S>,
    brought_in: &[&Present<S::T>],
    mut sends: Vec<(Var<S>, V<S>)>,
    goal: V<S>,
) -> Ask<Tm<S>> {
    if brought_in.iter().all(|present| present.cube.is_none()) {
        return Ok(term);
    }
    sends.retain(|(was, _)| brought_in.iter().all(|present| present.was != *was));
    s.scope(|s| {
        // New binders for Δᵍ, each variable's type over the earlier ones; and the term applied to them as P binds them.
        let mut binders: Vec<(Var<S>, Option<Tm<S>>)> = Vec::new();
        let (mut applied, mut spine) = (term, Vec::new());
        let mut rows = brought_in.iter().peekable();
        while let Some(present) = rows.next() {
            let Some(cube) = present.cube else {
                let was_ty = present.was_ty.expect("a variable's row has its type (3.5)");
                let theta = s.bind(&sends);
                let ty = s.under_type(was_ty, &theta)?;
                let new = Bound::fresh(s, ty, Hint::Like(present.was));
                sends.push((present.was, new.value));
                binders.push((new.var, Some(s.quote_type(ty)?)));
                spine.push(s.var(new.var));
                continue;
            };
            let mut of_the_cube = vec![present.was];
            while let Some(next) = rows.next_if(|next| next.cube == Some(cube)) {
                of_the_cube.push(next.was);
            }
            let hints: Vec<Hint<S::T>> = of_the_cube.iter().map(|was| Hint::Like(*was)).collect();
            let dims = s.fresh_dims(&hints);
            sends.extend(
                of_the_cube
                    .iter()
                    .zip(&dims)
                    .map(|(was, new)| (*was, new.1)),
            );
            binders.extend(dims.iter().map(|new| (new.0, None)));
            applied = lower::apply(s, applied, std::mem::take(&mut spine));
            let dims = dims.iter().map(|new| s.var(new.0)).collect();
            applied = s.ext_app(applied, dims);
        }
        let applied = lower::apply(s, applied, spine);
        let theta = s.bind(&sends);
        let goal = s.under_type(goal, &theta)?;
        let (mut ty, mut function) = (s.quote_type(goal)?, applied);
        for (x, dom) in binders.into_iter().rev() {
            ty = match dom {
                Some(dom) => s.pi(x, dom, ty),
                None => s.pi_dim(x, ty),
            };
            function = s.lam(x, function);
        }
        Ok(s.ascribe(ty, function))
    })
}
