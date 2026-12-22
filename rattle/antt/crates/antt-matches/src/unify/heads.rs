// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Heads (7.7, 7.3): injectivity at a data type with no path constructor.

use super::discharge::{as_an_equation, equation_entry, level_of};
use super::refute::{data_with_no_path, indices_of};
use super::{InHand, Sides, after_the_equation, put_the_witnesses_of_what_stays, what_stays};
use crate::deriv::{DataHead, Emitted, Frame, Heads, HeadsParts, Invertible, Step};
use crate::judge::Head;
use crate::lower;
use crate::sem::{
    Ask, Asked, At, ClosedBy, Con, Declared, Derived, Layers, Open, Place, Premise, Rule, Sem,
    Side, Tele, TeleOf, TypeHead, Typed, V,
};
use crate::state::{Entry, Equation, EquationAt, State, TargetStep, Variable};
use crate::why::{Invariant, Made};

const RULE: Rule = Rule::Heads;

/// Heads (7.7). *Guard:* T's head form is a data type Y whose declaration has no index and no path
/// constructor, and both sides have the head constructor c. The step puts one new equation
/// for each field, in the fields' order, whether or not the two fields already convert, and none for
/// a constructor with no field. q̄'' stand where q stood, and everything goes through
/// `[Y.ap_c ps_Y b̄ ā q̄'' / q]`. At an indexed family c must be invertible, and the step puts one equation, between the free fields (7.3).
pub(super) fn heads<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &InHand<S>,
    head: &TypeHead<S::T>,
    sides: &mut Sides<S::T>,
) -> Made<S, Option<Step<S::T>>> {
    let Some((data, declared)) = data_with_no_path(s, st, hand, head, RULE)? else {
        return Ok(None);
    };
    let target = sides.head(s, st, hand, Side::Target, RULE)?;
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let (
        Head::Con {
            con,
            fields: target_fields,
        },
        Head::Con {
            con: other,
            fields: scrutinee_fields,
        },
    ) = (&*target, &*scrutinee)
    else {
        return Ok(None);
    };
    if con != other {
        // By 7.0's order Refute (7.4) is asked before Heads, and its conflict takes two different
        // heads.
        return Ok(None);
    }
    let invertible = match declared.no_confusion {
        Open::Open => None,
        Open::ClosedByShape(_) => {
            let found = invertible(s, &declared, *con, indices_of(head), hand.at);
            match st.asked(found, s, Asked::new(RULE, Premise::Declared), &[], hand.at)? {
                None => return Ok(None),
                found => found,
            }
        }
    };
    let goal_level = hand.goal_level(s, st, RULE)?;
    let (xi, from) = after_the_equation(st, hand);
    let stays = what_stays(s, st, hand, hand.var(), RULE, &from, None)?;

    let emission = Asked::new(RULE, Premise::Emission);
    let both = [hand.side(Side::Target), hand.side(Side::Scrutinee)];
    // 7.12: two literals give up all the layers that they share at once. (Only where 9.5 pads nothing.)
    let layers = match declared.in_type_zero {
        true => s.shared_layers(both[0].value, both[1].value),
        false => None,
    };
    let beneath = layers.as_ref().map(|layers| {
        let ty = target_fields[0].ty;
        // (beneath one literal nothing is left to equate)
        [layers.target, layers.scrutinee].map(|value| match layers.same {
            true => Vec::new(),
            false => vec![Typed { value, ty }],
        })
    });
    let (target_fields, scrutinee_fields) = match &beneath {
        Some([target, scrutinee]) => (target, scrutinee),
        None => (target_fields, scrutinee_fields),
    };
    let values = [target_fields, scrutinee_fields]
        .map(|fields| fields.iter().map(|f| f.value).collect::<Vec<V<S>>>());
    let values = [&values[0][..], &values[1][..]];
    let entries = match &invertible {
        Some(c) => between_the_free_fields(s, &hand.q.equation, &data, c, values).map(Some),
        None => new_equations(
            s,
            &hand.q.equation,
            &data,
            *con,
            target_fields,
            scrutinee_fields,
        ),
    };
    let Some(entries) = st.asked(entries, s, emission, &both, hand.at)? else {
        return Err(st.broken(s, Invariant::Telescope, hand.at).into());
    };
    let parts: Vec<EquationAt<S::T>> = entries.iter().map(as_an_equation).collect();
    let ap = match &invertible {
        Some(c) => {
            let part = parts.first().map(|part| s.var(part.q.var));
            let tm = lower::ap_at_the_forced(s, &data, c, hand.q.equation.ty, values, part);
            tm.and_then(|tm| {
                let value = s.eval(&tm)?;
                Ok(Emitted { tm, value })
            })
        }
        None => ap_c(
            s,
            &data,
            (*con, layers.as_ref()),
            target_fields,
            scrutinee_fields,
            &parts,
            hand.at,
        ),
    };
    let ap = st.asked(ap, s, emission, &both, hand.at)?;

    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, RULE)?;
    let goal = st.goal;
    let position = st
        .position(hand.var())
        .expect("q is the equation in hand (7.0), and nothing above takes it out of Δ");
    let carrying = Asked::new(RULE, Premise::Carrying);
    let again = st.bind_again(
        s,
        vec![(hand.var(), ap.value)],
        &[hand.var()],
        &xi,
        carrying,
    );
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    st.insert(position, entries.into_iter().map(Entry::Variable).collect());
    let step = Heads::new(
        stays,
        HeadsParts {
            q: hand.q.clone(),
            data,
            con: *con,
            target_fields: target_fields.clone(),
            scrutinee_fields: scrutinee_fields.clone(),
            parts,
            ap,
            frame: Frame {
                xi: again.old,
                goal,
                goal_level,
            },
            rebound: again.new,
            layers,
            invertible,
        },
    );
    Ok(Some(Step::Heads(step)))
}

/// 7.3: whether c's declared indices are a pattern over its own fields. Each place holds a field, none twice, or a constructor of a data type with no index and no path constructor; and the type
/// of such a field names no field that the pattern does not hold.
fn invertible<S: Sem>(
    s: &mut S,
    declared: &Declared<S::T>,
    con: Con<S>,
    indices: Vec<V<S>>,
    at: At<S>,
) -> Ask<Option<Invertible<S::T>>> {
    let Some((_, decl)) = declared.con(con) else {
        return Ok(None);
    };
    let pattern = s.target_in_full(con, at)?;
    let (mut forced, mut todo): (_, Vec<&Place<S::T>>) = (Vec::new(), pattern.iter().collect());
    while let Some(place) = todo.pop() {
        match place {
            Place::Field(k, path) if path.is_empty() && !forced.contains(k) => forced.push(*k),
            Place::Con(c, parts)
                if let Open::Open | Open::ClosedByShape(ClosedBy::Host) =
                    s.declared_by(*c, at)?.no_confusion =>
            {
                todo.extend(parts);
            }
            _ => return Ok(None),
        }
    }
    let fields = decl.fields.len();
    let free: Vec<usize> = (0..fields).filter(|k| !forced.contains(k)).collect();
    let names_a_free_one = |k: &usize| free.iter().any(|f| decl.fields[*k].names.has(*f));
    Ok(
        (!forced.iter().any(names_a_free_one)).then_some(Invertible {
            con,
            fields,
            free,
            pattern,
            indices,
        }),
    )
}

/// 7.3's q'', if a field is free. Between two or more it stands at their × type, and Record takes it apart.
fn between_the_free_fields<S: Sem>(
    s: &mut S,
    q: &Equation<S::T>,
    data: &DataHead<S::T>,
    c: &Invertible<S::T>,
    fields: [&[V<S>]; 2],
) -> Ask<Vec<Variable<S::T>>> {
    let Some((ty, level, [target, scrutinee])) = lower::the_free_fields(s, data, c, fields)? else {
        return Ok(Vec::new());
    };
    let mut steps: Vec<_> = c.free.iter().map(|k| TargetStep::Con(c.con, *k)).collect();
    let place = match steps.len() {
        1 => (q.place.as_ref().zip(steps.pop())).map(|(place, step)| place.then(step)),
        _ => q.place.clone(),
    };
    if c.free.len() == 1 {
        steps.clear();
    }
    let equation = Equation {
        ty,
        level,
        target: Typed { value: target, ty },
        scrutinee: Typed {
            value: scrutinee,
            ty,
        },
        place,
        later_fields: steps,
        index: q.index,
        put_by: q.put_by,
    };
    let emitted = s.id_type(level, ty, target, scrutinee);
    Ok(vec![equation_entry(s, emitted, equation)])
}

/// q̄'': part i has the scrutinee's side āᵢ and the target's side b̄ᵢ, each at its own type, the emitted
/// type that 9.6's `Eqs` gives it at (b̄ ; ā), and q's place followed by (c, i). `Eqs` is read off the
/// derived definition, one part at a time, each at the earlier parts: where a field's type depends on
/// an earlier field it moves the scrutinee's side by `Prim.tr` (3.6); this crate reads
/// that type and does not build it.
fn new_equations<S: Sem>(
    s: &mut S,
    q: &Equation<S::T>,
    data: &DataHead<S::T>,
    con: Con<S>,
    target_fields: &[Typed<V<S>>],
    scrutinee_fields: &[Typed<V<S>>],
) -> Ask<Option<Vec<Variable<S::T>>>> {
    let values = |fields: &[Typed<V<S>>]| fields.iter().map(|f| f.value).collect();
    let eqs = Tele {
        of: TeleOf::Eqs {
            con,
            levels: data.levels.clone(),
            ps: values(&data.ps),
            target_fields: values(target_fields),
            scrutinee_fields: values(scrutinee_fields),
        },
        len: target_fields.len(),
    };
    let mut parts: Vec<Variable<S::T>> = Vec::new();
    let mut earlier: Vec<V<S>> = Vec::new();
    for (i, (b, a)) in target_fields.iter().zip(scrutinee_fields).enumerate() {
        let Some(level) = level_of(s, b.ty)? else {
            return Ok(None);
        };
        let equation = Equation {
            ty: b.ty,
            level,
            target: *b,
            scrutinee: *a,
            place: q.place.as_ref().map(|p| p.then(TargetStep::Con(con, i))),
            later_fields: Vec::new(),
            index: q.index,
            put_by: q.put_by,
        };
        let emitted = s.tele_type(&eqs, &earlier)?;
        let part = equation_entry(s, emitted, equation);
        earlier.push(part.bound.value);
        parts.push(part);
    }
    Ok(Some(parts))
}

/// `Y.ap_c ps_Y b̄ ā q̄''`, or 7.12's `apⁿ q''` or `refl`, as a term and as a value: the state has it for q.
fn ap_c<S: Sem>(
    s: &mut S,
    data: &DataHead<S::T>,
    (con, layers): (Con<S>, Option<&Layers<S::T>>),
    target_fields: &[Typed<V<S>>],
    scrutinee_fields: &[Typed<V<S>>],
    parts: &[EquationAt<S::T>],
    at: At<S>,
) -> Ask<Emitted<S::T>> {
    let head = match layers {
        Some(layers) if layers.same => {
            let ty = s.data_type(data.sort, &data.levels, &[], &[]);
            let (tm, value) = (s.refl(), s.refl_at(ty, layers.count));
            return Ok(Emitted { tm, value });
        }
        Some(layers) => layers.ap.clone(),
        None => s.derived(data.sort, Derived::Ap(con), &data.levels, at)?,
    };
    let mut args = Vec::new();
    for value in data.ps.iter().chain(target_fields).chain(scrutinee_fields) {
        args.push(s.quote(value.value)?);
    }
    for part in parts {
        args.push(s.var(part.q.var));
    }
    if let Some(layers) = layers {
        args.push(s.quote(layers.count)?);
    }
    let tm = s.app(head, args);
    let value = s.eval(&tm)?;
    Ok(Emitted { tm, value })
}
