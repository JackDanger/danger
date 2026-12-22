// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a node is: a leaf (4.4), the column (4.5), the absurd clause (4.8).

use super::cases::held_to_the_declaration;
use super::{Alive, clause, clause_at, first_at, has_no_part, is_con, is_labeled, is_tuple};
use crate::judge::Formed;
use crate::sem::{Asked, Premise, Rule, Sem, Typed, Types};
use crate::state::{Entry, Slot, State};

use crate::text::{Body, Function, Pat};
use crate::why::{Ended, HeadKind, Made, Why, WhyEntry};

/// What the node at a state is (4.3), before 11.3 is asked.
pub(super) enum Next<T: Types> {
    /// A leaf (4.4), of this clause.
    Leaf(Alive<T>),
    /// An absurd split (4.8).
    Absurd {
        /// y.
        y: T::Var,
        /// The absurd clause's span.
        at: T::At,
    },
    /// A split of the column's variable (4.5, first bullet).
    Split {
        /// x.
        x: T::Var,
        /// The first constructor pattern there.
        at: T::At,
    },
    /// An opening (4.5, second bullet; 4.7, row 6).
    Open {
        /// x.
        x: T::Var,
        /// The first pattern that asks for it.
        at: T::At,
    },
}

/// 4.4: behind a clause whose constraints are all solved, a copy is not alive.
pub(super) fn without_the_copies_behind_a_match<T: Types>(alive: &mut Vec<Alive<T>>) {
    let mut matched = false;
    alive.retain(|a| {
        let stays = !(matched && a.is_a_copy());
        matched |= a.open.is_empty();
        stays
    });
}

/// 4.4: the first clause whose constraints are all solved takes the case. A later clause that is no copy is refused.
pub(super) fn first_match<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &mut Vec<Alive<S::T>>,
) -> Made<S, ()> {
    without_the_copies_behind_a_match(alive);
    let first = alive.iter().position(|a| a.open.is_empty());
    if let Some(all @ [takes, second, ..]) = first.map(|first| &alive[first..]) {
        let clauses = all.iter().map(|a| clause_at(f, a.clause)).collect();
        let matched_there = |slot| {
            takes.copied.contains(&slot) || alive.iter().any(|a| a.open_at(slot).any(is_con))
        };
        let names = (takes.names.iter())
            .filter_map(|&(x, slot)| {
                Some((x, st.label.row(slot).held.as_held().1?, matched_there(slot)))
            })
            .collect();
        let at = clause(f, second.clause).at;
        let whole_from = match first {
            Some(0) => usize::from(takes.is_a_copy()),
            _ => all.len(),
        };
        let why = Why::Overlap {
            clauses,
            names,
            whole_from,
        };
        return Err(st.refused(s, why, at).into());
    }
    Ok(())
}

/// 4.4, 4.5 and 4.8's absurd clause, at a state at which 4.7 has been applied: every unsolved
/// constraint stands at a direct slot.
pub(super) fn next<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
) -> Made<S, Next<S::T>> {
    if alive.iter().all(|a| a.open.is_empty()) {
        return solved(s, f, st, alive);
    }
    // The open columns, in their order (4.2).
    let mut open: Vec<Slot> = st
        .label
        .in_order()
        .into_iter()
        .filter(|&slot| alive.iter().any(|a| a.open_at(slot).next().is_some()))
        .collect();
    // (8.1: tuples of no part come last, when the other patterns have told their types)
    open.sort_by_key(|&slot| alive.iter().all(|a| a.open_at(slot).all(has_no_part)));
    let writes_a_constructor = |a: &Alive<S::T>, slot: Slot| a.open_at(slot).any(is_con);
    let has_nothing_open = |a: &Alive<S::T>, slot: Slot| a.open_at(slot).next().is_none();
    let in_every = |slot| alive.iter().all(|a| writes_a_constructor(a, slot));
    let by_the_first = alive.len() == 1
        || !(open.iter()).any(|&slot| in_every(slot) || within_tuples(alive, slot));
    for &slot in &open {
        let x = (st.label.row(slot).own).expect("4.7 has left no constraint at an indirect slot");
        let entry = &st.delta[st
            .position(x)
            .expect("a direct slot's variable is live (4.2)")];
        // 15.5 (a): "refused from the text and the sort".
        let variable = match entry {
            Entry::Variable(variable) if !variable.sort.is_pretype() => variable,
            _ => return Err(at_a_pretype(s, st, alive, slot, entry)),
        };
        let some = |which: fn(&_) -> bool| alive.iter().any(|a| a.open_at(slot).any(which));
        let split = match by_the_first {
            false => in_every(slot),
            true => {
                let fits = |a| writes_a_constructor(a, slot) || has_nothing_open(a, slot);
                writes_a_constructor(&alive[0], slot) && alive.iter().all(fits)
            }
        };
        let opening =
            some(is_tuple) && !some(is_con) && !(by_the_first && has_nothing_open(&alive[0], slot));
        if !split && !opening {
            continue;
        }
        let which: fn(&_) -> bool = if split { is_con } else { is_tuple };
        let at = first_at(alive, slot, which).expect("some clause has such a pattern there");
        let by = |premise| Asked::new(Rule::Column, premise);
        let about = [variable.bound.typed()];
        // The column is taken by the text. A type with no head form refuses where it is asked: no column is passed
        // over for its type (4.5).
        let (head, _) = st.formed(s, variable.bound.ty, by(Premise::TypeHead), at, |s| {
            let first = alive
                .iter()
                .flat_map(|a| a.open_at(slot))
                .find(|p| which(p));
            let written = (split, first.is_some_and(is_labeled));
            let why = no_head_form(st.tell(entry), variable.bound.typed(), at, written);
            st.refused(s, why, at)
        })?;
        match head {
            Formed::Data { sort: data, .. } if split => {
                let declared = s.declared(data, at);
                let declared = st.asked(declared, s, by(Premise::Declared), &about, at)?;
                let ty = variable.bound.ty;
                held_to_the_declaration(s, f, st, slot, data, ty, &declared, alive)?;
                return Ok(Next::Split { x, at });
            }
            // Whether the head form is the one that the node wants is the node's own premise (5.1,
            // 8.1).
            _ if split => return Ok(Next::Split { x, at }),
            _ => return Ok(Next::Open { x, at }),
        }
    }
    // None qualifies: wherever the first clause has a pattern, a tuple stands beside a constructor.
    let slot = (open.iter().copied())
        .find(|&slot| !has_nothing_open(&alive[0], slot))
        .expect("the first clause has an unsolved constraint");
    let why = Why::NotExactSplit {
        column: slot.0,
        with_a_constructor: alive
            .iter()
            .filter(|&a| writes_a_constructor(a, slot))
            .map(|a| clause_at(f, a.clause))
            .collect(),
        with_a_variable: alive
            .iter()
            .filter(|&a| has_nothing_open(a, slot))
            .map(|a| clause_at(f, a.clause))
            .collect(),
        with_a_tuple: alive
            .iter()
            .filter(|&a| !writes_a_constructor(a, slot) && !has_nothing_open(a, slot))
            .map(|a| clause_at(f, a.clause))
            .collect(),
    };
    let at = first_at(alive, slot, |_| true).expect("the column is open");
    Err(st.refused(s, why, at).into())
}

/// Whether every clause has a tuple at `slot`, and at some place within them a constructor.
fn within_tuples<T: Types>(alive: &[Alive<T>], slot: Slot) -> bool {
    let at_the_slot = (alive.iter()).map(|a| {
        a.open_at(slot)
            .next()
            .filter(|_| a.open_at(slot).all(is_tuple))
    });
    let mut todo: Vec<Vec<&Pat<T>>> = at_the_slot.collect::<Option<_>>().into_iter().collect();
    while let Some(column) = todo.pop() {
        if column.iter().all(|p| is_con(p)) {
            return true;
        }
        let Pat::Tuple { parts, labels, .. } = column[0] else {
            continue;
        };
        let part = |k: usize| -> Option<Vec<&Pat<T>>> {
            (column.iter())
                .map(|p| match p {
                    Pat::Tuple {
                        parts, labels: its, ..
                    } => its.part(parts, labels.step(k)),
                    _ => None,
                })
                .collect()
        };
        todo.extend((0..parts.len()).filter_map(part));
    }
    false
}

/// 5.1's or 8.1's refusal of a variable whose type has no head form: `NotData` where the clauses write
/// constructors, `ExpectedRecord` where they write a tuple.
fn no_head_form<T: Types>(
    x: WhyEntry<T>,
    subject: Typed<T::V>,
    pattern: T::At,
    (split, labeled): (bool, bool),
) -> Why<T> {
    let (x, head) = (Some(x), HeadKind::Stuck);
    if split {
        Why::NotData {
            x,
            scrutinee: subject,
            pattern,
            head,
        }
    } else {
        Why::ExpectedRecord {
            x,
            slot: subject,
            pattern,
            head,
            labeled,
        }
    }
}

/// The one clause alive has all its constraints solved: a leaf or an absurd split (4.4, 4.8). With no clause alive it
/// is 4.8's missing case.
fn solved<S: Sem>(
    s: &mut S,
    f: &Function<S::T>,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
) -> Made<S, Next<S::T>> {
    let Some(one) = alive.first() else {
        return Err(super::missing(s, f, st, f.at, false).into());
    };
    // 4.8: the WHOLE body is `elim y [ ]`, "y a pattern variable of that clause whose slot is direct
    // when the clause is alone and solved". With an indirect slot the clause is a leaf, "also where
    // that value IS a live variable".
    let text = clause(f, one.clause);
    if let Body::ElimOfNoCase(y) = text.body
        && let Some(&(_, slot)) = one.names.iter().find(|(name, _)| *name == y)
        && let Some(y) = st.label.row(slot).own
        && st.variable(y).is_some()
    {
        return Ok(Next::Absurd { y, at: text.at });
    }
    Ok(Next::Leaf(one.clone()))
}

/// 15.5 (a): a constructor or tuple pattern at an entry at a pretype, or at a dimension.
fn at_a_pretype<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    alive: &[Alive<S::T>],
    slot: Slot,
    entry: &Entry<S::T>,
) -> Ended<S::T, S::Here> {
    let pattern = first_at(alive, slot, |_| true).expect("the column is open");
    let why = Why::PatternAtAPretype {
        pattern,
        entry: st.tell(entry),
    };
    st.refused(s, why, pattern).into()
}
