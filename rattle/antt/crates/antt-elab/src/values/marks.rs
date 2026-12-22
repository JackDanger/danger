// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck eliminator is known by the node of its motive in a definition's body, and by all that was in scope there
//! (`elab/shown_calls.rs`). The machine has one node for equal texts, and a closure holds only what its text names. So the bodies
//! that it gets for what is shown have a mark under such a λ, `λ x. the MARK b`, which evaluation drops. The mark is a record:
//! its first labels spell a number, which stands for the node `b` and the eliminator, over the definition itself, so that the closure keeps its
//! levels and symbols; its other fields are the variables around the λ.

use crate::appended::Appended;
use crate::elab::shown_calls::{Eliminator, eliminator};
use crate::hash::Map;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DefId, Ix, Tm, TmId};
use antt_values::{Machine, Node, Val};

const DIGITS: [&str; 8] = ["_", "*", "0", "j", "w", "x", "y", "z"];
const PLACES: usize = 10;
/// Under more binders than these an eliminator gets no mark, and is shown as it is.
const MOST_AROUND: u32 = 256;

/// One node in several cases gets a mark in each, until so many nodes have been met; from then on an eliminator gets none.
const MOST_APART: usize = 1 << 16;
const LOST: usize = usize::MAX;

/// The marked nodes, by their numbers, each with the constructors of the cases in which it stands.
pub(crate) type Marked = Appended<(Eliminator, Box<[ConRef]>)>;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Role {
    Other,
    /// with the eliminator's digest
    Motive(u64),
    /// what is handed to a data type's `rec_below`
    Step,
}

#[expect(
    clippy::disallowed_methods,
    reason = "it reads what the body in hand names; whoever unfolds the body has read that"
)]
pub(super) fn marked(g: &Globals, (d, body): (DefId, TmId), all: &Marked) -> TmId {
    let ts = g.terms();
    let levels = 0..g.def(d).expect("it is held").level_params;
    let levels = Vec::from_iter(levels.map(|k| ts.level(Level::param(LevelParam(k), 0))));
    let itself = ts.add(Tm::Def(d, ts.level_args(&levels)));
    let digits = DIGITS.map(|it| ts.name(it));
    let (mut work, mut done) = (vec![(body, (0, 0), Role::Other, None)], Vec::new());
    let (mut ways, mut next) = (vec![Vec::new()], Map::<_, usize>::default());
    let mut known: Map<_, TmId> = Map::default();
    while let Some((t, at @ (depth, way), role, kids)) = work.pop() {
        let Some(kids): Option<Vec<TmId>> = kids else {
            if let Some(&it) = known.get(&(t, at, role)) {
                done.push(it);
                continue;
            }
            let mut kids = ts.children_under(t);
            let (mut roles, mut cases) = (vec![Role::Other; kids.len()], None);
            if let Tm::App(..) = ts.get(t) {
                let mut head = t;
                kids.clear();
                while let Tm::App(f, x) = ts.get(head) {
                    kids.push((x, 0));
                    head = f;
                }
                kids.push((head, 0));
                kids.reverse();
                roles = vec![Role::Other; kids.len()];
                match ts.get(head) {
                    Tm::Elim(sort, _) if let Some(data) = g.data(sort.data) => {
                        let own = kids.iter().skip(1).take(data.elim_shared()).map(|it| it.0);
                        let motives = roles.iter_mut().skip(1 + data.nparams());
                        for (it, k) in motives.zip(0..data.nsorts() as u32) {
                            *it = Role::Motive(eliminator(head, k, own.clone()).1);
                        }
                        let first = 1 + data.nparams() + data.nsorts();
                        cases = Some((sort.data, first..1 + data.elim_shared()));
                    }
                    Tm::Def(d, _) if g.def(d).is_some_and(|d| d.name.ends_with("rec_below")) => {
                        roles.fill(Role::Step);
                    }
                    _ => {}
                }
            } else if let (Tm::Let(..), Role::Step) = (ts.get(t), role) {
                roles[2] = role;
            }
            work.push((t, at, role, Some(kids.iter().map(|it| it.0).collect())));
            let mut way = |k: usize| match &cases {
                _ if known.len() >= MOST_APART || way == LOST => LOST,
                Some((data, cases)) if cases.contains(&k) => {
                    let con = ConRef {
                        data: *data,
                        con: (k - cases.start) as u32,
                    };
                    *next.entry((way, con)).or_insert_with(|| {
                        ways.push([&ways[way][..], &[con]].concat());
                        ways.len() - 1
                    })
                }
                _ => way,
            };
            let each = kids.into_iter().zip(roles).enumerate().rev();
            work.extend(
                each.map(|(k, ((kid, under), role))| (kid, (depth + under, way(k)), role, None)),
            );
            continue;
        };
        let mut new = done.split_off(done.len() - kids.len());
        if let (Tm::Lam(_, b), Role::Motive(_) | Role::Step) = (ts.get(t), role)
            && (depth <= MOST_AROUND && way != LOST || role == Role::Step)
        {
            let (own, around) = if let Role::Motive(own) = role {
                (own, depth)
            } else {
                (0, 0)
            };
            let cases = ways.get(way).map_or(&[][..], |it| it);
            let n = all.numbered(((b, own), cases.into()));
            let number = (0..PLACES).map(|k| (digits[n >> (3 * k) & 7], itself));
            let around = (1..=around).map(|i| (digits[0], ts.add(Tm::Var(Ix(i)))));
            let mark = Vec::from_iter(number.chain(around));
            new[0] = ts.add(Tm::The(ts.add(Tm::Rec(ts.fields(&mark))), new[0]));
        }
        let it = match ts.get(t) {
            _ if new == kids => t,
            Tm::App(..) => (new[1..].iter()).fold(new[0], |f, &x| ts.add(Tm::App(f, x))),
            _ => ts.rebuild(t, &new),
        };
        known.insert((t, at, role), it);
        done.push(it);
    }
    done[0]
}

/// Of a text: its mark's fields and what stands under the mark.
pub(super) fn under<'h>(
    m: &Machine<'h>,
    t: antt_values::Tm,
) -> Option<(&'h [antt_values::Name], antt_values::Tm)> {
    let Node::The(mark, body) = m.node(t) else {
        return None;
    };
    match m.node(mark) {
        Node::Rec(labels, _) => Some((m.terms.labels(labels), body)),
        _ => None,
    }
}

/// Of the closure of a marked λ: what it marks, how many variables are around it, and in which cases it stands.
pub(super) fn of<'a>(
    m: &Machine<'_>,
    all: &'a Marked,
    f: Val,
) -> Option<(Eliminator, u32, &'a [ConRef])> {
    let antt_values::View::Lam(_, body) = m.view(f) else {
        return None;
    };
    let (labels, _) = under(m, body)?;
    let digit = |x| DIGITS.iter().position(|it| *it == m.text_of(x));
    let n = (labels[..PLACES].iter().rev()).try_fold(0, |n, &x| Some(n << 3 | digit(x)?))?;
    let (marked, cases) = all.get(n)?;
    Some((*marked, (labels.len() - PLACES) as u32, cases))
}
