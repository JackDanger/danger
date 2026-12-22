// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields of a hypothesis that is a record (s4 §4.13, "A record's fields"): one walk for all tactics.
//!
//! Of each root, a value with its type: each field, and the fields of a field that is a record again, breadth first.
//! A field that the call's author could not write is not taken, nor is anything behind it. A field whose record is declared
//! above Type 0 and is a structure is taken and not entered. A field that its record opens is gone through where it stands;
//! if that meets a count, a second walk takes it up in its turn, and what that finds besides is added.

use crate::no::Part;
use crate::tc::Tc;
use antt_values::globals::Record;
use antt_values::{DefId, Labels, Lenv, Machine, Map, Name, Node, RecId, Scope, Tm, Val, View};
use std::collections::VecDeque;

/// How many records one walk enters, of those with a name or places, and again of those with labels alone.
pub const RECORDS: u32 = 128;
/// How deep it goes.
pub const DEPTH: u32 = 64;
/// Its steps.
pub const STEPS: u64 = 1_000_000;
/// The steps in which to tell whether a record is a structure.
const FOR_A_STRUCTURE: u64 = 20_000;
/// How many sealed definitions are named.
const NAMED: usize = 5;

/// The bound for which a walk left fields out.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum Cut {
    #[default]
    No,
    Records,
    Steps,
}

#[derive(Clone, Copy)]
pub struct Field {
    pub value: Val,
    pub ty: Val,
    pub root: usize,
    /// its place in [`Fields::links`]
    way: u32,
}

#[derive(Default)]
pub struct Fields {
    pub fields: Vec<Field>,
    /// First one for each root. Of a field: its label, and the record that has it.
    links: Vec<(Name, u32)>,
    ways: Map<(u32, Name), u32>,
    pub missed: Missed,
    /// a field above Type 0 was met whose declaration does not show that it is a structure
    pub may_be_no_structure: bool,
}

/// What walks did not look into.
#[derive(Clone, Default)]
pub struct Missed {
    pub cut: Cut,
    /// for `Cut::Records`: the first record that was not entered
    pub not_entered: Option<Val>,
    /// the fields above Type 0 that were not entered, but for roots and records with private fields alone
    pub large: Vec<Val>,
    /// the sealed definitions of which the type of a root or a field is a call
    pub seals: Vec<DefId>,
}

/// Of the records asked about, whether each is a structure.
pub type Structures = Map<RecId, bool>;

impl Fields {
    /// The labels from its root to the field.
    pub fn path(&self, it: &Field) -> Vec<Name> {
        let (mut at, mut labels) = (it.way as usize, Vec::new());
        while at != it.root {
            labels.push(self.links[at].0);
            at = self.links[at].1 as usize;
        }
        labels.reverse();
        labels
    }

    /// The field as projections from a term for its root.
    pub fn projected(&self, tc: &mut Tc, it: &Field, root: Tm) -> Tm {
        (self.path(it).into_iter()).fold(root, |of, f| tc.mk(Node::Proj(of, f)))
    }
}

impl Missed {
    /// As a clause of a refusal (`NotLookedInto` in codes/types-fields.md); `cx` is the walk's.
    pub fn told(&self, cx: antt_values::Cx) -> Part {
        let shown = |v: Option<Val>| v.map_or(Part::Absent, |v| Part::Val(cx, v));
        let bound = match self.cut {
            Cut::No => Part::Absent,
            Cut::Records => Part::Form(
                "Records",
                vec![
                    ("most", Part::Number(RECORDS.into())),
                    ("deep", Part::Number(DEPTH.into())),
                    ("first_not_entered", shown(self.not_entered)),
                ],
            ),
            Cut::Steps => Part::Form("Steps", vec![("most", Part::Number(STEPS.into()))]),
        };
        let sealed = self.seals.iter().take(NAMED).map(|d| Part::Ref(d.0));
        Part::Row(vec![
            ("bound", bound),
            (
                "above_type_0",
                self.large.first().map_or(Part::Absent, |&v| {
                    Part::Clipped(Part::Val(cx, v).into(), 120)
                }),
            ),
            ("sealed", Part::List(sealed.collect())),
            ("and_more_sealed", Part::Flag(self.seals.len() > NAMED)),
        ])
    }
}

/// The fields of the roots, whose variables are below `depth`.
pub fn of(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
    both_ways(tc, depth, roots, false)
}

/// The same, with the fields above Type 0 entered too.
pub fn of_any_universe(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
    both_ways(tc, depth, roots, true)
}

/// Bounded by [`STEPS`] alone.
pub fn all_of(tc: &mut Tc, depth: u32, roots: &[(Val, Val)]) -> Fields {
    let how = How {
        counts: (u32::MAX, u32::MAX, STEPS),
        ..How::PLAIN
    };
    alone(tc, depth, roots, how, &mut Structures::default())
}

/// One walk, with no count unless `bounded`. `large`: what is above Type 0 and no structure is entered last, within counts
/// of its own; else not at all.
pub fn once(
    tc: &mut Tc,
    depth: u32,
    (roots, bounded): (&[(Val, Val)], bool),
    (large, known): (bool, &mut Structures),
) -> Fields {
    let none = (u32::MAX, u32::MAX, u64::MAX);
    let how = How {
        counts: if bounded { How::PLAIN.counts } else { none },
        large: Some(large),
        ..How::PLAIN
    };
    alone(tc, depth, roots, how, known)
}

fn alone(
    tc: &mut Tc,
    depth: u32,
    roots: &[(Val, Val)],
    how: How,
    known: &mut Structures,
) -> Fields {
    let mut found = Fields::default();
    walk(tc, depth, roots, how, known, &mut found);
    found
}

fn both_ways(tc: &mut Tc, depth: u32, roots: &[(Val, Val)], any_universe: bool) -> Fields {
    let (from, mut found, known) = (tc.steps(), Fields::default(), &mut Structures::default());
    let how = How {
        any_universe,
        ..How::PLAIN
    };
    let wide = walk(tc, depth, roots, how, known, &mut found);
    if found.missed.cut != Cut::Records
        || !wide.met_an_opened_field
        || tc.steps() - from - wide.asking > STEPS / 4
    {
        return found;
    }
    let (first, was) = (
        std::mem::take(&mut found.fields),
        std::mem::take(&mut found.missed),
    );
    let in_turn = How {
        in_place: false,
        ..how
    };
    let deep = walk(tc, depth, roots, in_turn, known, &mut found);
    let mut had = vec![false; found.links.len()];
    first.iter().for_each(|it| had[it.way as usize] = true);
    let more = std::mem::replace(&mut found.fields, first);
    found
        .fields
        .extend(more.into_iter().filter(|it| !had[it.way as usize]));
    let now = &mut found.missed;
    now.not_entered = (now
        .not_entered
        .filter(|_| !wide.entered.contains(&deep.stopped_at)))
    .or(was
        .not_entered
        .filter(|_| !deep.entered.contains(&wide.stopped_at)));
    if !was.large.is_empty() {
        now.large = was.large;
    }
    now.seals.retain(|d| !was.seals.contains(d));
    now.seals.splice(..0, was.seals);
    found
}

#[derive(Clone, Copy)]
struct How {
    any_universe: bool,
    /// An opened field is gone through where it stands; else it waits for its turn, and counts for no bound.
    in_place: bool,
    /// as of [`once`]; `None`: in its turn
    large: Option<bool>,
    /// records, depth, steps
    counts: (u32, u32, u64),
}

impl How {
    const PLAIN: How = How {
        any_universe: false,
        in_place: true,
        large: None,
        counts: (RECORDS, DEPTH, STEPS),
    };
}

#[derive(Default)]
struct Walked {
    met_an_opened_field: bool,
    /// the steps of [`is_a_structure`]
    asking: u64,
    entered: Vec<u32>,
    stopped_at: u32,
}

/// The fields of a record type that are left.
#[derive(Clone, Copy)]
struct Tele<'h> {
    at: Scope,
    types: &'h [Tm],
    labels: &'h [Name],
    next: u32,
    declared: Option<RecId>,
}

fn tele<'h>(m: &mut Machine<'h>, ty: Val) -> Option<Tele<'h>> {
    let declared = declared_record(m, ty);
    declared.map(|r| m.record(r));
    let (at, types, labels): (_, _, Labels) = m.record_fields(ty)?;
    Some(Tele {
        at,
        types,
        labels: m.terms.labels(labels),
        next: 0,
        declared,
    })
}

impl Tele<'_> {
    fn first(&self, m: &mut Machine) -> Option<(Name, Val)> {
        let k = self.next as usize;
        Some((*self.labels.get(k)?, m.eval_in(self.at, self.types[k])))
    }

    fn past(self, m: &mut Machine, v: Val) -> Self {
        let (at, next) = (m.push_on(self.at, v), self.next + 1);
        Tele { at, next, ..self }
    }
}

fn walk(
    tc: &mut Tc,
    depth: u32,
    roots: &[(Val, Val)],
    how: How,
    known: &mut Structures,
    found: &mut Fields,
) -> Walked {
    let (mut records, deep, steps) = how.counts;
    let mut walked = Walked::default();
    if found.links.is_empty() {
        found
            .links
            .extend((0..roots.len() as u32).map(|k| (Name(0), k)));
    }
    // with each: how deep it is, its place among the fields; of an opened one, how many opened fields lead to it
    let root = |(root, &(value, ty)): (usize, &(Val, Val))| {
        let way = root as u32;
        (
            Field {
                value,
                ty,
                root,
                way,
            },
            0,
            None,
            None,
        )
    };
    let mut queue: VecDeque<(Field, u32, Option<usize>, Option<u64>)> =
        roots.iter().enumerate().map(root).collect();
    let (mut entered, mut give_up_at) = ([0, 0], tc.steps().saturating_add(steps));
    let (mut last, mut in_the_last) = (VecDeque::new(), false);
    let zero = tc.m.name("0");
    while let at_last = queue.is_empty()
        && let Some((it, below, place, opened)) = queue.pop_front().or_else(|| last.pop_front())
    {
        let v = it.value;
        if at_last && !in_the_last {
            (records, give_up_at) = (entered[0].max(entered[1]) + RECORDS, tc.steps() + STEPS);
        }
        in_the_last |= at_last;
        if tc.steps() > give_up_at {
            // what is handed over is what has been looked at
            if !at_last {
                found.fields.truncate(place.unwrap_or(0));
            }
            match in_the_last {
                true => found.missed.large.push(v),
                false => found.missed.cut = Cut::Steps,
            }
            break;
        }
        if at_last && entered[0] == records {
            found.missed.large.push(v);
            break;
        }
        let ty = tc.m.force(it.ty);
        let Some(all) = tele(tc.m, ty) else {
            if let View::Rigid(d, ..) = tc.m.view(ty)
                && tc.is_sealed(d)
                && !found.missed.seals.contains(&d)
            {
                found.missed.seals.push(d);
            }
            continue;
        };
        if all.types.is_empty() {
            continue;
        }
        let waits = !at_last && how.large.is_some();
        if let View::Record(r, lv, _) = tc.m.view(ty)
            && place.is_some()
            && opened.is_none()
            && !how.any_universe
            && let read = tc.m.record(r)
            && tc.m.terms.level_constant(read.universe) > 0
            && let writes = writes_a_type(tc.m, read)
            && (waits
                || writes
                // costly, so not asked of what the count keeps out anyway, and not at the walk's cost
                || (entered[0] < records || read.fields.len() == 1)
                    && *known.entry(r).or_insert_with(|| {
                        let from = tc.steps();
                        let is = is_a_structure(tc, depth, r, lv);
                        walked.asking += tc.steps() - from;
                        give_up_at = give_up_at.saturating_add(tc.steps() - from);
                        is
                    }))
        {
            if roots.iter().any(|root| root.0 == v)
                || (0..all.types.len() as u32).all(|k| tc.field_hidden(r, k))
            {
                continue;
            }
            if waits && !writes {
                found.may_be_no_structure = true;
                if how.large == Some(true) {
                    last.push_back((it, below, place, None));
                    continue;
                }
            }
            found.missed.large.push(v);
            continue;
        }
        let entered = &mut entered[usize::from(all.declared.is_none() && all.labels[0] != zero)];
        let wraps = |tc: &mut Tc, r| {
            all.types.len() == 1
                && tc.m.terms.var(all.types[0]).is_some()
                && !tc.looks_through(r, 0)
        };
        // where no depth bounds a chain of wrappers, they count
        let counts =
            opened.is_none() && !(deep == DEPTH && all.declared.is_some_and(|r| wraps(tc, r)));
        if opened.is_none() && below == deep || counts && *entered == records {
            if in_the_last {
                found.missed.large.push(v);
                continue;
            }
            found.missed.cut = Cut::Records;
            if found.missed.not_entered.is_none() {
                (walked.stopped_at, found.missed.not_entered) = (it.way, Some(v));
            }
            continue;
        }
        walked.entered.push(it.way);
        // the record, and above it what it opens
        let (mut stack, mut holds_a_field) = (vec![(v, all, it.way, opened.unwrap_or(0))], false);
        while let Some((v, left, own, parents)) = stack.pop() {
            let Some((f, ty)) = left.first(tc.m) else {
                continue;
            };
            tc.spend(1 + parents / 16 + u64::from(below.saturating_sub(DEPTH) / 4));
            let value = tc.m.proj(v, f);
            stack.push((v, left.past(tc.m, value), own, parents));
            let is_parent = left
                .declared
                .is_some_and(|r| tc.looks_through(r, left.next));
            if is_parent && tc.steps() > give_up_at {
                found.missed.cut = Cut::Steps;
                break;
            }
            walked.met_an_opened_field |= is_parent;
            holds_a_field |= !is_parent;
            if left.declared.is_some_and(|r| tc.field_hidden(r, left.next)) {
                continue;
            }
            let way = *found.ways.entry((own, f)).or_insert_with(|| {
                found.links.push((f, own));
                found.links.len() as u32 - 1
            });
            let (field, at) = (
                Field {
                    value,
                    ty,
                    way,
                    ..it
                },
                Some(found.fields.len()),
            );
            if is_parent && how.in_place {
                let ty = tc.m.force(ty);
                stack.extend(tele(tc.m, ty).map(|its| (value, its, way, parents + 1)));
            } else if is_parent {
                queue.push_back((field, below, at, Some(parents + 1)));
            } else {
                queue.push_back((field, below + 1, at, None));
            }
            found.fields.push(field);
        }
        *entered += u32::from(holds_a_field && counts);
    }
    walked
}

/// Whether a field's type ends in a universe as it is written.
fn writes_a_type(m: &Machine, r: &Record) -> bool {
    r.fields.iter().any(|&(mut ty)| {
        while let Node::Pi(_, rest) = m.node(ty) {
            ty = rest;
        }
        matches!(m.node(ty), Node::Type(_))
    })
}

/// Whether the record, at variables for its parameters, holds a type; yes if the steps do not tell.
fn is_a_structure(tc: &mut Tc, mut depth: u32, r: RecId, lv: Lenv) -> bool {
    let is = tc.within(FOR_A_STRUCTURE, |tc| {
        let (mut at, mut params) = (Scope::empty(lv), Vec::new());
        for &ty in &tc.m.record(r).params {
            let ty = tc.m.eval_in(at, ty);
            let x = tc.m.variable(depth, ty).1;
            (at, depth) = (tc.m.push_on(at, x), depth + 1);
            params.push(x);
        }
        let ty = tc.m.record_type(r, lv, &params);
        let all = tele(tc.m, ty).expect("a record");
        holds_a_type(tc, depth, all)
    });
    is.unwrap_or(true)
}

/// Whether a field is a type, or a function into a type or into a record that holds one. Pairs and opened fields are looked through.
fn holds_a_type<'h>(tc: &mut Tc<'_, 'h>, mut depth: u32, mut left: Tele<'h>) -> bool {
    while let Some((_, ty)) = left.first(tc.m) {
        tc.m.deeper();
        let (mut under, mut ends) = (depth, tc.m.force(ty));
        while let View::Pi(..) = tc.m.view(ends) {
            let dom = tc.m.pi_dom(ends);
            let x = tc.m.variable(under, dom).1;
            let cod = tc.m.pi_cod(ends, x);
            (under, ends) = (under + 1, tc.m.force(cod));
        }
        let opened = left
            .declared
            .is_some_and(|r| tc.looks_through(r, left.next));
        let inner = tele(tc.m, ends).filter(|it| under > depth || opened || it.declared.is_none());
        if matches!(tc.m.view(ends), View::Type(_))
            || inner.is_some_and(|it| holds_a_type(tc, under, it))
        {
            return true;
        }
        let x = tc.m.variable(depth, ty).1;
        (left, depth) = (left.past(tc.m, x), depth + 1);
    }
    false
}

/// The declared record of which a type in head form is an instance.
pub fn declared_record(m: &Machine, ty: Val) -> Option<RecId> {
    match m.view(ty) {
        View::Record(r, ..) => Some(r),
        _ => None,
    }
}

/// The first field that is private to another module.
pub fn private_field(tc: &mut Tc, r: RecId) -> Option<Name> {
    let labels = tc.m.record(r).labels;
    let labels = tc.m.terms.labels(labels);
    (0..labels.len())
        .find(|&k| tc.field_hidden(r, k as u32))
        .map(|k| labels[k])
}

/// Why the call cannot build the record from its fields (`Shut` in codes/types-fields.md).
pub fn shut(tc: &mut Tc, r: RecId) -> Option<Part> {
    let field = private_field(tc, r)?;
    Some(Part::Row(vec![
        ("record", Part::Writable(r.0)),
        ("field", Part::Name(field)),
    ]))
}
