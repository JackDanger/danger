// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A proof, read off the classes.
//!
//! A *way* leads from a term to an equal one by *steps*, each of which uses one equation in one direction, at any number of places.
//! The parts of two terms that are built alike go their ways side by side: parts whose next step is the same take it together, and a
//! part waits whose step another has still to come to. The type of a term that does not tell it counts as a part, though it is not
//! written. So an argument moves with what its type names. A step is a line, the term with `e i` at those places; computing takes
//! none. The lines are put together by compositions, which can go along a line either way.

use super::classes::Why;
use super::graph::{Id, Shape};
use super::{By, Cc};
use antt_values::{Map, Node, Set, Tm};
use std::collections::VecDeque;
use std::rc::Rc;

/// Which of the proofs from the same equations is read.
#[derive(Clone, Copy, PartialEq)]
pub struct Manner {
    /// Two terms that are built alike of equal parts go by their parts, also if an equation has them for its sides.
    pub by_parts: bool,
    /// Steps in one direction that do not wait for each other are taken on one line.
    pub at_once: bool,
    /// Parts are brought into step from the end of their ways.
    pub from_the_end: bool,
    /// The terms on a short way are compared, so that it goes round by no step between two that convert.
    pub compares: bool,
    /// A part that waits goes along with the steps of the others, if they lead it back: their types may go away and return.
    /// Not together with `at_once`.
    pub carries: bool,
}

impl Manner {
    pub const FIRST: Manner = Manner {
        by_parts: false,
        at_once: true,
        from_the_end: false,
        compares: false,
        carries: false,
    };
}

/// How many terms such a way has at most, and the steps of one comparison.
const COMPARED: (usize, u64) = (16, 2_000);

/// One line: the equations by which it goes, and whether from left to right.
#[derive(Clone)]
pub struct Line {
    pub by: Vec<u32>,
    pub forward: bool,
}

pub struct Proof {
    /// under one dimension
    pub body: Tm,
    pub lines: Vec<Line>,
    /// the equations that laws gave, each after those that its proof takes, with the lines of that proof
    pub laws: Vec<(u32, Vec<Line>)>,
}

impl Proof {
    /// The equations that it takes, each once, the first first; with those of the laws' proofs.
    pub fn takes(&self) -> Vec<u32> {
        let (laws, mut seen) = (self.laws.iter().flat_map(|it| &it.1), Set::default());
        let all = self.lines.iter().chain(laws).flat_map(|it| &it.by);
        all.copied().filter(|&e| seen.insert(e)).collect()
    }
}

/// How many lines one nest of compositions takes at most.
const GROUP: usize = 24;

/// An equation, and whether it is taken from left to right.
type Key = (u32, bool);

#[derive(Default)]
struct Steps {
    keys: Vec<Key>,
    /// of each step, how many have to be over before it begins
    after: Vec<u32>,
}

enum Hop {
    By(u32),
    /// a term, at each place of which the side that the step leaves goes by the equation
    Along(Tm, Key),
    /// the step of this number on another way
    Of(usize, u32),
    /// The way of each part, with the steps of this hop at which it takes its own; `None`: at all. The last may be the type's.
    Parts(Id, Vec<(usize, Option<Vec<u32>>)>),
}

struct Way {
    /// those that take steps, each with the number of steps before it
    hops: Vec<(Hop, u32)>,
    /// the term before each hop and after the last: as it stands, and where its type has to be inferred
    rests: Vec<[(Tm, Id); 2]>,
    steps: Rc<Steps>,
}

/// The way asks for itself.
struct Round;

struct Reader<'r, 't, 'a, 'h> {
    cc: &'r mut Cc<'t, 'a, 'h>,
    manner: Manner,
    ways: Vec<Way>,
    known: Map<[Id; 2], usize>,
    under_way: Set<[Id; 2]>,
    /// pairs that are built alike, whose parts are equal only because they are
    not_by_parts: Set<[Id; 2]>,
    written: Map<(usize, [u32; 3], bool), Tm>,
    laws: Vec<(u32, Vec<Line>)>,
    by_laws: Map<(u32, u32), Tm>,
}

impl Cc<'_, '_, '_> {
    /// A path between two terms of one class, at the type `ty`.
    pub fn read_off(&mut self, [from, to]: [Id; 2], ty: Tm, manner: Manner) -> Proof {
        let mut reader = Reader {
            cc: self,
            manner,
            ways: Vec::new(),
            known: Map::default(),
            under_way: Set::default(),
            not_by_parts: Set::default(),
            written: Map::default(),
            laws: Vec::new(),
            by_laws: Map::default(),
        };
        let way = reader
            .way(from, to)
            .ok()
            .expect("the unions come one after another");
        let (body, lines) = reader.composed(way, ty, 1);
        let laws = reader.laws;
        Proof { body, lines, laws }
    }
}

impl Reader<'_, '_, '_, '_> {
    fn way(&mut self, from: Id, to: Id) -> Result<usize, Round> {
        self.cc.tc.m.deeper();
        if let Some(&known) = self.known.get(&[from, to]) {
            return Ok(known);
        }
        let both = [from.min(to), from.max(to)];
        if !self.under_way.insert(both) {
            return Err(Round);
        }
        let made = self.new_way(from, to);
        self.under_way.remove(&both);
        self.ways.push(made?);
        self.known.insert([from, to], self.ways.len() - 1);
        Ok(self.ways.len() - 1)
    }

    fn new_way(&mut self, from: Id, to: Id) -> Result<Way, Round> {
        let path = self.cc.s.classes.way(from, to);
        self.cc.tc.spend(path.len() as u64 / 2);
        let s = &self.cc.s;
        let likeness = Vec::from_iter(path.iter().map(|it| s.classes.likeness(&s.graph, it.0)));
        let (mut last, mut place, mut form) = (Map::default(), Map::default(), Map::default());
        for (k, it) in likeness.iter().enumerate() {
            last.extend(it.as_ref().map(|it| (it, k)));
            place.insert(path[k].0, k);
            form.insert(s.by_computing.root(path[k].0), k);
        }
        let forms_of = |r: &Self, n: Id| {
            [n, r.cc.s.by_computing.shortest(n)].map(|it| (r.cc.s.graph[it].term, it))
        };
        let (mut hops, mut steps) = (Vec::new(), Vec::new());
        let mut forms = vec![forms_of(self, from).to_vec()];
        // how many unions up to each term are by more than computing, and how many by equations
        let upto = Vec::from_iter(path.iter().scan([0, 0], |n, it| {
            n[0] += u32::from(it.1 != Why::Computes);
            n[1] += u32::from(matches!(it.1, Why::By(_)));
            Some(*n)
        }));
        let mut k = 0;
        while k + 1 < path.len() {
            let here = path[k].0;
            let computes = |to: usize| upto[to][0] == upto[k][0];
            let alike = (likeness[k].as_ref().map(|it| last[&it]))
                .filter(|&to| to > k && !computes(to))
                .filter(|&to| self.manner.by_parts || to > k + 1 && upto[to][1] == upto[k][1])
                .filter(|&to| !self.not_by_parts.contains(&[here, path[to].0]));
            let other = |&e: &u32| {
                let (s, it) = (&self.cc.s, &self.cc.s.equations[e as usize]);
                let sides = it.is_given(s.left_out, s.plain).then_some(it.sides)?;
                Some((*place.get(&sides[usize::from(sides[0] == here)])?, e))
            };
            let all = self
                .cc
                .s
                .sides_of
                .get(&here)
                .filter(|_| !self.manner.by_parts);
            let written = (all.into_iter().flatten().rev().filter_map(other))
                .filter(|it| it.0 > k && it.0 >= alike.unwrap_or(0) && !computes(it.0))
                .max_by_key(|it| it.0);
            let compared = self.manner.compares && path.len() <= COMPARED.0;
            let mut later = (k + 1..path.len())
                .rev()
                .filter(|&to| compared && !computes(to));
            let converts = (later.find(|&to| self.cc.convert([here, path[to].0], COMPARED.1)))
                .unwrap_or(form[&self.cc.s.by_computing.root(here)]);
            let (next, why) = match (written, alike) {
                _ if converts > k => (converts, Why::Computes),
                (Some((to, e)), _) => (to, Why::By(e)),
                (None, Some(to)) => (to, Why::Parts),
                (None, None) => (k + 1, path[k + 1].1),
            };
            let there = path[next].0;
            let hop = match why {
                Why::Computes => None,
                Why::By(e) => Some(self.by(e, here)?),
                Why::Parts => match self.parts(here, there) {
                    Err(Round) if (next, why) != (k + 1, path[k + 1].1) => {
                        self.not_by_parts.insert([here, there]);
                        continue;
                    }
                    it => Some(it?),
                },
            };
            match hop {
                Some((Hop::Parts(n, parts), it)) if it.keys.is_empty() => {
                    let parts = Vec::from_iter(parts.iter().map(|it| (it.0, [0; 2])));
                    let of_short_parts = self.of_parts(n, &parts, 0, false);
                    (forms.last_mut().expect("a rest")).push((of_short_parts, n));
                }
                Some(it) => {
                    hops.push(it.0);
                    steps.push(it.1);
                    forms.push(Vec::new());
                }
                None => {}
            }
            (forms.last_mut().expect("a rest")).extend(forms_of(self, there));
            k = next;
        }
        let all = steps.iter().map(|it| it.keys.len() as u64);
        self.cc
            .tc
            .spend(if steps.len() > 1 { all.sum() } else { 0 });
        // (where it has to compare two forms, a short one spares the kernel the comparison of two long ones)
        let m = &*self.cc.tc.m;
        let rest = |all: &Vec<(Tm, Id)>| {
            [false, true].map(|head| {
                let length = |t| if all.len() > 2 { m.terms.weight(t) } else { 0 };
                let price = |it: &&(Tm, Id)| (head && !m.infers(it.0), length(it.0));
                *all.iter().min_by_key(price).expect("a term")
            })
        };
        let starts = steps.iter().scan(0, |n, it| {
            *n += it.keys.len() as u32;
            Some(*n - it.keys.len() as u32)
        });
        Ok(Way {
            hops: hops.into_iter().zip(starts).collect(),
            rests: forms.iter().map(rest).collect(),
            steps: one_after_another(steps),
        })
    }

    fn by(&mut self, e: u32, from: Id) -> Result<(Hop, Rc<Steps>), Round> {
        let it = &self.cc.s.equations[e as usize];
        let keys = vec![(e, it.sides[0] == from)];
        if let By::Law { from: [a, b], .. } = it.by {
            self.way(a, b)?;
        }
        let after = vec![0];
        Ok((Hop::By(e), Rc::new(Steps { keys, after })))
    }

    fn parts(&mut self, from: Id, to: Id) -> Result<(Hop, Rc<Steps>), Round> {
        let graph = &self.cc.s.graph;
        let types = graph[from]
            .of
            .zip(graph[to].of)
            .filter(|_| !graph[from].tells);
        let both = graph
            .parts(from)
            .iter()
            .copied()
            .zip(graph.parts(to).iter().copied());
        let both = Vec::from_iter(both.chain(types));
        let mut ways = Vec::new();
        for (a, b) in both {
            ways.push(self.way(a, b)?);
        }
        let all = Vec::from_iter(ways.iter().map(|&w| &self.ways[w].steps));
        let (steps, mut at) = side_by_side(&all, self.manner.from_the_end);
        let applied = matches!(self.cc.s.graph[from].shape, Shape::App | Shape::Proj(_));
        for (k, (way, at)) in ways.iter_mut().zip(&mut at).enumerate() {
            if let Some(own) = at.as_mut().filter(|_| self.manner.carries) {
                (*way, *own) = self.carried((*way, own), &steps.keys, applied && k == 0);
            }
        }
        let placed = at.iter().flatten().map(Vec::len).sum::<usize>();
        self.cc.tc.spend(placed as u64);
        Ok((Hop::Parts(from, ways.into_iter().zip(at).collect()), steps))
    }

    /// The side that the step leaves, and the other.
    fn sides(&self, (e, forward): Key) -> [Tm; 2] {
        let sides = self.cc.s.equations[e as usize].sides;
        [!forward, forward].map(|it| self.cc.s.graph[sides[usize::from(it)]].term)
    }

    fn replaced(&mut self, t: Tm, old: Tm, new: Tm) -> Tm {
        (self.cc.tc.m).rewrite(t, &mut |m, it, under| {
            (it == m.shift(old, under)).then(|| m.shift(new, under))
        })
    }

    /// The way of a part that, while it waits, goes along with the steps of the others as far as they lead it back; and at which of all it moves.
    fn carried(
        &mut self,
        (way, own): (usize, &[u32]),
        keys: &[Key],
        head: bool,
    ) -> (usize, Vec<u32>) {
        let (n, mut made, mut at) = (self.ways[way].rests[0][0].1, Vec::new(), Vec::new());
        for k in 0..=own.len() as u32 {
            let [after, before] =
                [k.checked_sub(1), Some(k)].map(|k| own.get(k? as usize).copied());
            let waits = self.on(way, [k; 2], 0, head);
            let (mut now, from) = (waits, at.len());
            for s in after.map_or(0, |s| s + 1)..before.unwrap_or(keys.len() as u32) {
                let [left, right] = self.sides(keys[s as usize]);
                let next = self.replaced(now, left, right);
                if next != now {
                    made.push((Hop::Along(now, keys[s as usize]), now));
                    at.push(s);
                    now = next;
                }
            }
            if now != waits {
                made.truncate(from);
                at.truncate(from);
            }
            made.extend(before.map(|_| (Hop::Of(way, k), waits)));
            at.extend(before);
        }
        let last = self.on(way, [own.len() as u32; 2], 0, head);
        let rests = made.iter().map(|it| it.1).chain([last]);
        let rests = rests.map(|t| [(t, n); 2]).collect();
        let steps = Rc::new(Steps {
            keys: at.iter().map(|&s| keys[s as usize]).collect(),
            after: (0..at.len() as u32).collect(),
        });
        let hops = made.into_iter().map(|it| it.0).zip(0..).collect();
        self.ways.push(Way { hops, rests, steps });
        (self.ways.len() - 1, at)
    }

    fn term(&mut self, n: Id, depth: u32) -> Tm {
        self.cc.tc.m.shift(self.cc.s.graph[n].term, depth)
    }

    /// The term on the way while it takes the steps `from..to` along the innermost of `depth` dimensions; if these are none, as it waits there.
    fn on(&mut self, way: usize, [from, to]: [u32; 2], depth: u32, head: bool) -> Tm {
        self.cc.tc.m.deeper();
        let it = &self.ways[way];
        let k = it.hops.partition_point(|it| it.1 <= from);
        let rest = match k.checked_sub(1) {
            None => Some(0),
            Some(_) if from as usize == it.steps.keys.len() => Some(k),
            Some(k) => (from == to && it.hops[k].1 == from).then_some(k),
        };
        if let Some(k) = rest {
            let (t, n) = it.rests[k][usize::from(head)];
            let t = self.cc.tc.m.shift(t, depth);
            if !head || self.cc.tc.m.infers(t) || matches!(self.cc.tc.m.node(t), Node::Rec(..)) {
                return t;
            }
            let ty = self.cc.type_of(n).map(|ty| self.term(ty, depth));
            return ty.map_or(t, |ty| self.cc.tc.mk(Node::The(ty, t)));
        }
        let key = (way, [from, to, depth], head);
        if let Some(&known) = self.written.get(&key) {
            return known;
        }
        let t = match &it.hops[k - 1] {
            &(Hop::By(e), _) => self.along(e, depth),
            &(Hop::Of(way, step), _) => self.on(way, [step, step + 1], depth, head),
            &(Hop::Along(t, key), _) => {
                let [t, left] = [t, self.sides(key)[0]].map(|it| self.cc.tc.m.shift(it, depth));
                let line = self.along(key.0, depth);
                self.replaced(t, left, line)
            }
            (Hop::Parts(n, parts), start) => {
                let own = |(way, at): &(usize, Option<Vec<u32>>)| {
                    let before = |s: u32| match at {
                        Some(at) => at.partition_point(|&it| it < s - start) as u32,
                        None => s - start,
                    };
                    (*way, [from, to].map(before))
                };
                let (n, parts) = (*n, Vec::from_iter(parts.iter().map(own)));
                self.of_parts(n, &parts, depth, head)
            }
        };
        self.written.insert(key, t);
        t
    }

    /// A term like `n`, whose parts are on these ways. A record value under a projection gives way to its field.
    fn of_parts(&mut self, n: Id, parts: &[(usize, [u32; 2])], depth: u32, head: bool) -> Tm {
        let (shape, count) = (self.cc.s.graph[n].shape, self.cc.s.graph.parts(n).len());
        let mut own = Vec::new();
        for (k, &(way, steps)) in parts[..count].iter().enumerate() {
            let head = k == 0 && matches!(shape, Shape::App | Shape::Proj(_));
            own.push(self.on(way, steps, depth, head));
        }
        let t = match shape {
            Shape::Whole => self.term(n, depth),
            _ => self.cc.remade(shape, &own, depth),
        };
        let t = self.cc.tc.m.reduced(t);
        match parts.get(count) {
            Some(&(way, steps)) if head && shape == Shape::Whole => {
                let ty = self.on(way, steps, depth, false);
                self.cc.tc.mk(Node::The(ty, t))
            }
            _ => t,
        }
    }

    /// The equation's path, at the innermost of `depth` dimensions.
    fn along(&mut self, e: u32, depth: u32) -> Tm {
        let it = &self.cc.s.equations[e as usize];
        let By::Law { law, from } = it.by else {
            let (path, i) = (
                self.cc.tc.m.shift(it.term, depth),
                self.cc.tc.m.out().var(0),
            );
            return self.cc.tc.mk(Node::ExtApp(path, &[i]));
        };
        if let Some(&known) = self.by_laws.get(&(e, depth)) {
            return known;
        }
        let ty = self.cc.ty(from[0]);
        let ty = self.cc.written(ty, antt_values::Val::NONE);
        let (body, lines) = self.composed(self.known[&from], ty, depth);
        if self.laws.iter().all(|it| it.0 != e) {
            self.laws.push((e, lines));
        }
        let t = self.cc.concluded(law, from, (body, ty), depth);
        self.by_laws.insert((e, depth), t);
        t
    }

    /// The whole way, along the innermost of `depth` dimensions, at `ty`, which is outside them.
    fn composed(&mut self, way: usize, ty: Tm, depth: u32) -> (Tm, Vec<Line>) {
        let (steps, mut runs) = (self.ways[way].steps.clone(), Vec::<[u32; 2]>::new());
        for s in 0..steps.keys.len() as u32 {
            let forward = |s: u32| steps.keys[s as usize].1;
            match runs.last_mut() {
                Some([from, to])
                    if self.manner.at_once
                        && steps.after[s as usize] <= *from
                        && forward(s) == forward(*from) =>
                {
                    *to = s + 1
                }
                _ => runs.push([s, s + 1]),
            }
        }
        let mut lines = Vec::new();
        let body = self.in_a_row(way, &runs, (ty, depth), &mut lines);
        lines.sort_by_key(|it| it.0);
        let told = |(_, [from, to]): (u32, [u32; 2])| Line {
            by: (from..to).map(|s| steps.keys[s as usize].0).collect(),
            forward: steps.keys[from as usize].1,
        };
        (body, lines.into_iter().map(told).collect())
    }

    /// These runs of steps, one after another. Many are put together in groups, so that no composition is deep, or names all variables.
    /// `lines`: those that move something; a step that a type alone takes does not.
    fn in_a_row(
        &mut self,
        way: usize,
        runs: &[[u32; 2]],
        (ty, depth): (Tm, u32),
        lines: &mut Vec<(u32, [u32; 2])>,
    ) -> Tm {
        self.cc.tc.m.deeper();
        let (steps, all) = (
            self.ways[way].steps.clone(),
            runs.chunks(runs.len().div_ceil(GROUP).max(1)),
        );
        let all = Vec::from_iter(all);
        let forward = |k: usize| all[k].len() > 1 || steps.keys[all[k][0][0] as usize].1;
        let mut line = |r: &mut Self, k: usize, depth: u32| {
            let &[run] = all[k] else {
                return r.in_a_row(way, all[k], (ty, depth), lines);
            };
            let t = r.on(way, run, depth, false);
            lines.extend(r.cc.tc.m.terms.mentions(t, 0, 1).then_some((run[0], run)));
            t
        };
        let ends = [
            runs.first().map_or(0, |it| it[0]),
            runs.last().map_or(0, |it| it[1]),
        ];
        let at = |k: usize| [all.get(k).map_or(ends[1], |it| it[0][0]); 2];
        // The first line that goes forward is the floor. Each composition takes the line before what is done, the line after it, or both.
        let floor = (0..all.len()).find(|&k| forward(k));
        let (mut before, mut after) =
            floor.map_or((all.len().min(1), all.len().min(1)), |k| (k, k + 1));
        let mut body = match floor {
            Some(k) => line(self, k, depth),
            None => self.on(way, at(after), depth, false),
        };
        let of = self.cc.tc.m.shift(ty, depth);
        let [zero, one, i] = [Node::Zero, Node::One, Node::Var(0)].map(|it| self.cc.tc.mk(it));
        let faces = [zero, one].map(|end| self.cc.tc.mk(Node::Eq(i, end)));
        while before > 0 || after < all.len() {
            let up = before > 0 || forward(after);
            let left = match before.checked_sub(1) {
                Some(k) => line(self, k, depth + 1),
                None => self.on(way, [ends[0]; 2], depth + 1, false),
            };
            let takes = after < all.len() && forward(after) == up;
            let right = match takes {
                true => line(self, after, depth + 1),
                false => self.on(way, at(after), depth + 1, false),
            };
            (before, after) = (before.saturating_sub(1), after + usize::from(takes));
            let [r, s] = if up { [zero, one] } else { [one, zero] };
            let tubes = [[faces[0], left], [faces[1], right]];
            let j = self.cc.tc.m.name("j");
            body = (self.cc.tc.m.out()).named(Node::HCom([r, s, of, body], &tubes), &[j, j]);
        }
        body
    }
}

fn one_after_another(mut all: Vec<Rc<Steps>>) -> Rc<Steps> {
    if all.len() == 1 {
        return all.remove(0);
    }
    let mut whole = Steps::default();
    for it in all {
        let before = whole.keys.len() as u32;
        whole.keys.extend(&it.keys);
        whole.after.extend(it.after.iter().map(|n| before + n));
    }
    Rc::new(whole)
}

/// One row of steps that holds each of these rows, and where each has its steps in it. A step is taken if no row has it still to come
/// to; of such, the turn goes round. If there is none, no order has all rows in step.
fn side_by_side(rows: &[&Rc<Steps>], from_the_end: bool) -> (Rc<Steps>, Vec<Option<Vec<u32>>>) {
    let moving = Vec::from_iter((0..rows.len()).filter(|&r| !rows[r].keys.is_empty()));
    let one = |&r: &usize| Rc::ptr_eq(rows[r], rows[moving[0]]);
    if moving.iter().all(one) {
        let at = rows.iter().map(|it| it.keys.is_empty().then(Vec::new));
        let steps = moving.first().map(|&r| rows[r].clone());
        return (steps.unwrap_or_default(), at.collect());
    }
    let key = |r: usize, k: usize| {
        let keys = &rows[r].keys;
        (k < keys.len()).then(|| keys[if from_the_end { keys.len() - 1 - k } else { k }])
    };
    let (mut left, mut holders) = (Map::<_, u32>::default(), Map::<_, usize>::default());
    for &r in &moving {
        for &it in &rows[r].keys {
            let count = left.entry((r, it)).or_default();
            *holders.entry(it).or_default() += usize::from(*count == 0);
            *count += 1;
        }
    }
    // the rows whose next step each is; and by direction those steps that may be taken, the first to be so first
    let (mut next, mut free) = (
        Map::<_, Vec<usize>>::default(),
        [const { VecDeque::new() }; 2],
    );
    let (mut at, mut keys) = (vec![Vec::new(); rows.len()], Vec::<Key>::new());
    let (mut come, mut first) = (moving.clone(), 0);
    loop {
        for r in come {
            if let Some(it) = key(r, at[r].len()) {
                let all = next.entry(it).or_default();
                all.push(r);
                free[usize::from(it.1)].extend((all.len() == holders[&it]).then_some(it));
            }
        }
        let along = keys.last().is_none_or(|it| it.1);
        let now = (free[usize::from(along)].pop_front())
            .or_else(|| free[usize::from(!along)].pop_front());
        let at_odds = || {
            first += moving[first..]
                .iter()
                .take_while(|&&r| key(r, at[r].len()).is_none())
                .count();
            moving.get(first).and_then(|&r| key(r, at[r].len()))
        };
        let Some(now) = now.or_else(at_odds) else {
            break;
        };
        come = next.remove(&now).expect("a row's next step");
        for &r in &come {
            at[r].push(keys.len() as u32);
            let count = left.get_mut(&(r, now)).expect("counted");
            *count -= 1;
            *holders.get_mut(&now).expect("counted") -= usize::from(*count == 0);
        }
        keys.push(now);
    }
    if from_the_end {
        keys.reverse();
        let last = keys.len() as u32 - 1;
        (at.iter_mut()).for_each(|it| *it = it.iter().rev().map(|s| last - s).collect());
    }
    let mut after = vec![0; keys.len()];
    for &r in &moving {
        for (&s, &own) in at[r].iter().zip(&rows[r].after) {
            let over = own.checked_sub(1).map_or(0, |it| at[r][it as usize] + 1);
            after[s as usize] = over.max(after[s as usize]);
        }
    }
    (
        Rc::new(Steps { keys, after }),
        at.into_iter().map(Some).collect(),
    )
}
