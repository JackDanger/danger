// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which terms are equal in the case at hand, and why.
//!
//! Two terms are the *same* if a path joins them at their one type. They are *alike* if they are the same, or have one head over
//! parts that are alike, whatever their types: keys fit by that, and lines.rs looks for a path where it holds.
//!
//! Each join of two classes adds one edge to a forest. The way between two terms never changes once they are joined, and an edge's
//! reason names only terms that were joined before it, so no proof is circular.

use super::proof::{Of, P, Pf};
use super::terms::{Code, Head, N};
use super::told::Count;
use super::trail::{Lists, Marks, Now, Number, Row, Stack, Table, Undo, undone};
use super::{Search, Stop, Try};
use crate::int::Int;
use antt_values::{ConId, Val};
use std::cell::Cell;
use std::hash::{Hash, Hasher};

/// The count of terms. A case may have twice as many in sight.
pub const TERMS: u64 = 30_000;
/// A search may read so many times that count, with what is not in sight and what closed cases and failed tries have left.
pub const READ: u64 = 8;

/// How many terms computing brings before its first pause.
const PAUSE: u64 = 400;

/// The flags of a term in `Equal::state`.
const ADDED: u8 = 1;
const SEEN: u8 = 2;
const DENIED: u8 = 4;
pub(super) const COMPUTED: u8 = 8;

undone! {
    /// Terms in classes. A row holds a term as its number plus one, and 0 stands for the row's own term.
    pub struct Classes {
        root: Row<u32>,
        /// a ring through the class
        next: Row<u32>,
        /// for a root: how many other terms its class has
        others: Row<u32>,
    }
}

fn or_itself(it: u32, n: N) -> N {
    it.checked_sub(1).map_or(n, N)
}

impl Classes {
    fn root(&self, n: N) -> N {
        or_itself(self.root.get(n.0), n)
    }

    fn all(&self, n: N) -> impl Iterator<Item = N> {
        let next = move |&it: &N| Some(or_itself(self.next.get(it.0), it)).filter(|&it| it != n);
        std::iter::successors(Some(n), next)
    }

    /// The two terms, that of the smaller class first.
    fn smaller_first(&self, a: N, b: N) -> (N, N) {
        let size = |n| self.others.get(self.root(n).0);
        if size(a) > size(b) { (b, a) } else { (a, b) }
    }

    /// The class of the root `gone` enters that of the root `stays`. Gives the terms that have moved.
    fn unite(&mut self, gone: N, stays: N) -> Vec<N> {
        let all = Vec::from_iter(self.all(gone));
        all.iter().for_each(|it| self.root.set(it.0, stays.0 + 1));
        let [x, y] = [gone, stays].map(|it| or_itself(self.next.get(it.0), it).0 + 1);
        self.next.set(gone.0, y);
        self.next.set(stays.0, x);
        let others = self.others.get(stays.0) + all.len() as u32;
        self.others.set(stays.0, others);
        all
    }
}

/// Why two terms are to be joined.
#[derive(Clone, Copy)]
enum Why {
    Given(P),
    /// one head over parts that are the same
    Parts,
    /// The first computes to the second once these terms stand in place of its parts at these positions.
    Computes([Option<(u32, N)>; 2]),
    /// They are the fields at this position of these two values.
    Field(N, N, u32),
    /// They are only alike.
    Alike,
}

pub struct Edge {
    ends: (N, N),
    why: Why,
    proof: Cell<Option<P>>,
}

/// How one term is led to another that is the same.
enum Led {
    /// the edges, each with the term at which it begins
    Way(Vec<(u32, N)>),
    /// by these pairs of parts, each with its position
    Parts(Vec<(u32, N, N, Led)>),
}

impl Led {
    fn edges(&self, into: &mut Vec<u32>) {
        let mut todo = vec![self];
        while let Some(it) = todo.pop() {
            match it {
                Led::Way(way) => into.extend(way.iter().map(|it| it.0)),
                Led::Parts(all) => todo.extend(all.iter().map(|it| &it.3)),
            }
        }
    }
}

/// Marks for a walk up the forest, and the number of the walk.
#[derive(Default)]
pub struct Walked(Vec<u32>, u32);

impl Undo for Walked {
    fn mark(&self, _: &mut Marks) {}
    fn back(&mut self, _: &mut &[u64]) {}
}

undone! {
    pub struct Equal {
        /// the terms in sight, in the order in which they came
        pub seen: Stack<N>,
        /// for each join of two classes: the root that went, and the root that stayed
        pub joined: Stack<(N, N)>,
        /// the same for the classes of terms that are alike
        pub joined_alike: Stack<(N, N)>,
        /// the terms of those classes that went
        pub moved: Stack<N>,
        /// a proof of an empty type, and that type
        pub clash: Now<Option<(P, Val)>>,
        /// pairs that are alike, and were not the same when that was found
        pub unsure: Stack<(N, N)>,
        state: Row<u8>,
        same: Classes,
        alike: Classes,
        /// for a root: the term that shows the form of the class, plus one
        form: Row<u32>,
        /// what is to be joined, and how far that has been done
        edges: Stack<Edge>,
        followed: Number,
        /// for a term: the next toward the root of its tree, plus one, and the edge to it
        up: Row<(u32, u32)>,
        walked: Walked,
        /// the users of a term as a linked list: `used` has its last cell, counted from 1; a cell has a user and the cell before
        used: Row<u32>,
        uses: Stack<(N, u32)>,
        /// likewise, the terms filed under a fingerprint
        filed: Table<u64, u32>,
        files: Stack<(N, u32)>,
        denied: Stack<(N, N, P, Val)>,
        denials: Lists<N, u32>,
        /// terms that may compute by now, and how far these have been looked at
        pub(super) may_compute: Stack<N>,
        pub(super) looked_at: Number,
        /// how many terms computing has brought, and at how many it pauses, so that the goal is tested
        pub(super) computed: Number,
        pause_at: Number,
        /// how many joins and unsure pairs there were when these were last looked at
        rechecked: Number,
    }
}

impl Equal {
    pub fn bytes(&self) -> usize {
        self.edges.len() * 64 + (self.uses.len() + self.files.len() + self.unsure.len()) * 32
    }
}

impl Search<'_, '_, '_> {
    pub(super) fn is(&self, n: N, flag: u8) -> bool {
        self.looks();
        self.equal.state.get(n.0) & flag != 0
    }

    pub(super) fn becomes(&mut self, n: N, flag: u8) {
        let state = self.equal.state.get(n.0);
        self.equal.state.set(n.0, state | flag);
    }

    /// Puts the term and its parts into the graph, where congruence reaches them.
    pub fn add(&mut self, n: N) {
        if self.is(n, ADDED) {
            return;
        }
        let mut todo = vec![(n, false)];
        while let Some((n, ready)) = todo.pop() {
            if self.is(n, ADDED) {
                continue;
            } else if !ready {
                todo.push((n, true));
                let new = self.kids(n).iter().filter(|&&it| !self.is(it, ADDED));
                todo.extend(new.rev().map(|&it| (it, false)));
                continue;
            }
            self.becomes(n, ADDED);
            self.toil(2 + self.kids(n).len() as u64);
            if self.rank(n) > 0 {
                self.equal.form.set(n.0, n.0 + 1);
            }
            for k in 0..self.kids(n).len() {
                let (kid, all) = (self.kid(n, k), &mut self.equal);
                all.uses.push((n, all.used.get(kid.0)));
                all.used.set(kid.0, all.uses.len() as u32);
            }
            self.file(n);
            if let Some(twin) = self.twin(n).filter(|&it| self.is(it, ADDED)) {
                let path = self.converts(n, twin);
                self.queue_join(n, twin, Why::Given(path));
            }
        }
    }

    pub fn is_added(&self, n: N) -> bool {
        self.is(n, ADDED)
    }

    /// Brings the term into sight, with the parts that [`Search::counts`].
    pub fn see(&mut self, n: N) {
        self.add(n);
        let mut todo = vec![n];
        while let Some(n) = todo.pop() {
            if self.is(n, SEEN) {
                continue;
            }
            self.becomes(n, SEEN);
            self.toil(2);
            self.equal.seen.push(n);
            self.look_again(n);
            if let Head::Code(Code::Lam, _) = self.head(n) {
                for it in self.named_in_calls(n) {
                    self.add(it);
                    todo.push(it);
                }
            }
            for k in (0..self.kids(n).len()).rev() {
                if !self.is(self.kid(n, k), SEEN) && self.counts(n, k) {
                    todo.push(self.kid(n, k));
                }
            }
        }
    }

    pub fn is_seen(&self, n: N) -> bool {
        self.is(n, SEEN)
    }

    pub fn root(&self, n: N) -> N {
        self.looks();
        self.equal.same.root(n)
    }

    pub fn same(&self, a: N, b: N) -> bool {
        self.root(a) == self.root(b)
    }

    /// The root among the terms that are alike.
    pub fn root_alike(&self, n: N) -> N {
        self.looks();
        self.equal.alike.root(n)
    }

    pub fn alike(&self, a: N, b: N) -> bool {
        self.root_alike(a) == self.root_alike(b)
    }

    fn paid(&self, all: impl Iterator<Item = N>) -> Vec<N> {
        let all = Vec::from_iter(all);
        self.owes(1 + all.len() as u64 / 2);
        all
    }

    /// The terms that are the same as it, itself first.
    pub fn class(&self, n: N) -> Vec<N> {
        self.paid(self.equal.same.all(n))
    }

    /// No other term is alike.
    pub fn is_alone(&self, n: N) -> bool {
        self.equal.alike.all(n).nth(1).is_none()
    }

    /// No other term is the same as it.
    pub fn has_no_equal(&self, n: N) -> bool {
        self.equal.same.others.get(self.root(n).0) == 0
    }

    pub fn class_alike(&self, n: N) -> Vec<N> {
        self.paid(self.equal.alike.all(n))
    }

    /// The terms in the graph of which this term is a part, once for each place; the last added first.
    pub fn users_of(&self, n: N) -> impl Iterator<Item = N> {
        let cell = |k: u32| Some(self.equal.uses[k.checked_sub(1)? as usize]);
        std::iter::successors(cell(self.equal.used.get(n.0)), move |it| cell(it.1)).map(|it| it.0)
    }

    /// The terms in the graph of which a term of this class is a part.
    pub fn users(&self, n: N) -> Vec<N> {
        let all = self.class(n).into_iter();
        self.paid(all.flat_map(|it| self.users_of(it)))
    }

    /// How well it shows the form of its class; 0 if not at all.
    fn rank(&self, n: N) -> u8 {
        match self.head(n) {
            Head::Num(_) => 2,
            Head::Suc | Head::Lit(_) | Head::Con(_) | Head::Rec(_) => 1,
            Head::Data(..) | Head::Record(..) | Head::Path | Head::Type(_) => 1,
            Head::Code(..) => 1,
            _ => u8::from(self.node(n).val.tag() == antt_values::Tag::Lam),
        }
    }

    /// The term of the class that shows its form: a numeral if any; else `suc`, a constructor, literal, record, code or type former.
    pub fn form(&self, n: N) -> Option<N> {
        let it = self.equal.form.get(self.root(n).0).checked_sub(1).map(N);
        it.or_else(|| (self.rank(n) > 0).then_some(n))
    }

    fn queue_join(&mut self, a: N, b: N, why: Why) {
        let (ends, proof) = ((a, b), Cell::new(None));
        self.equal.edges.push(Edge { ends, why, proof });
    }

    /// Has [`Search::follow`] join the ends of the path.
    pub fn join(&mut self, path: P) {
        let (a, b) = self.ends_of(path);
        self.add(a);
        self.add(b);
        self.queue_join(a, b, Why::Given(path));
    }

    /// An equation waits to be followed.
    pub fn has_to_follow(&self) -> bool {
        self.equal.followed.at() < self.equal.edges.len()
    }

    /// `n` computes to `to` once these terms, each the same as the part at that position, stand in place of the parts.
    pub(super) fn computes(&mut self, n: N, by: [Option<(u32, N)>; 2], to: N) {
        self.queue_join(n, to, Why::Computes(by));
    }

    /// Joins them as alike only: no path is known between them, and their types may differ.
    pub(super) fn join_alike(&mut self, a: N, b: N) {
        self.queue_join(a, b, Why::Alike);
    }

    /// `no` is a function from `a ≡ b` to the empty type `empty`, so the case is closed once the two are the same.
    pub fn apart(&mut self, a: N, b: N, no: P, empty: Val) {
        let k = self.equal.denied.len() as u32;
        self.equal.denied.push((a, b, no, empty));
        for n in [a, b] {
            self.add(n);
            self.becomes(n, DENIED);
            self.equal.denials.push(n, k);
        }
        self.does_it_clash(k);
    }

    fn does_it_clash(&mut self, k: u32) {
        let (a, b, no, empty) = self.equal.denied[k as usize];
        if self.same(a, b) && self.clash().is_none() {
            let path = self.explain(a, b);
            let it = self.app(no, &[path], Of::Type(empty));
            self.clashes(it, empty);
        }
    }

    /// The denied equations of the case.
    pub fn denied(&self) -> &[(N, N, P, Val)] {
        &self.equal.denied
    }

    pub fn clashes(&mut self, p: P, empty: Val) {
        if self.equal.clash.get().is_none() {
            self.equal.clash.set(Some((p, empty)));
        }
    }

    pub fn clash(&self) -> Option<(P, Val)> {
        *self.equal.clash.get()
    }

    /// Follows equations, constructors and computation, to their end, a clash or a pause (`has_paused`).
    pub fn follow(&mut self) -> Try {
        self.follow_until(None)
    }

    /// The same, but no further than until these two are the same.
    pub fn follow_until(&mut self, wanted: Option<(N, N)>) -> Try {
        self.computed.began = self.equal.computed;
        while self.clash().is_none() && !wanted.is_some_and(|(a, b)| self.same(a, b)) {
            let read = self.terms.counted / READ;
            if read.max(self.equal.seen.len() as u64 / 2) > self.most(TERMS) {
                self.broken.at(Count::Terms);
                return Err(Stop::Count(Count::Terms));
            }
            let all = &mut self.equal;
            if all.followed.at() < all.edges.len() {
                all.followed.0 += 1;
                let edge = all.followed.0 as u32 - 1;
                self.go_along(edge);
            } else if let Some(&n) = all.may_compute.get(all.looked_at.at()) {
                if all.computed.0 > all.pause_at.0.max(PAUSE) {
                    break;
                }
                self.equal.looked_at.0 += 1;
                self.has_steps()?;
                self.compute(n)?;
            } else if !self.recheck()? {
                break;
            }
        }
        Ok(())
    }

    /// Whether computing has paused; it then goes on until it has brought twice as many terms.
    pub fn has_paused(&mut self) -> bool {
        let paused = self.is_yet_to_compute();
        let all = &mut self.equal;
        if paused {
            all.pause_at.0 = 2 * all.computed.0;
        }
        paused
    }

    fn is_yet_to_compute(&self) -> bool {
        self.equal.looked_at.at() < self.equal.may_compute.len()
    }

    pub fn is_in_a_pause(&self) -> bool {
        self.is_yet_to_compute() && self.equal.computed.0 > self.equal.pause_at.0.max(PAUSE)
    }

    /// Whether the equations clash with nothing computed.
    pub fn clashes_at_sight(&mut self) -> bool {
        while self.clash().is_none() && self.equal.followed.at() < self.equal.edges.len() {
            self.equal.followed.0 += 1;
            self.go_along(self.equal.followed.0 as u32 - 1);
        }
        self.clash().is_some()
    }

    /// A hash that terms share if they have one head over parts that are alike.
    fn fingerprint(&self, n: N) -> u64 {
        let mut h = antt_values::hash::Words::default();
        self.head(n).hash(&mut h);
        (self.kids(n).iter()).for_each(|&it| h.write_u32(self.root_alike(it).0));
        h.finish()
    }

    /// One head over parts that are alike.
    pub fn congruent(&self, a: N, b: N) -> bool {
        let (x, y) = (self.kids(a), self.kids(b));
        self.head(a) == self.head(b)
            && x.len() == y.len()
            && x.iter().zip(y).all(|(&x, &y)| self.alike(x, y))
    }

    /// For congruent terms: the parts are the same, and no type moves with those that differ.
    fn plainly(&mut self, a: N, b: N) -> bool {
        let code = matches!(self.head(a), Head::Code(..));
        !(code && self.how.means.careful)
            && (0..self.kids(a).len()).all(|k| {
                let (x, y) = (self.kid(a, k), self.kid(b, k));
                x == y || self.same(x, y) && !self.is_leaned_on(a, k)
            })
    }

    /// Files the term under its fingerprint, and compares it with those that are there.
    fn file(&mut self, n: N) {
        if self.kids(n).is_empty() {
            return;
        }
        let print = self.fingerprint(n);
        let last = self.equal.filed.get(&print).copied().unwrap_or(0);
        let mut at = last;
        while let Some(k) = at.checked_sub(1) {
            let other;
            (other, at) = self.equal.files[k as usize];
            self.toil(1);
            if other == n || !self.congruent(n, other) {
                if other == n {
                    return;
                }
            } else if self.same(n, other) {
                // The other stands for it only if their parts are the same too.
                if (self.kids(n).iter().zip(self.kids(other))).all(|(&x, &y)| self.same(x, y)) {
                    return;
                }
            } else if self.plainly(other, n) {
                return self.queue_join(other, n, Why::Parts);
            } else {
                self.join_alike(other, n);
            }
        }
        self.equal.files.push((n, last));
        (self.equal.filed).insert(print, self.equal.files.len() as u32);
    }

    fn go_along(&mut self, edge: u32) {
        let Edge { ends, why, .. } = self.equal.edges[edge as usize];
        let apart = !self.same(ends.0, ends.1);
        match why {
            Why::Alike if apart => self.equal.unsure.push(ends),
            _ if apart => self.unite(ends, edge),
            _ => return,
        }
        if !self.alike(ends.0, ends.1) {
            let (a, b) = self.equal.alike.smaller_first(ends.0, ends.1);
            let (gone, stays) = (self.root_alike(a), self.root_alike(b));
            self.equal.joined_alike.push((gone, stays));
            self.changes += 1;
            for it in self.equal.alike.unite(gone, stays) {
                self.equal.moved.push(it);
                for user in Vec::from_iter(self.users_of(it)) {
                    self.toil(2);
                    self.file(user);
                }
            }
        }
    }

    fn unite(&mut self, ends: (N, N), edge: u32) {
        let (a, b) = self.equal.same.smaller_first(ends.0, ends.1);
        // (the tree that goes is turned, so that it hangs by `a`)
        let (mut at, mut to) = (a, (b.0 + 1, edge));
        loop {
            let was = self.equal.up.get(at.0);
            self.equal.up.set(at.0, to);
            let Some(next) = was.0.checked_sub(1) else {
                break;
            };
            (at, to) = (N(next), (at.0 + 1, was.1));
            self.toil(1);
        }
        let (gone, stays) = (self.root(a), self.root(b));
        let forms = [self.form(gone), self.form(stays)];
        let rank = forms.map(|it| it.map_or(0, |it| self.rank(it)));
        let lams =
            (forms.iter().flatten()).all(|&it| matches!(self.head(it), Head::Code(Code::Lam, _)));
        let wakes = |it: &Self, k: usize| {
            rank[k] < rank[1 - k] || lams && rank[k] > 0 && it.clash().is_none()
        };
        let woken = match wakes(self, 1) {
            true => self.class(stays),
            false => Vec::new(),
        };
        let all = self.equal.same.unite(gone, stays);
        self.equal.joined.push((gone, stays));
        self.toil(4 + (all.len() + woken.len()) as u64);
        if let Some(form) = forms[0].filter(|_| rank[0] > rank[1]) {
            self.equal.form.set(stays.0, form.0 + 1);
        }
        if let [Some(x), Some(y)] = forms {
            self.face(x, y);
        }
        let others = if wakes(self, 0) { &all[..] } else { &[] };
        for &it in woken.iter().chain(others) {
            for user in self.paid(self.users_of(it)) {
                if self.is(user, SEEN) {
                    self.look_again(user);
                }
            }
        }
        for it in all {
            if self.is(it, DENIED) {
                for k in self.equal.denials.get(&it).to_vec() {
                    self.does_it_clash(k);
                }
            }
        }
    }

    /// Its type has no constructor with a dimension.
    pub fn has_no_paths(&self, c: ConId) -> bool {
        let data = self.tc.m.data(self.tc.m.con_ref(c).data);
        data.cons.iter().all(|it| it.dims == 0)
    }

    /// Two terms that show a form have become the same.
    fn face(&mut self, x: N, y: N) {
        match (self.head(x), self.head(y)) {
            (Head::Num(_), Head::Num(_)) => self.are_apart(x, y),
            (Head::Suc, Head::Suc) => self.by_a_field(x, y, 0),
            (Head::Num(_), Head::Suc) | (Head::Suc, Head::Num(_)) => {
                let n = (self.numeral(x).or(self.numeral(y)).expect("a numeral")).clone();
                if n.is_zero() {
                    return self.are_apart(x, y);
                }
                let less = self.numeral_term(&(&n - &Int::ONE));
                self.add(less);
                let [a, b] = [x, y].map(|it| self.kids(it).first().copied().unwrap_or(less));
                self.queue_join(a, b, Why::Field(x, y, 0));
            }
            (Head::Con(c), Head::Con(d)) if self.has_no_paths(c) => {
                if c != d {
                    return self.are_apart(x, y);
                }
                let moves = &self.tc.m.con_of(c).3.dependent;
                let plain = (0..moves.len()).filter(|&k| !moves[k]);
                plain.for_each(|k| self.by_a_field(x, y, k));
            }
            (Head::Rec(_), Head::Rec(_)) => {
                let plain = self.plain_fields(x);
                for k in 0..self.fields(x).len() {
                    match plain.binary_search(&k).is_ok() {
                        true => self.by_a_field(x, y, k),
                        false => self.join_alike(self.kid(x, k), self.kid(y, k)),
                    }
                }
            }
            _ => {}
        }
    }

    fn by_a_field(&mut self, x: N, y: N, k: usize) {
        let (a, b) = (self.kid(x, k), self.kid(y, k));
        if a != b {
            self.queue_join(a, b, Why::Field(x, y, k as u32));
        }
    }

    /// The fields of a record whose types name no earlier field.
    fn plain_fields(&mut self, x: N) -> Vec<usize> {
        let ty = self.type_head(x);
        let Some((_, fields, _)) = ty.some().and_then(|ty| self.tc.m.record_fields(ty)) else {
            return Vec::new();
        };
        let terms = self.tc.m.terms;
        let plain = |&k: &usize| !terms.mentions(fields[k], 0, k as u32);
        (0..fields.len()).filter(plain).collect()
    }

    fn are_apart(&mut self, x: N, y: N) {
        let (path, empty) = (self.explain(x, y), self.kit.absurd);
        let it = self.pf(Pf::Apart(path), Of::Type(empty));
        self.clashes(it, empty);
    }

    /// Looks again at the pairs that were only alike, once more has been joined. Whether one is to be joined.
    fn recheck(&mut self) -> Try<bool> {
        let now = (self.equal.joined.len() + self.equal.unsure.len()) as u64;
        if self.equal.unsure.is_empty() || self.equal.rechecked.0 == now {
            return Ok(false);
        }
        self.equal.rechecked.0 = now;
        let mut found = false;
        for k in 0..self.equal.unsure.len() {
            let (a, b) = self.equal.unsure[k];
            self.toil(1);
            if self.same(a, b) {
                continue;
            } else if self.congruent(a, b) && self.plainly(a, b) {
                self.queue_join(a, b, Why::Parts);
                found = true;
            } else if let Some(path) = self.over_parts_that_convert(a, b) {
                self.join(path);
                found = true;
            } else if let Some(path) = self.a_line(a, b)? {
                self.join(path);
                found = true;
            }
        }
        Ok(found)
    }

    /// For congruent terms whose parts are the same: the path, if the parts on which a type depends, and all parts of code, convert.
    fn over_parts_that_convert(&mut self, a: N, b: N) -> Option<P> {
        let both = self.congruent(a, b).then(|| self.side_by_side(a, b))?;
        both.iter().all(|&(u, v)| self.same(u, v)).then_some(())?;
        let (careful, mut paths) = (matches!(self.head(a), Head::Code(..)), Vec::new());
        for (k, (u, v)) in both.into_iter().enumerate().filter(|it| it.1.0 != it.1.1) {
            let code = |n| matches!(self.head(n), Head::Code(..) | Head::Unread(_));
            let may = self.head(u) == self.head(v) || code(u) || code(v);
            let stays = careful || self.is_leaned_on(a, k);
            let path = (may || !stays).then(|| self.explain(u, v))?;
            if stays && !self.is_a_conversion(path) {
                self.convert(u, v, false).then_some(())?;
            } else if !self.is_a_conversion(path) {
                paths.push((k as u32, path));
            }
        }
        Some(self.along(a, &paths, b))
    }

    /// The edges from `a` to `b`, each with the term at which it begins.
    fn way_between(&mut self, a: N, b: N) -> Vec<(u32, N)> {
        if a == b {
            return Vec::new();
        }
        let (all, terms) = (&mut self.equal, self.terms.len());
        let Walked(marks, now) = &mut all.walked;
        marks.resize(terms, 0);
        *now += 1;
        let up = |n: N| Some(all.up.get(n.0)).filter(|it| it.0 > 0);
        let (mut from_a, mut from_b, mut at) = (Vec::new(), Vec::new(), a);
        marks[a.0 as usize] = *now;
        while let Some((next, edge)) = up(at) {
            from_a.push((edge, at));
            at = N(next - 1);
            marks[at.0 as usize] = *now;
        }
        at = b;
        while marks[at.0 as usize] != *now {
            let (next, edge) = up(at).expect("terms that are the same");
            at = N(next - 1);
            from_b.push((edge, at));
        }
        let walked = from_a.len() + from_b.len();
        let meets = from_a.iter().position(|it| it.1 == at);
        from_a.truncate(meets.unwrap_or(from_a.len()));
        from_a.extend(from_b.into_iter().rev());
        self.toil(1 + walked as u64 / 2);
        from_a
    }

    /// The pairs on whose paths the edge rests, each with the position of the part.
    fn rests_on(&self, edge: u32) -> Vec<(u32, N, N)> {
        let Edge {
            ends: (a, b), why, ..
        } = self.equal.edges[edge as usize];
        match why {
            Why::Given(_) | Why::Alike => Vec::new(),
            Why::Parts => {
                let both = (0..).zip(self.kids(a).iter().zip(self.kids(b)));
                let differ = both.filter(|(_, (x, y))| x != y);
                differ.map(|(k, (&x, &y))| (k, x, y)).collect()
            }
            Why::Computes(by) => {
                let part = |(k, to): (u32, N)| (k, self.kid(a, k as usize), to);
                by.into_iter().flatten().map(part).collect()
            }
            Why::Field(x, y, k) => vec![(k, x, y)],
        }
    }

    fn proof_of(&self, edge: u32) -> Option<P> {
        self.equal.edges[edge as usize].proof.get()
    }

    pub fn is_a_conversion(&self, p: P) -> bool {
        match &self.proofs.row(p).is {
            Pf::Refl(_) => true,
            Pf::Along(_, paths, _) => paths.is_empty(),
            _ => false,
        }
    }

    /// The path along a way whose edges have their proofs.
    fn laid(&mut self, a: N, b: N, way: &[(u32, N)]) -> P {
        let mut steps = Vec::new();
        for &(edge, from) in way {
            let p = self.proof_of(edge).expect("proved");
            if !self.is_a_conversion(p) {
                let forward = self.equal.edges[edge as usize].ends.0 == from;
                steps.push(if forward { p } else { self.sym(p) });
            }
        }
        match steps[..] {
            [] if a == b => self.refl(a),
            [] => self.converts(a, b),
            _ => {
                let it = self.trans(&steps);
                self.as_path(it, a, b)
            }
        }
    }

    /// How `x`, part `k` of `of`, is led to `y`. The type of an applied function, or of the cases of a match, is costly to write, so
    /// these go by their parts in one step if edges older than `edge` join the parts.
    fn lead(&mut self, (of, k, deep): (N, u32, u32), x: N, y: N, edge: u32) -> Led {
        self.probe();
        let way = self.way_between(x, y);
        let inner = matches!((self.head(of), k), (Head::App, 0) | (Head::Elim(_), 1));
        if inner && deep < 64 && way.len() > 1 && self.congruent(x, y) && self.plainly(x, y) {
            let both = (0..).zip(self.kids(x).iter().zip(self.kids(y)));
            let differ = Vec::from_iter(
                both.filter(|it| it.1.0 != it.1.1)
                    .map(|(k, (&u, &v))| (k, u, v)),
            );
            let each = differ
                .into_iter()
                .map(|(k, u, v)| (k, u, v, self.lead((x, k, deep + 1), u, v, edge)));
            let (it, mut edges) = (Led::Parts(each.collect()), Vec::new());
            it.edges(&mut edges);
            if edges.iter().all(|&it| it < edge) {
                return it;
            }
        }
        Led::Way(way)
    }

    /// The paths of parts whose edges have their proofs.
    fn led(&mut self, all: Vec<(u32, N, N, Led)>) -> Vec<(u32, P)> {
        self.probe();
        let each = all.into_iter().map(|(k, x, y, led)| match led {
            Led::Way(way) => (k, self.laid(x, y, &way)),
            Led::Parts(parts) => {
                let mut paths = self.led(parts);
                paths.retain(|it| !self.is_a_conversion(it.1));
                (k, self.along(x, &paths, y))
            }
        });
        each.collect()
    }

    /// The path between two terms that are the same.
    pub fn explain(&mut self, a: N, b: N) -> P {
        let way = self.way_between(a, b);
        let mut todo = Vec::from_iter(way.iter().map(|it| it.0));
        while let Some(&edge) = todo.last() {
            if self.proof_of(edge).is_some() {
                todo.pop();
                continue;
            }
            let Edge {
                ends: (x, y), why, ..
            } = self.equal.edges[edge as usize];
            let of = if let Why::Field(of, ..) = why { of } else { x };
            let pairs = self.rests_on(edge).into_iter();
            let parts =
                Vec::from_iter(pairs.map(|(k, u, v)| (k, u, v, self.lead((of, k, 0), u, v, edge))));
            let mut open = Vec::new();
            parts.iter().for_each(|it| it.3.edges(&mut open));
            open.retain(|&it| self.proof_of(it).is_none());
            if !open.is_empty() {
                todo.extend(open);
                continue;
            }
            let mut paths = self.led(parts);
            let it = match why {
                Why::Given(p) => p,
                Why::Field(..) => self.pf(Pf::Field(paths[0].1, paths[0].0), Of::Path(x, y)),
                _ => {
                    paths.retain(|it| !self.is_a_conversion(it.1));
                    self.along(x, &paths, y)
                }
            };
            self.equal.edges[edge as usize].proof.set(Some(it));
        }
        self.laid(a, b, &way)
    }
}
