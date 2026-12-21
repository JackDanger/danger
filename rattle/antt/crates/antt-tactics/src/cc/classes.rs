// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The classes of equal terms, closed under congruence, and for each union the reason.

use super::graph::{Graph, Id, Shape};
use antt_values::{Map, Set};
use std::collections::VecDeque;

/// Why two terms were joined.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// the equation of this number, whose sides they are
    By(u32),
    /// they convert
    Computes,
    /// they are built alike of equal parts
    Parts,
}

/// In a signature: the type is left out.
const ANY: u32 = u32::MAX;

#[derive(Clone, Default)]
pub struct Classes {
    /// of each term, the term that names its class
    root: Vec<Id>,
    /// the members of a class, in a ring
    next: Vec<Id>,
    size: Vec<u32>,
    /// of a class, the terms that have a part or their type in it
    uses: Vec<Vec<Id>>,
    /// A term by its shape and the classes of its parts. An entry that names a class which is no more is never asked for.
    signed: Map<Box<[u32]>, Id>,
    /// A forest with an edge for each union, so that two members of a class have one way between them.
    edge: Vec<Option<(Id, Why)>>,
    queue: VecDeque<(Id, Id, Why)>,
    /// the terms of which a part has changed its class, and for each term whether it is among them
    stale: (Vec<Id>, Vec<bool>),
    /// of a class, its constructors' applications, literals and record values
    built: Vec<Vec<Id>>,
    /// pairs that are built alike and do not tell their types, of which a type has not been read, or not to its end
    pub untyped: Vec<[Id; 2]>,
    /// those of them that the laws have related to no other, and how many of these they have held against each other
    apart: Vec<(Vec<Id>, usize)>,
    /// members of the classes in which such terms have met, for the laws
    pub met: VecDeque<Id>,
    /// how many unions were made
    pub unions: u32,
    /// work that has not been charged
    pub work: u64,
}

/// The terms that are one by computing alone: a forest, in which the smaller tree hangs on the root of the larger.
/// A root has the size of its tree, and the shortest term in it.
#[derive(Clone, Default)]
pub struct Forms(Map<Id, Result<Id, (u32, Id)>>);

impl Forms {
    pub fn root(&self, mut n: Id) -> Id {
        while let Some(&Ok(up)) = self.0.get(&n) {
            n = up;
        }
        n
    }

    fn tree(&self, root: Id) -> (u32, Id) {
        let known = self.0.get(&root).and_then(|it| it.err());
        known.unwrap_or((1, root))
    }

    pub fn shortest(&self, n: Id) -> Id {
        self.tree(self.root(n)).1
    }

    pub fn join(&mut self, both: [Id; 2], length: impl Fn(Id) -> u8) {
        let mut both = both.map(|n| self.root(n)).map(|n| (self.tree(n), n));
        both.sort();
        let [((few, a), low), ((more, b), high)] = both;
        let shortest = std::cmp::min_by_key(a, b, |&n| (length(n), n));
        if low != high {
            (self.0).extend([(low, Ok(high)), (high, Err((few + more, shortest)))]);
        }
    }
}

impl Classes {
    /// Every term in a class of its own, but for those that are built alike.
    pub fn of(graph: &Graph) -> Classes {
        let mut it = Classes::default();
        graph.ids().for_each(|n| it.add(graph, n));
        graph.ids().for_each(|n| it.sign(graph, n));
        it
    }

    pub fn add(&mut self, graph: &Graph, n: Id) {
        self.root.push(n);
        self.next.push(n);
        self.size.push(1);
        self.uses.push(Vec::new());
        self.edge.push(None);
        self.stale.1.push(false);
        self.built
            .push(Vec::from_iter(graph.is_built(n).then_some(n)));
        self.apart
            .push((Vec::from_iter(graph.is_built(n).then_some(n)), 0));
    }

    pub fn root(&self, n: Id) -> Id {
        self.root[n.ix()]
    }

    pub fn same(&self, a: Id, b: Id) -> bool {
        self.root(a) == self.root(b)
    }

    /// How many members its class has.
    pub fn size(&self, n: Id) -> u32 {
        self.size[self.root(n).ix()]
    }

    pub fn members(&self, n: Id) -> impl Iterator<Item = Id> {
        std::iter::successors(Some(n), move |it| {
            Some(self.next[it.ix()]).filter(|&it| it != n)
        })
    }

    /// The constructors' applications, literals and record values of its class, the first to come first.
    pub fn built(&self, n: Id) -> &[Id] {
        &self.built[self.root(n).ix()]
    }

    /// Those of them that the laws have related to no other, and how many of these they have held against each other.
    pub fn apart(&mut self, n: Id) -> &mut (Vec<Id>, usize) {
        &mut self.apart[self.root[n.ix()].ix()]
    }

    fn signature(&self, graph: &Graph, n: Id, ty: u32) -> Box<[u32]> {
        let parts = graph.parts(n).iter().map(|&it| self.root(it).0);
        let [form, which] = graph[n].shape.words(graph[n].term);
        [form, which, ty].into_iter().chain(parts).collect()
    }

    /// What two terms share that are built alike of equal parts, at equal types; none if it has no parts, or its type is wanted and not read.
    pub fn likeness(&self, graph: &Graph, n: Id) -> Option<Box<[u32]>> {
        let ty = match graph[n].tells {
            true if graph[n].shape == Shape::Whole => return None,
            true => ANY,
            false => self.root(graph[n].of?).0,
        };
        Some(self.signature(graph, n, ty))
    }

    /// To be called when all parts of the term are there.
    pub fn sign(&mut self, graph: &Graph, n: Id) {
        for &part in graph.parts(n).iter().chain(&graph[n].of) {
            let class = self.root(part).ix();
            if self.uses[class].last() != Some(&n) {
                self.uses[class].push(n);
            }
        }
        self.sign_anew(graph, n);
    }

    /// To be called when its type has been read.
    pub fn typed(&mut self, graph: &Graph, n: Id) {
        let class = self.root(graph[n].of.expect("a type")).ix();
        self.uses[class].push(n);
        self.sign_anew(graph, n);
    }

    fn sign_anew(&mut self, graph: &Graph, n: Id) {
        let it = &graph[n];
        if it.tells && it.shape == Shape::Whole || graph.parts(n).contains(&Id::NONE) {
            return;
        }
        self.work += 1 + graph.parts(n).len() as u64 / 8;
        let like = *self
            .signed
            .entry(self.signature(graph, n, ANY))
            .or_insert(n);
        if it.tells {
            return self.join(n, like, Why::Parts);
        }
        let types = [n, like].map(|it| graph[it].of.map(|ty| self.root(ty)));
        if like != n && (types[0].is_none() || types[0] != types[1]) {
            self.untyped.push([like, n]);
        }
        if let Some(ty) = types[0] {
            let like = *self
                .signed
                .entry(self.signature(graph, n, ty.0))
                .or_insert(n);
            self.join(n, like, Why::Parts);
        }
    }

    /// To be made by [`Classes::close`].
    pub fn join(&mut self, a: Id, b: Id, why: Why) {
        if !self.same(a, b) {
            self.queue.push_back((a, b, why));
        }
    }

    /// How many unions wait.
    pub fn waiting(&self) -> usize {
        self.queue.len()
    }

    /// Makes the unions that wait, and those that follow.
    pub fn close(&mut self, graph: &Graph) {
        while !self.queue.is_empty() {
            self.unite();
            for n in std::mem::take(&mut self.stale.0) {
                self.stale.1[n.ix()] = false;
                self.sign_anew(graph, n);
            }
        }
    }

    fn unite(&mut self) {
        while let Some((a, b, why)) = self.queue.pop_front() {
            if self.same(a, b) {
                continue;
            }
            let smaller = self.size[self.root(a).ix()] <= self.size[self.root(b).ix()];
            let (a, b) = if smaller { (a, b) } else { (b, a) };
            let (old, new) = (self.root(a), self.root(b));
            self.hang(a, b, why);
            let mut member = old;
            loop {
                self.root[member.ix()] = new;
                member = self.next[member.ix()];
                if member == old {
                    break;
                }
            }
            self.next.swap(old.ix(), new.ix());
            self.work += 1 + u64::from(self.size[old.ix()]) / 4;
            self.size[new.ix()] += self.size[old.ix()];
            self.unions += 1;
            let built = std::mem::take(&mut self.built[old.ix()]);
            if !(self.built[new.ix()].is_empty() || built.is_empty()) {
                self.met.push_back(new);
            }
            self.built[new.ix()].extend(built);
            let apart = std::mem::take(&mut self.apart[old.ix()]);
            match &mut self.apart[new.ix()] {
                it if it.0.is_empty() => *it = apart,
                it => it.0.extend(apart.0),
            }
            let uses = std::mem::take(&mut self.uses[old.ix()]);
            let (all, is) = &mut self.stale;
            all.extend(
                uses.iter()
                    .filter(|n| !std::mem::replace(&mut is[n.ix()], true)),
            );
            self.work += uses.len() as u64 / 4;
            self.uses[new.ix()].extend(uses);
        }
    }

    /// Turns the tree of `a` so that `a` is its root, and hangs it on `b`.
    fn hang(&mut self, a: Id, b: Id, why: Why) {
        let (mut at, mut on) = (a, Some((b, why)));
        while let Some((up, why)) = std::mem::replace(&mut self.edge[at.ix()], on) {
            self.work += 1;
            (at, on) = (up, Some((at, why)));
        }
    }

    /// The way between two members of a class: the terms on it, each but the first with the reason for the step to it.
    pub fn way(&self, a: Id, b: Id) -> Vec<(Id, Why)> {
        let up = |n: Id| std::iter::successors(Some(n), |it| Some(self.edge[it.ix()]?.0));
        let above = Set::from_iter(up(a));
        let back = Vec::from_iter(up(b).take_while(|it| !above.contains(it)));
        let meet = back
            .last()
            .map_or(b, |it| self.edge[it.ix()].expect("one class").0);
        let why = |n: Id| self.edge[n.ix()].expect("an edge").1;
        let forth = up(a).take_while(|&it| it != meet);
        let forth = forth.map(|it| self.edge[it.ix()].expect("an edge"));
        let back = back.into_iter().rev().map(|it| (it, why(it)));
        [(a, Why::Computes)]
            .into_iter()
            .chain(forth)
            .chain(back)
            .collect()
    }
}
