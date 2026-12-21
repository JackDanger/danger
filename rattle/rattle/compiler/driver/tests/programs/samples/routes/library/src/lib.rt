// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Graphs: shortest paths, components and spanning trees, under any cost.

pub use collections::{List, Output, Random, mix};
use collections::{Heap, Order, sort};

#[derive(Clone, Copy)]
pub struct Point {
    pub x: f64,
    pub y: f64,
}

#[derive(Clone, Copy)]
pub struct Road {
    pub from: usize,
    pub to: usize,
    pub toll: u64,
}

pub trait Cost {
    fn of(&self, road: &Road) -> u64;
}

#[derive(Clone, Copy)]
pub struct Steps;

impl Cost for Steps {
    fn of(&self, _road: &Road) -> u64 {
        1
    }
}

#[derive(Clone, Copy)]
pub struct Length<'a>(pub &'a List<Point>);

impl Cost for Length<'_> {
    fn of(&self, road: &Road) -> u64 {
        let (from, to) = (self.0.get(road.from), self.0.get(road.to));
        let (dx, dy) = (from.x - to.x, from.y - to.y);
        // Some bits of the distance, as a cost that needs no cast.
        1 + ((dx * dx + dy * dy).sqrt().to_bits() >> 44) % 4096
    }
}

#[derive(Drop)]
pub struct By<F>(pub F);

impl<F: Fn(&Road) -> u64> Cost for By<F> {
    fn of(&self, road: &Road) -> u64 {
        (self.0)(road)
    }
}

#[derive(Drop)]
pub struct Graph {
    roads: List<Road>,
    /// For each place, the roads that touch it.
    touching: List<List<usize>>,
}

#[derive(Clone, Copy)]
struct Reached {
    cost: u64,
    place: usize,
}

impl Order for Reached {
    fn is_before(&self, other: &Reached) -> bool {
        self.cost < other.cost
    }
}

#[derive(Clone, Copy)]
struct Priced {
    cost: u64,
    road: usize,
}

impl Order for Priced {
    fn is_before(&self, other: &Priced) -> bool {
        self.cost < other.cost
    }
}

#[derive(Drop)]
struct Sets {
    parents: List<usize>,
    sizes: List<u32>,
}

impl Sets {
    fn new(count: usize) -> Sets {
        let mut parents = List::new();
        while parents.len() < count {
            let next = parents.len();
            parents.push(next);
        }
        Sets { parents, sizes: List::filled(1, count) }
    }

    fn root(&mut self, item: usize) -> usize {
        let parent = self.parents.get(item);
        if parent == item {
            return item;
        }
        let root = self.root(parent);
        self.parents.set(item, root);
        root
    }

    fn join(&mut self, first: usize, second: usize) -> bool {
        let (a, b) = (self.root(first), self.root(second));
        if a == b {
            return false;
        }
        let (small, large) = if self.sizes.get(a) < self.sizes.get(b) { (a, b) } else { (b, a) };
        self.parents.set(small, large);
        let size = self.sizes.get(small);
        *self.sizes.at_mut(large) += size;
        true
    }
}

impl Graph {
    pub fn new(places: usize) -> Graph {
        let mut touching = List::new();
        while touching.len() < places {
            touching.push(List::new());
        }
        Graph { roads: List::new(), touching }
    }

    pub fn add(&mut self, road: Road) {
        let number = self.roads.len();
        self.roads.push(road);
        self.touching.at_mut(road.from).push(number);
        self.touching.at_mut(road.to).push(number);
    }

    /// The least cost from `start` to each place.
    pub fn distances<C: Cost>(&self, start: usize, cost: &C) -> List<Option<u64>> {
        let mut best = List::filled(None, self.touching.len());
        let mut frontier = Heap::new();
        frontier.push(Reached { cost: 0, place: start });
        while let Some(here) = frontier.pop() {
            if best.get(here.place).is_some() {
                continue;
            }
            best.set(here.place, Some(here.cost));
            self.touching.at(here.place).each(|number: &usize| {
                let road = self.roads.at(*number);
                let place = if road.from == here.place { road.to } else { road.from };
                frontier.push(Reached { cost: here.cost + cost.of(road), place });
            });
        }
        best
    }

    /// The cost of a least spanning forest, and how many trees it has.
    pub fn forest(&self, cost: &dyn Cost) -> (u64, usize) {
        let mut priced = List::new();
        while priced.len() < self.roads.len() {
            let road = priced.len();
            priced.push(Priced { cost: cost.of(self.roads.at(road)), road });
        }
        sort(&mut priced);

        let mut sets = Sets::new(self.touching.len());
        let (mut total, mut trees) = (0, self.touching.len());
        priced.each(|it: &Priced| {
            let road = self.roads.get(it.road);
            if sets.join(road.from, road.to) {
                total += it.cost;
                trees -= 1;
            }
        });
        (total, trees)
    }
}
