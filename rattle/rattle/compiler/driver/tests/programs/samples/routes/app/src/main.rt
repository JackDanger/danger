// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Measures a random map in three ways.

use library::{By, Cost, Graph, Length, List, Output, Point, Random, Road, Steps, mix};

const PLACES: u64 = 300;
const ROADS: u64 = 520;

fn report<C: Cost>(label: u8, graph: &Graph, cost: &C, output: &mut Output) {
    let distances = graph.distances(7, cost);
    let sum = distances.fold(1, |sum: u64, distance: &Option<u64>| match distance {
        Some(it) => mix(sum.wrapping_add(*it)),
        None => mix(sum),
    });
    output.line(label, sum);
}

fn main() -> u8 {
    let mut random = Random::new(5);
    let mut points = List::new();
    while (points.len() as u64) < PLACES {
        let x = f64::from_bits(0x4000000000000000 | (random.next() >> 12));
        let y = f64::from_bits(0x4010000000000000 | (random.next() >> 12));
        points.push(Point { x, y });
    }
    let mut graph = Graph::new(PLACES as usize);
    let mut count = 0;
    while count < ROADS {
        let from = random.below(PLACES) as usize;
        let to = random.below(PLACES) as usize;
        graph.add(Road { from, to, toll: random.below(50) });
        count += 1;
    }

    let surcharge = 3;
    let tolls = By(|road: &Road| road.toll + surcharge);
    let length = Length(&points);
    let mut output = Output::new();
    report(b's', &graph, &Steps, &mut output);
    report(b'l', &graph, &length, &mut output);
    report(b't', &graph, &tolls, &mut output);

    let (by_length, trees) = graph.forest(&length);
    output.line(b'f', by_length);
    output.line(b'g', graph.forest(&tolls).0);
    if output.finish() { trees as u8 } else { 255 }
}
