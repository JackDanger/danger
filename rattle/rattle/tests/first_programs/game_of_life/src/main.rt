// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt;

const WIDTH: usize = 8;
const HEIGHT: usize = 8;

#[derive(Clone, PartialEq)]
struct World {
    cells: Vec<Vec<bool>>,
}

impl World {
    fn new(alive: &[(usize, usize)]) -> Self {
        let mut cells = vec![vec![false; WIDTH]; HEIGHT];
        for &(row, col) in alive {
            cells[row][col] = true;
        }
        World { cells }
    }

    /// Counts live neighbors, wrapping around the edges.
    fn live_neighbors(&self, row: usize, col: usize) -> u8 {
        let mut count = 0;
        for dr in -1..=1 {
            for dc in -1..=1 {
                if dr == 0 && dc == 0 {
                    continue;
                }
                let r = (row as i32 + dr).rem_euclid(HEIGHT as i32) as usize;
                let c = (col as i32 + dc).rem_euclid(WIDTH as i32) as usize;
                if self.cells[r][c] {
                    count += 1;
                }
            }
        }
        count
    }

    fn step(&self) -> World {
        let mut next = self.clone();
        for (r, row) in next.cells.iter_mut().enumerate() {
            for (c, cell) in row.iter_mut().enumerate() {
                *cell = matches!((*cell, self.live_neighbors(r, c)), (true, 2) | (_, 3));
            }
        }
        next
    }

    fn population(&self) -> usize {
        self.cells.iter().flatten().filter(|&&alive| alive).count()
    }
}

impl fmt::Display for World {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for row in &self.cells {
            let line: String = row.iter().map(|&on| if on { '#' } else { '.' }).collect();
            writeln!(f, "{line}")?;
        }
        Ok(())
    }
}

fn main() {
    let start = World::new(&[(0, 1), (1, 2), (2, 0), (2, 1), (2, 2)]);
    let mut world = start.clone();
    println!("Starting position:\n{world}");

    for generation in 1..=100 {
        world = world.step();
        if generation % 10 == 0 {
            println!("Generation {} ({} alive):", generation, world.population());
            println!("{world}");
        }
        if world == start {
            println!("The glider came home after {generation} generations.");
            break;
        }
    }
}
