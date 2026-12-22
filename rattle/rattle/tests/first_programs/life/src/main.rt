// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt;

const WIDTH: usize = 8;
const HEIGHT: usize = 6;

#[derive(Clone, PartialEq)]
struct Board {
    cells: [[bool; WIDTH]; HEIGHT],
}

impl Board {
    fn new(alive: &[(usize, usize)]) -> Self {
        let mut cells = [[false; WIDTH]; HEIGHT];
        for &(row, col) in alive {
            cells[row][col] = true;
        }
        Self { cells }
    }

    fn neighbors(&self, row: usize, col: usize) -> u8 {
        let mut count = 0;
        for dr in -1..=1 {
            for dc in -1..=1 {
                if dr == 0 && dc == 0 {
                    continue;
                }
                let r = (row as i32 + dr + HEIGHT as i32) as usize % HEIGHT;
                let c = (col as i32 + dc + WIDTH as i32) as usize % WIDTH;
                if self.cells[r][c] {
                    count += 1;
                }
            }
        }
        count
    }

    fn step(&self) -> Board {
        let mut next = self.clone();
        for row in 0..HEIGHT {
            for col in 0..WIDTH {
                let state = (self.cells[row][col], self.neighbors(row, col));
                next.cells[row][col] = matches!(state, (true, 2) | (_, 3));
            }
        }
        next
    }

    fn population(&self) -> usize {
        self.cells.iter().flatten().filter(|&&alive| alive).count()
    }
}

impl fmt::Display for Board {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for row in &self.cells {
            let line: String = row.iter().map(|&alive| if alive { '#' } else { '.' }).collect();
            writeln!(f, "{}", line)?;
        }
        Ok(())
    }
}

fn main() {
    let start = Board::new(&[(0, 1), (1, 2), (2, 0), (2, 1), (2, 2)]);
    let mut board = start.clone();
    let mut generation = 0;
    loop {
        if generation < 3 {
            println!("Generation {} ({} alive)", generation, board.population());
            println!("{}", board);
        }
        board = board.step();
        generation += 1;
        if board == start || generation >= 500 {
            break;
        }
    }
    println!("Stopped after {} generations, back at start: {}", generation, board == start);
}
