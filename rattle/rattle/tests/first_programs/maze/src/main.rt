// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::VecDeque;

const MAZE: [&str; 7] = [
    "###########",
    "#S  #     #",
    "# # # ### #",
    "# #   #   #",
    "# ##### ###",
    "#     #  E#",
    "###########",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Pos {
    row: usize,
    col: usize,
}

impl Pos {
    // The maze has a solid outer wall, so these never leave the grid.
    fn neighbors(self) -> [Pos; 4] {
        [
            Pos { row: self.row - 1, ..self },
            Pos { row: self.row + 1, ..self },
            Pos { col: self.col - 1, ..self },
            Pos { col: self.col + 1, ..self },
        ]
    }
}

type Grid = Vec<Vec<char>>;

fn locate(grid: &Grid, target: char) -> Option<Pos> {
    for (row, line) in grid.iter().enumerate() {
        if let Some(col) = line.iter().position(|&c| c == target) {
            return Some(Pos { row, col });
        }
    }
    None
}

fn shortest_path(grid: &Grid, start: Pos, end: Pos) -> Option<Vec<Pos>> {
    let mut came_from: Vec<Vec<Option<Pos>>> = vec![vec![None; grid[0].len()]; grid.len()];
    let mut queue = VecDeque::new();
    queue.push_back(start);

    while let Some(pos) = queue.pop_front() {
        if pos == end {
            let mut path = vec![end];
            let mut at = end;
            while let Some(previous) = came_from[at.row][at.col] {
                path.push(previous);
                at = previous;
            }
            path.reverse();
            return Some(path);
        }
        for next in pos.neighbors() {
            let seen = next == start || came_from[next.row][next.col].is_some();
            if grid[next.row][next.col] != '#' && !seen {
                came_from[next.row][next.col] = Some(pos);
                queue.push_back(next);
            }
        }
    }
    None
}

fn main() {
    let mut grid: Grid = MAZE.iter().map(|line| line.chars().collect()).collect();
    let start = locate(&grid, 'S').expect("maze has no start");
    let end = locate(&grid, 'E').expect("maze has no exit");
    println!("From {:?} to {:?}", start, end);

    match shortest_path(&grid, start, end) {
        Some(path) => {
            for pos in &path[1..path.len() - 1] {
                grid[pos.row][pos.col] = '.';
            }
            for row in &grid {
                println!("{}", row.iter().collect::<String>());
            }
            println!("Solved in {} steps", path.len() - 1);
        }
        None => println!("No way out"),
    }
}
