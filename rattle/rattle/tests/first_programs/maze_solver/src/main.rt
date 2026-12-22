// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::VecDeque;

const MAZE: &str = "\
#############
#S  #     # #
# # # ### # #
# #   #     #
# ##### ### #
#     #   #E#
#############";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Point {
    row: usize,
    col: usize,
}

impl Point {
    // The maze has a wall all around it, so these never leave the grid.
    fn neighbors(self) -> [Point; 4] {
        let Point { row, col } = self;
        [
            Point { row: row - 1, col },
            Point { row: row + 1, col },
            Point { row, col: col - 1 },
            Point { row, col: col + 1 },
        ]
    }
}

fn find_tile(grid: &[Vec<char>], tile: char) -> Option<Point> {
    for (row, line) in grid.iter().enumerate() {
        if let Some(col) = line.iter().position(|&c| c == tile) {
            return Some(Point { row, col });
        }
    }
    None
}

fn shortest_path(grid: &[Vec<char>]) -> Option<Vec<Point>> {
    let start = find_tile(grid, 'S')?;
    let exit = find_tile(grid, 'E')?;
    let mut came_from: Vec<Vec<Option<Point>>> = vec![vec![None; grid[0].len()]; grid.len()];
    let mut queue = VecDeque::new();
    queue.push_back(start);

    while let Some(current) = queue.pop_front() {
        if current == exit {
            let mut path = vec![exit];
            let mut at = exit;
            while let Some(previous) = came_from[at.row][at.col] {
                path.push(previous);
                at = previous;
            }
            path.reverse();
            return Some(path);
        }
        for next in current.neighbors() {
            let seen = next == start || came_from[next.row][next.col].is_some();
            if !seen && grid[next.row][next.col] != '#' {
                came_from[next.row][next.col] = Some(current);
                queue.push_back(next);
            }
        }
    }
    None
}

fn main() {
    let mut grid: Vec<Vec<char>> = MAZE.lines().map(|line| line.chars().collect()).collect();
    println!("Solving a {}x{} maze", grid[0].len(), grid.len());

    let Some(path) = shortest_path(&grid) else {
        println!("There is no way out!");
        return;
    };

    for point in &path[1..path.len() - 1] {
        grid[point.row][point.col] = '*';
    }
    for row in &grid {
        println!("{}", row.iter().collect::<String>());
    }
    println!("Reached {:?} in {} steps", path.last().unwrap(), path.len() - 1);
}
