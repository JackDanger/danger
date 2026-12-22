// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Building, cloning and dropping arrays and long tuples that own something. None of this has a goal.

#[derive(Clone, Drop)]
struct Grid<T, const N: usize> {
    cells: [[T; N]; 2],
}

#[derive(Drop)]
struct Trie {
    children: [Option<Box<Trie>>; 2],
}

trait Owner: Drop {}

impl<const N: usize> Owner for ([Box<u8>; N], u8) {}

fn give_up<T: Owner>(_owner: T) {}

#[total]
fn twice<T: Clone + Drop, const N: usize>(all: [T; N]) -> ([T; N], [T; N]) {
    (all.clone(), all)
}

fn main() -> u8 {
    let (top, bottom) = twice([1, 2, 3].map(|it| Box::new(it)));
    let grid = Grid { cells: [top.clone(), bottom] };
    drop(grid.clone());
    give_up((top, 0));

    let leaf = Trie { children: core::array::from_fn(|_| None) };
    let _trie = Trie { children: [Some(Box::new(leaf)), None] };

    let mut count = 0;
    drop([&mut count]);
    let _empty: [Box<u8>; 0] = [];

    let long = (Box::new(7), count, grid, Box::new(true), [2u8; 4].clone());
    *long.0
}
