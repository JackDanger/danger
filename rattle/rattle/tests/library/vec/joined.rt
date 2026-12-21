// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // The result has just the room that it needs.
    let vectors = vec![vec![1u16, 2], vec![], vec![3, 4, 5]];
    let slices: Vec<&[u16]> = vectors.iter().map(|part| part.as_slice()).collect();
    let arrays = [[1u16, 2], [3, 4], [5, 6]];
    let between = [8u16, 9];
    for all in [
        vectors.concat(),
        slices.concat(),
        arrays.concat(),
        vectors.join(&0),
        slices.join(&0),
        arrays.join(&0),
        vectors.join(&between[..]),
        slices.join(&between[..0]),
        arrays.join(&between[..]),
        vectors[..1].join(&0),
        vectors[..0].join(&0),
        arrays[..0].concat(),
    ] {
        println!("{all:?} {}", all.capacity());
    }
    println!("{}", [vec![(); 3], vec![(); 4]].join(&()).len());
}
