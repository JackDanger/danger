// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value has the `facts` that its type's crate states, though nothing reads it.

use parity::Parity;

fn bytes(items: &Vec<u8>)
    ensures { specs.All items.now λ byte. byte < 256 }
{}

fn together<T>(first: &Vec<T>, second: &mut Vec<T>) -> usize {
    first.len() + second.len()
}

fn joined(start: &String, end: &str) -> usize {
    start.len() + end.len()
}

#[derive(Drop)]
struct Row {
    parity: Parity,
    cells: Vec<(u8, char)>,
    starts: [usize; 2],
}

fn nested(rows: &Vec<Row>)
    requires parities { specs.All rows.now λ row. row.parity < 2 }
    requires cells { specs.All rows.now λ row. specs.All row.cells λ cell. cell.0 < 256 }
    requires starts { specs.All rows.now λ row. length row.starts ≡ 2 }
{}

fn add_row(rows: &mut Vec<Row>) {
    rows.push(Row { parity: Parity::new(3), cells: Vec::new(), starts: [0, 1] });
}

fn main() -> u8 {
    let mut rows = Vec::new();
    while rows.len() < 3 {
        add_row(&mut rows);
        nested(&rows);
    }

    let (first, mut second) = (Vec::new(), Vec::new());
    bytes(&first);
    if together(&first, &mut second) == 0 { 0 } else { 1 }
}
