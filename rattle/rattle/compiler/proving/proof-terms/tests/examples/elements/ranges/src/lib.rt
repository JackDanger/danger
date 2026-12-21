// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A slice or an array comes with its length's range and its elements' facts, though nothing reads it.

fn after<T>(items: &[T], index: usize) -> usize
    requires { index < length items.now }
{
    index + 1
}

fn after_in_place<T>(items: &&mut [T], index: usize) -> usize
    requires { index < length items.now.old }
{
    index + 1
}

fn one_more(bytes: &[u8]) -> usize {
    bytes.len() + 1
}

fn together(letters: &[char], words: &mut [usize]) -> usize {
    letters.len() + words.len()
}

fn joined(first: &str, second: &&str) -> usize {
    first.len() + second.len()
}

fn small(bytes: &[u8])
    requires { specs.Each bytes.now λ byte. byte < 256 }
{}

fn at_any_index(bytes: &[u8], index: usize)
    ensures { specs.get_or bytes.now index 0 < 256 }
{}

fn fill(bytes: &mut [u8]) {}

fn after_a_loan(bytes: &mut [u8]) {
    fill(bytes);
    small(bytes);

    let mut buffer = [0; 16];
    fill(&mut buffer);
    small(&buffer);
}

fn after_a_loop(bytes: &mut [u8]) {
    let mut index = 0;
    while index < bytes.len() {
        bytes[index] = 1;
        index += 1;
    }
    small(bytes);
}

fn same<T>(items: &[T]) -> &[T] {
    items
}

fn of_results(bytes: &[u8], words: &[usize], goes_on: bool) {
    while goes_on {
        small(same(bytes));
        same(words);
    }
}

struct Code {
    bits: u16,
    length: u8,
    ghost fits: { length ≤ 15 },
}

#[derive(Drop)]
struct Tables<'a> {
    rows: [[u8; 4]; 2],
    codes: &'a [Code],
    names: &'a mut [&'a [char]],
    starts: [usize; 3],
}

fn nested(tables: &Tables<'_>)
    ensures rows { specs.Each tables.now.rows λ row. length row ≡ 4 }
    ensures cells { specs.Each tables.now.rows λ row. specs.Each row λ cell. cell < 256 }
    ensures codes { specs.Each tables.now.codes.now λ code. code.bits < 65536 × code.length ≤ 15 }
    ensures names { specs.Each tables.now.names.old λ name. specs.Each name.now λ letter. letter < 2 ^ 32 }
{}

fn owned(tables: Tables<'_>)
    ensures { specs.Each tables.rows λ row. length row ≡ 4 }
{}
