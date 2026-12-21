// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

#![dialect(Rust)]

fn last_of_first(mut rows: [[u8; 2]; 2]) -> u8 {
    rows[0][rows.len() - 1] = 4;
    rows[0][1]
}

fn through(all: [&mut u8; 1], index: usize) {
    *all[index] += 1;
}

fn beside(pairs: &mut [(u8, u8)], index: usize) {
    let first = &mut pairs[index].0;
    *first = pairs[index].1;
}

fn found_last<'a>(mut rows: &'a [[u8; 1]; 1], other: &'a [[u8; 1]; 1]) -> u8 {
    rows[0][{ rows = other; 0 }]
}

pub fn in_rows(rows: &mut [&mut [u8]], others: &[&[u8]], index: usize) {
    rows[index][0] += others[0][index];
}

pub fn both_or_zero(pair: [Option<u8>; 2]) -> u8 {
    match pair {
        [Some(first), Some(second)] => first + second,
        _ => 0,
    }
}

fn main() {
    let (mut byte, mut pairs) = (1, [(1, 3)]);
    through([&mut byte], 0);
    beside(&mut pairs, 0);
    println!("{byte} {} {}", pairs[0].0, last_of_first([[0; 2]; 2]));
    println!("{}", found_last(&[[1]], &[[5]]));
}
