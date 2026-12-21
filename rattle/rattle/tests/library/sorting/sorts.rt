// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::cmp::Ordering;

type Item = (u32, usize);

fn next(state: &mut u32) -> u32 {
    *state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
    *state >> 8
}

/// Each key comes with its position.
fn make(shape: u32, len: usize) -> Vec<Item> {
    let (mut items, mut state) = (Vec::new(), len as u32);
    for index in 0..len {
        let (at, random) = (index as u32, next(&mut state));
        let key = match shape {
            0 => random,
            1 => random % 3,
            2 => 5_000 - at,
            3 => (5_000 - at) / 2,
            4 => at % 70,
            _ => if index < len - len / 10 { at } else { random % 500 },
        };
        items.push((key, index));
    }
    items
}

fn sorts_agree(items: &[Item]) -> bool {
    let (mut whole, mut stable, mut unstable) = (items.to_vec(), items.to_vec(), items.to_vec());
    whole.sort_unstable();
    stable.sort_by_key(|item| item.0);
    unstable.sort_unstable_by(|left, right| left.0.cmp(&right.0));

    let third = items.len() / 3;
    let selects = items.is_empty() || *items.to_vec().select_nth_unstable(third).1 == whole[third];
    whole.is_sorted() && whole == stable && unstable.is_sorted_by_key(|item| item.0) && selects
}

/// It settles each key only when it must, and so that every pivot is among the least (McIlroy's adversary).
fn survives_bad_pivots(kind: u32) -> bool {
    const LEN: usize = 2_000;
    let (mut items, mut keys): (Vec<usize>, _) = ((0..LEN).collect(), vec![LEN; LEN]);
    let (mut settled, mut count) = (0, 0);
    let compare = |left: &usize, right: &usize| {
        count += 1;
        if keys[*left] == LEN && keys[*right] == LEN {
            keys[if count % 2 == 0 { *left } else { *right }] = settled;
            settled += 1;
        }
        keys[*left].cmp(&keys[*right])
    };
    match kind {
        0 => items.sort_by(compare),
        1 => items.sort_unstable_by(compare),
        _ => drop(items.select_nth_unstable_by(LEN - 2, compare)),
    }
    count < 50 * LEN && (kind == 2 || items.is_sorted_by_key(|item| keys[*item]))
}

/// The buffer has room for only half of these.
fn large_items_are_stable(shape: u32) -> bool {
    let mut items: Vec<(Item, [u8; 9_000])> = make(shape, 900).into_iter().map(|item| (item, [0; 9_000])).collect();
    items.sort_by_key(|item| item.0.0);
    items.is_sorted_by_key(|item| item.0)
}

fn main() {
    for shape in 0..6 {
        println!("{}", [0, 1, 2, 20, 21, 65, 1_000].iter().all(|len| sorts_agree(&make(shape, *len))));
    }
    for kind in 0..3 {
        println!("{}", survives_bad_pivots(kind));
    }
    println!("{} {}", large_items_are_stable(1), large_items_are_stable(5));
    vec![(); 100].sort();
}
