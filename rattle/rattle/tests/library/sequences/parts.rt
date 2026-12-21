// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::Debug;

/// Takes items from alternating ends.
fn both_ends<I: DoubleEndedIterator>(mut items: I) -> Vec<I::Item> {
    let mut taken = Vec::new();
    while let Some(back) = items.next_back() {
        taken.push(back);
        if let Some(front) = items.next() {
            taken.push(front);
        }
    }
    taken
}

fn show<I: Iterator>(name: &str, items: I)
where
    I::Item: Debug,
{
    println!("{name} {:?}", items.collect::<Vec<_>>());
}

fn chunks(items: &mut [u32], size: usize) {
    show("rchunks", items.rchunks(size));
    show("rchunks_exact_mut", items.rchunks_exact_mut(size));
    println!("{:?} {}", both_ends(items.rchunks(size)), items.rchunks(size).len());
    println!("{:?}", both_ends(items.rchunks_mut(size)));
    println!("{:?} {:?}", both_ends(items.rchunks_exact(size)), items.rchunks_exact(size).remainder());
    println!("{:?}", items.chunks_exact_mut(size).into_remainder());
    println!("{:?}", items.rchunks_exact_mut(size).into_remainder());
}

fn splits(items: &mut [u32], count: usize) {
    let is_zero = |item: &u32| *item == 0;
    show("split_mut", items.split_mut(is_zero));
    show("rsplit", items.rsplit(is_zero));
    show("splitn", items.splitn(count, is_zero));
    show("rsplitn_mut", items.rsplitn_mut(count, is_zero));
    show("split_inclusive", items.split_inclusive(is_zero));
    show("chunk_by", items.chunk_by(|left, right| left < right));
    println!("{:?}", both_ends(items.split(is_zero).clone()));
    println!("{:?}", both_ends(items.split_inclusive_mut(is_zero)));
    println!("{:?}", both_ends(items.chunk_by_mut(|left, right| left <= right)));
}

fn picking() {
    let mut items = [5, 1, 4, 2, 3];
    if let Ok([last, first]) = &mut items.get_disjoint_mut([4, 0]) {
        std::mem::swap(*last, *first);
    }
    println!("{:?}", items.get_disjoint_mut([1, 1]));
    println!("{}", items.get_disjoint_mut([5]).unwrap_err());
    items[1] = items[2] + 3;
    for item in items.each_mut() {
        *item += 1;
    }
    println!("{:?} {}", items.each_ref(), items.is_sorted_by_key(|item| item / 10));
    println!("{}", items.select_nth_unstable(3).1);

    let (front, back) = items.split_at_mut_checked(4).unwrap();
    front[3..].swap_with_slice(back);
    println!("{:?}", &items[3..]);
}

fn views() {
    let mut items = [1u8, 2, 3, 4, 5];
    let mut rest = &mut items[..];
    while let Some((pair, after)) = std::mem::take(&mut rest).split_first_chunk_mut::<2>() {
        *pair = [pair[1], pair[0]];
        rest = after;
    }
    let last: &mut [u8; 1] = (&mut items[4..]).try_into().unwrap();
    std::slice::from_mut(&mut last[0]).fill(9);
    println!("{:?} {:?}", std::slice::from_ref(&items), <&[String]>::default());

    let mut left = items.iter_mut();
    left.next();
    println!("{left:?}");
    println!("{:?}", left.into_slice().last_chunk_mut::<5>());

    let mut owned = items.to_vec().into_iter();
    owned.next();
    println!("{owned:?} {:?}", items.to_vec().drain(1..3));
}

fn arrays() {
    let mut flags = [true, false, true, true, false];
    println!("{:?} {:?}", flags.split_first_chunk::<2>(), flags.split_last_chunk::<0>());
    println!("{:?} {:?}", flags.first_chunk::<6>(), flags.last_chunk::<3>());
    println!("{:?} {:?}", flags.as_chunks::<2>(), flags.as_rchunks::<3>());
    println!("{:?} {:?}", <&[bool; 2]>::try_from(&flags[3..]), <[bool; 2]>::try_from(&flags[2..]));

    flags.as_chunks_mut::<2>().0.reverse();
    flags.as_rchunks_mut::<2>().1.as_flattened_mut().rotate_left(1);
    println!("{:?}", std::array::from_ref(&flags).as_flattened());
    println!("{}", [[(); 3]; 4].as_flattened().len());
}

fn copies() {
    let parts = [vec![1, 2], vec![], vec![3]];
    println!("{:?} {:?} {:?}", parts.join(&0), parts.join(&[8, 9][..]), [[1], [2]].join(&0));
    println!("{:?} {} {}", [1, 2].repeat(2), "ab".repeat(2), ["a", "b"].join("-"));
    println!("{:?}", b" aB\n".trim_ascii().to_ascii_uppercase());
}

struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        print!("-{} ", self.0);
    }
}

fn vectors() {
    let mut items: Vec<u32> = (0..8).collect();
    show("splice", items.splice(1..3, [20, 21, 22]));
    show("extract_if", items.extract_if(1..8, |item| *item % 2 == 0).take(2));
    items.extend_from_within(..2);
    println!("{:?} {:?}", items.pop_if(|last| *last == 21), items.pop_if(|last| *last == 21));
    items.shrink_to(0);
    items.reserve_exact(3);
    println!("{items:?} {}", items.capacity());
    println!("{:?}", vec![[1, 2], [3, 4]].into_flattened().leak());

    let mut loud = vec![Loud(0), Loud(1), Loud(2), Loud(3)];
    loud.splice(1..3, (7..9).map(|id| {
        print!("+{id} ");
        Loud(id)
    }));
    drop(loud);
    println!();
}

fn main() {
    chunks(&mut [], 2);
    chunks(&mut [1, 2, 3, 4, 5, 6, 7], 2);
    splits(&mut [], 1);
    splits(&mut [0, 1, 2, 0, 0, 3, 0], 3);
    picking();
    views();
    arrays();
    copies();
    vectors();
}
