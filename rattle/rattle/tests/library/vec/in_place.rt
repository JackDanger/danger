// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

//! Edits a vector in place. Each element says when it is cloned or dropped.

#[derive(Debug, PartialEq)]
struct Loud(u8);

impl Clone for Loud {
    fn clone(&self) -> Loud {
        print!("+{} ", self.0);
        Loud(self.0)
    }
}

impl Drop for Loud {
    fn drop(&mut self) {
        print!("-{} ", self.0);
    }
}

fn louds(numbers: &[u8]) -> Vec<Loud> {
    numbers.iter().map(|number| Loud(*number)).collect()
}

fn show(elements: Vec<Loud>) {
    print!("| ");
    drop(elements);
    println!();
}

fn iterate(numbers: &[u8]) {
    let mut left = louds(numbers).into_iter();
    left.next();
    left.next_back();
    left.as_mut_slice().reverse();
    print!("{left:?} {} ", left.len());
    show(left.clone().rev().collect());
}

fn choose(numbers: &[u8]) {
    let mut all = louds(numbers);
    all.retain(|it| {
        print!("?{} ", it.0);
        it.0 % 3 != 1
    });
    all.dedup();
    all.retain_mut(|it| {
        it.0 += 1;
        it.0 != 4
    });
    show(all);

    let mut all = louds(numbers);
    all.dedup_by(|next, kept| {
        print!("?{}{} ", next.0, kept.0);
        kept.0 += 10;
        next.0 % 2 == 0
    });
    all.dedup_by_key(|it| it.0 / 10);
    all.resize(4, Loud(7));
    all.resize(1, Loud(8));
    show(all);
}

fn remove(numbers: &[u8], start: usize, end: usize) {
    let mut all = louds(numbers);
    let mut removed = all.drain(start..end);
    removed.next_back();
    print!("{:?} ", removed.as_slice());
    removed.next();
    drop(removed);
    show(all);

    let mut all = louds(numbers);
    all.extract_if(start..end, |it| it.0 % 2 == 0).next();
    show(all);

    for count in [1, 6] {
        let mut all = louds(numbers);
        all.splice(start..end, (20..20 + count).map(Loud)).next();
        all.splice(start..start, (30..30 + count).filter(|number| *number != 32).map(Loud));
        show(all);
    }
}

fn main() {
    let numbers = [1, 2, 2, 3, 4, 5];
    for len in [0, 6] {
        iterate(&numbers[..len]);
        choose(&numbers[..len]);
    }
    for (start, end) in [(0, 0), (1, 5), (3, 6), (0, 6)] {
        remove(&numbers, start, end);
    }
    show(vec![Loud(1); 0]);
    show(vec![Loud(1); 3]);

    let mut units = vec![(); 9];
    units.splice(1..3, [(); 5]);
    units.drain(2..4);
    println!("{}", units.into_iter().count());
}
