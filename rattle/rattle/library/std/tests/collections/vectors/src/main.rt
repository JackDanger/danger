// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits a vector at random, and shows the order of drops. Don't regenerate `expected.txt` with this library.

#![dialect(Rust)]

use std::mem;

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % limit
    }
}

struct Checksum(u64);

impl Checksum {
    fn add(&mut self, number: usize) {
        self.0 = self.0.wrapping_mul(1000003).wrapping_add(number as u64 + 1);
    }

    fn add_all(&mut self, numbers: &[usize]) {
        self.add(numbers.len());
        for number in numbers {
            self.add(*number);
        }
    }

    fn add_option(&mut self, number: Option<usize>) {
        self.add(number.unwrap_or(99));
    }
}

fn resize(list: &mut Vec<usize>, random: &mut Random, sum: &mut Checksum) {
    let (index, value) = (random.below(list.len() + 1), random.below(5));
    match random.below(12) {
        0 => sum.add_option(list.pop()),
        1 => list.insert(index, value),
        2 if index < list.len() => sum.add(list.remove(index)),
        3 if index < list.len() => sum.add(list.swap_remove(index)),
        4 => list.resize(index + value, 7),
        5 => list.truncate(index + 9),
        6 => list.extend_from_slice(&[1, 2, value]),
        7 => list.extend(vec![value; 3]),
        8 => list.retain(|element| *element != value),
        9 => list.dedup(),
        _ => list.push(value),
    }
}

fn reorder(list: &mut Vec<usize>, random: &mut Random) {
    let (index, value) = (random.below(list.len() + 1), random.below(5));
    match random.below(6) {
        0 => list.reverse(),
        1 if index < list.len() => list.swap(index / 2, index),
        2 => {
            let mut rest = list.split_off(index);
            mem::swap(list, &mut rest);
            list.append(&mut rest);
        }
        3 => list.shrink_to_fit(),
        4 => list.reserve(value),
        _ => *list = [list.clone(), vec![value, 8]].concat(),
    }
}

fn consume(list: Vec<usize>, random: &mut Random, sum: &mut Checksum) {
    let mut elements = list.into_iter();
    while elements.len() > 0 {
        sum.add_option(if random.below(4) == 0 { elements.next_back() } else { elements.next() });
    }
    sum.add_option(elements.next());
}

struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        print!(" {}", self.0);
    }
}

fn louds(count: u32) -> Vec<Loud> {
    (0..count).map(|number| Loud(number)).collect()
}

fn show_drops() {
    print!("truncate:");
    louds(5).truncate(2);
    print!("\nretain:");
    louds(7).retain(|loud| loud.0 % 3 != 0);
    print!("\nresize:");
    louds(4).resize_with(2, || Loud(9));
    print!("\nbreak:");
    for loud in louds(7) {
        if loud.0 == 1 {
            break;
        }
    }
    print!("\nsort_by:");
    louds(9).sort_by(|left, right| (right.0 % 3).cmp(&(left.0 % 3)));
    println!();
}

fn main() {
    let (mut random, mut sum, mut list) = (Random(1), Checksum(0), Vec::new());
    for _ in 0..200 {
        resize(&mut list, &mut random, &mut sum);
        reorder(&mut list, &mut random);
        sum.add_all(&list);
        consume(list.to_vec(), &mut random, &mut sum);
    }
    println!("{}", sum.0);
    show_drops();
}
