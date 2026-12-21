// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ordinary code under a limit, with no clause or proof. `specs/Allows.antt` has the limits.

mod quiet {
    #[derive(Drop)]
    pub struct Tally {
        pub best: Option<u8>,
        pub sum: u8,
    }

    /// It does whatever `score` does, and no more.
    pub fn tally<F: Fn(u8) -> u8 + core::marker::Unconditional + Drop>(items: &[u8], score: F) -> Tally {
        let mut found = Tally { best: None, sum: 0 };
        for item in items {
            let points = score(*item);
            found.best = Some(found.best.map_or(points, |best| best.max(points)));
            found.sum = found.sum.checked_add(points).unwrap_or(u8::MAX);
        }
        found
    }

    pub fn answer() -> u8 {
        let mut items = [3, 1, 8];
        items[1] = 2;
        let found = tally(&items, |item: u8| item.wrapping_mul(2));
        found.sum.wrapping_add(found.best.unwrap())
    }
}

/// It uses the global heap, and makes no system call.
mod sorting {
    pub fn median(first: u8) -> u8 {
        let mut items = Vec::new();
        for item in [90, first, 7] {
            items.push(item);
        }
        items.sort();
        *items.get(1).unwrap()
    }
}

mod skipping {
    fn clear_after_first(items: &mut [u8]) {
        for item in items.iter_mut().skip(1) {
            *item = 0;
        }
    }

    fn later_bits(items: &[u8], count: usize) -> u8 {
        let mut bits = 0;
        for item in items.iter().skip(count) {
            bits |= *item;
        }
        bits
    }

    fn later_places(items: &[u8]) -> usize {
        let mut bits = 0;
        for (index, _) in items.iter().enumerate().skip(2) {
            bits |= index;
        }
        bits
    }

    fn later_complements(items: &[u8]) -> u8 {
        let mut bits = 0;
        for item in items.iter().skip(1).map(|item| !*item) {
            bits |= item;
        }
        bits
    }

    pub fn is_right() -> bool {
        let mut items = [4, 2, 1];
        let before = later_bits(&items, 1);
        clear_after_first(&mut items);
        before == 3 && later_bits(&items, 0) == 4 && later_places(&items) == 2 && later_complements(&items) == 255
    }
}

fn main() -> u8 {
    assert!(skipping::is_right());
    sorting::median(quiet::answer())
}
