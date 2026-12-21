// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Logs what each method of a slice gives on random input. Don't regenerate `expected.txt` with this library.

#![dialect(Rust)]

use core::cmp::Ordering;

/// Only the key is compared, so the tag shows whether a sort is stable.
#[derive(Clone, Copy)]
struct Item {
    key: u32,
    tag: u32,
}

impl PartialEq for Item {
    fn eq(&self, other: &Item) -> bool {
        self.key == other.key
    }
}

impl Eq for Item {}

impl PartialOrd for Item {
    fn partial_cmp(&self, other: &Item) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Item {
    fn cmp(&self, other: &Item) -> Ordering {
        if self.key < other.key {
            Ordering::Less
        } else if self.key == other.key {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }
}

struct Log {
    hash: u64,
    seed: u64,
}

impl Log {
    fn add(&mut self, value: u64) {
        self.hash = self
            .hash
            .wrapping_mul(1099511628211)
            .wrapping_add(value + 1);
    }

    fn add_item(&mut self, item: Option<&Item>) {
        match item {
            Some(item) => self.add(item.key as u64 * 1000 + item.tag as u64),
            None => self.add(999999),
        }
    }

    fn add_all(&mut self, items: &[Item]) {
        self.add(items.len() as u64);
        for item in items {
            self.add_item(Some(item));
        }
    }

    fn add_keys(&mut self, items: &[Item]) {
        for item in items {
            self.add(item.key as u64);
        }
    }

    fn add_search(&mut self, found: Result<usize, usize>) {
        match found {
            Ok(index) => self.add(2 * index as u64),
            Err(index) => self.add(2 * index as u64 + 1),
        }
    }

    fn end_line(&mut self) {
        let mut line = [10u8; 17];
        for place in 0..16 {
            line[place] = 97 + ((self.hash >> (4 * place)) & 15) as u8;
        }
        let _ = std::io::write(1, &line);
        self.hash = 0;
    }

    fn random(&mut self, below: u32) -> u32 {
        self.seed = self
            .seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.seed >> 33) % below as u64) as u32
    }

    fn items(&mut self, len: u32, keys: u32) -> Vec<Item> {
        let mut all = Vec::new();
        for tag in 0..len {
            let key = self.random(keys);
            all.push(Item { key, tag });
        }
        all
    }
}

fn reads(log: &mut Log, items: &[Item]) {
    log.add(items.is_empty() as u64);
    log.add_item(items.first());
    log.add_item(items.last());
    if let Some((first, rest)) = items.split_first() {
        log.add_item(Some(first));
        log.add_all(rest);
    }
    if let Some((last, rest)) = items.split_last() {
        log.add_item(Some(last));
        log.add_all(rest);
    }
    for middle in 0..5 {
        if let Some((front, back)) = items.split_at_checked(middle) {
            log.add_all(front);
            log.add_all(back);
            log.add(items.starts_with(front) as u64);
            log.add(items.ends_with(back) as u64);
            log.add(items.starts_with(back) as u64);
            log.add(items.ends_with(front) as u64);
            log.add(front.starts_with(items) as u64);
            log.add(back.ends_with(items) as u64);
        }
        log.add(
            items.contains(&Item {
                key: middle as u32,
                tag: 0,
            }) as u64,
        );
    }

    let mut parts = Vec::new();
    parts.push(items.to_vec());
    parts.push(Vec::new());
    parts.push(items.to_vec());
    log.add_all(parts.as_slice().concat().as_slice());
    log.end_line();
}

fn edits(log: &mut Log, items: &[Item]) {
    let mut copy = items.to_vec();
    let copy = copy.as_mut_slice();
    if let Some(first) = copy.first_mut() {
        first.tag = 500;
    }
    if let Some(last) = copy.last_mut() {
        last.tag = 600;
    }
    log.add_all(copy);
    copy.reverse();
    log.add_all(copy);
    if !copy.is_empty() {
        for _ in 0..4 {
            let (a, b) = (
                log.random(items.len() as u32),
                log.random(items.len() as u32),
            );
            copy.swap(a as usize, b as usize);
        }
    }
    log.add_all(copy);
    copy.fill(Item { key: 1, tag: 2 });
    log.add_all(copy);
    copy.copy_from_slice(items);
    log.add_all(copy);
    log.end_line();
}

fn sorts(log: &mut Log, items: &[Item], keys: u32) {
    let mut copy = items.to_vec();
    let copy = copy.as_mut_slice();
    copy.sort_by_key(|it| Item {
        key: it.key / 2,
        tag: 0,
    });
    log.add_all(copy);
    copy.sort_unstable_by_key(|it| Item {
        key: 1000 - it.key,
        tag: 0,
    });
    log.add_keys(copy);
    copy.copy_from_slice(items);
    copy.sort_unstable();
    log.add_keys(copy);
    copy.copy_from_slice(items);
    copy.sort();
    log.add_all(copy);
    copy.sort();
    log.add_all(copy);

    for key in 0..keys + 1 {
        let wanted = Item { key, tag: 0 };
        log.add_search(copy.binary_search(&wanted));
        log.add_search(copy.binary_search_by_key(
            &wanted,
            |it| Item {
                key: it.key / 2,
                tag: 0,
            },
        ));
        log.add(copy.partition_point(|it| it.key < key) as u64);
    }
    log.end_line();
}

/// Items that own memory are moved, and neither dropped nor copied.
fn boxes(log: &mut Log, items: &[Item]) {
    let mut all = Vec::new();
    for item in items {
        all.push(Box::new(*item));
    }
    all.as_mut_slice().sort_by_key(|it| **it);
    all.as_mut_slice().reverse();
    for item in all.as_slice() {
        log.add_item(Some(&**item));
    }
    log.end_line();
}

fn main() -> u8 {
    let mut log = Log { hash: 0, seed: 1 };
    for len in [0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 18, 33, 70] {
        for keys in [1, 3, 40] {
            let items = log.items(len, keys);
            reads(&mut log, items.as_slice());
            edits(&mut log, items.as_slice());
            sorts(&mut log, items.as_slice(), keys);
            boxes(&mut log, items.as_slice());
        }
    }
    0
}
