// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that start with another crate's hidden type.

#![dialect(Rust)]

use registry::{Percent, Queue};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, LinkedList, VecDeque};
use std::sync::Mutex;

static TEXT: Mutex<String> = Mutex::new(String::new());
static LINES: Mutex<Vec<String>> = Mutex::new(Vec::new());
static NAMES: Mutex<BTreeMap<u32, String>> = Mutex::new(BTreeMap::new());
static SEEN: Mutex<BTreeSet<u32>> = Mutex::new(BTreeSet::new());
static LARGEST: Mutex<BinaryHeap<u32>> = Mutex::new(BinaryHeap::new());
static LIST: Mutex<LinkedList<u32>> = Mutex::new(LinkedList::new());

/// It has one hidden type at two arguments, and another outside any cell.
struct Pipe<T> {
    label: String,
    ends: Mutex<(VecDeque<T>, VecDeque<String>)>,
}

static PIPE: Pipe<u8> = Pipe {
    label: String::new(),
    ends: Mutex::new((VecDeque::new(), VecDeque::new())),
};

static JOBS: Mutex<Queue<u64>> = Mutex::new(Queue::new(7));
static DONE: Mutex<Percent> = Mutex::new(Percent::zero());

fn main() -> u8 {
    TEXT.lock().unwrap().push('a');
    LINES.lock().unwrap().push(PIPE.label.clone());
    NAMES.lock().unwrap().insert(1, String::new());
    SEEN.lock().unwrap().insert(1);
    LARGEST.lock().unwrap().push(1);
    LIST.lock().unwrap().push_back(1);

    let rest = DONE.lock().unwrap().rest();
    PIPE.ends.lock().unwrap().0.push_back(rest);
    JOBS.lock().unwrap().limit()
}
