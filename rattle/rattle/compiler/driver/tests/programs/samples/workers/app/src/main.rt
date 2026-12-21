// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs jobs of three kinds on four threads, and prints what they add up to.

use library::{Output, Queue, Random, mix};
use std::sync::Arc;
use std::thread;

const ROUNDS: u64 = 100;

const KEY: u64 = 77;

fn fill(queue: &Queue) {
    let mut random = Random::new(3);
    let mut round = 0;
    while round < ROUNDS {
        let (number, boxed) = (random.next(), Box::new(random.below(1000)));
        queue.add(move |key: u64| mix(number ^ key));
        queue.add(move |key: u64| *boxed * key);
        queue.add(|key: u64| key + 1);
        round += 1;
    }
}

fn start(queue: &Arc<Queue>) -> thread::JoinHandle<u64> {
    let own = queue.clone();
    thread::spawn(move || own.work(KEY))
}

fn main() -> u8 {
    let queue = Arc::new(Queue::new());
    fill(&queue);
    let (first, second, third) = (start(&queue), start(&queue), start(&queue));
    let count = queue.work(KEY) + first.join() + second.join() + third.join();

    let mut output = Output::new();
    output.line(b'n', count);
    output.line(b't', queue.total());
    if output.finish() { 0 } else { 1 }
}
