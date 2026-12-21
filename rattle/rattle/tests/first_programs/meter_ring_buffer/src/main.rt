// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

struct RingBuffer<T> {
    items: Vec<T>,
    capacity: usize,
    oldest: usize,
}

impl<T> RingBuffer<T> {
    fn new(capacity: usize) -> Self {
        RingBuffer {
            items: Vec::with_capacity(capacity),
            capacity,
            oldest: 0,
        }
    }

    /// Adds an item and returns the one it pushed out, if any.
    fn push(&mut self, item: T) -> Option<T> {
        if self.items.len() < self.capacity {
            self.items.push(item);
            return None;
        }
        let evicted = std::mem::replace(&mut self.items[self.oldest], item);
        self.oldest = (self.oldest + 1) % self.capacity;
        Some(evicted)
    }

    fn newest(&self) -> Option<&T> {
        if self.items.is_empty() {
            return None;
        }
        let len = self.items.len();
        self.items.get((self.oldest + len - 1) % len)
    }
}

trait Measure {
    fn amount(&self) -> u32;
}

impl<T: Measure> RingBuffer<T> {
    fn average(&self) -> f64 {
        let total: u32 = self.items.iter().map(|item| item.amount()).sum();
        f64::from(total) / self.items.len() as f64
    }

    fn peak(&self) -> Option<&T> {
        self.items.iter().max_by_key(|item| item.amount())
    }
}

#[derive(Debug)]
struct Reading {
    day: &'static str,
    liters: u32,
}

impl Measure for Reading {
    fn amount(&self) -> u32 {
        self.liters
    }
}

fn main() {
    let days = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
    let usage = [120, 135, 135, 160, 182, 240, 175];
    let mut recent: RingBuffer<Reading> = RingBuffer::new(3);

    for (day, liters) in days.into_iter().zip(usage) {
        let change = match recent.newest() {
            Some(previous) => liters - previous.liters,
            None => 0,
        };
        let bar = "#".repeat((liters / 20) as usize);
        println!("{day}: {liters:4} L (+{change}) {bar}");

        if let Some(old) = recent.push(Reading { day, liters }) {
            println!("  dropped {old:?}");
        }
        let peak = recent.peak().expect("a reading was just added");
        println!("  average {:.1} L, peak on {}", recent.average(), peak.day);
    }
    println!("Week complete");
}
