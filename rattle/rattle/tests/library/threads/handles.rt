// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::{Arc, OnceLock};
use std::lang::rust::native::thread::{self, Builder};

static NAME: OnceLock<String> = OnceLock::new();

fn main() {
    let numbers = vec![1, 2, 3, 4, 5, 6];
    let sums: Vec<u32> = thread::scope(|scope| {
        let handles: Vec<_> = numbers.chunks(2).map(|pair| scope.spawn(move || pair[0] + pair[1])).collect();
        handles.into_iter().map(|handle| handle.join()).collect()
    });
    println!("{sums:?}");

    println!("{NAME:?}");
    let mut handles = Vec::new();
    for index in 0..3 {
        let builder = Builder::new().name(format!("worker {index}"));
        handles.push(builder.spawn(move || NAME.get_or_init(|| format!("{index}")).clone()).unwrap());
    }
    for handle in handles {
        assert_eq!(Some(&handle.join()), NAME.get());
    }
    println!("{:?}", NAME.set(String::from("late")));

    let answer = Arc::new(OnceLock::new());
    let theirs = answer.clone();
    thread::spawn(move || theirs.set(42));
    answer.wait();
    let mut copy = OnceLock::clone(&answer);
    println!("{answer:?} {:?} {:?}", copy.take(), copy.into_inner());
}
