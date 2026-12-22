// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::lang::rust::native::sync::{Barrier, Mutex, Once, RwLock};
use std::lang::rust::native::thread;

const ROUNDS: usize = 4;

static START: Once = Once::new();
static STARTS: AtomicUsize = AtomicUsize::new(0);
static PAIR: RwLock<(u32, u32)> = RwLock::new((0, 0));
static TOTAL: Mutex<u32> = Mutex::new(0);

fn main() {
    let barrier = Barrier::new(3);
    let (arrived, leaders) = (AtomicUsize::new(0), AtomicUsize::new(0));
    thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| {
                START.call_once(|| drop(STARTS.fetch_add(1, Relaxed)));
                assert!(START.is_completed());

                for round in 1..=ROUNDS {
                    let mut pair = PAIR.write();
                    pair.0 += 1;
                    pair.1 += 2;
                    drop(pair);

                    let pair = PAIR.read();
                    assert_eq!(pair.0 * 2, pair.1);
                    drop(pair);
                    *TOTAL.lock() += 1;

                    arrived.fetch_add(1, Relaxed);
                    leaders.fetch_add(barrier.wait().is_leader() as usize, Relaxed);
                    assert!(arrived.load(Relaxed) >= 3 * round);
                }
            });
        }
    });
    println!("{STARTS:?} {:?} {} {leaders:?}", PAIR.read(), TOTAL.lock());
    println!("{START:?} {barrier:?} {:?}", Barrier::new(0).wait());

    let names: RwLock<Vec<String>> = RwLock::default();
    names.write().push(String::from("a"));
    let (first, second) = (names.read(), names.try_read().expect("readers share"));
    println!("{first:?} {second:?} {}", names.try_write().unwrap_err());
    drop((first, second));

    let mut writer = names.try_write().expect("it is free");
    writer.push(String::from("b"));
    println!("{} {}", names.try_read().is_ok(), names.try_write().is_ok());
    drop(writer);
    println!("{:?}", names.into_inner());
}
