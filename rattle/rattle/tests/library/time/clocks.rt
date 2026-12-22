// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

fn main() {
    let pause = Duration::from_millis(20);
    let start = Instant::now();
    thread::sleep(pause);
    let end = Instant::now();
    println!("{} {} {}", end - start >= pause, start + pause <= end, start.elapsed() >= pause);
    println!("{:?} {:?}", start - end, start.checked_duration_since(end));

    let before = UNIX_EPOCH - pause;
    println!("{before:?} {:?} {}", before.duration_since(UNIX_EPOCH), before < UNIX_EPOCH);
    println!("{}", SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs() > 1_000_000_000);

    let longest = Duration::from_secs(1 << 63);
    println!("{:?} {:?}", UNIX_EPOCH.checked_add(longest), UNIX_EPOCH.checked_sub(longest));
    println!("{:?} {:?}", before.checked_add(longest), before.checked_sub(longest));
}
