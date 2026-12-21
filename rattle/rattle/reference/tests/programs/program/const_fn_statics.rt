// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 15

use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};

const fn swapped<A, B>(first: A, second: B) -> (B, A) { (second, first) }

static PAIR: (u8, u32) = swapped(7, 1);
static COUNT: AtomicU32 = AtomicU32::new(2);
static LIST: Mutex<Option<Vec<u8>>> = Mutex::new(None);

fn main() -> u8 {
    COUNT.fetch_add(PAIR.1, Ordering::SeqCst);
    *LIST.lock() = Some(vec![5]);
    let last = LIST.lock().take().unwrap()[0];
    PAIR.0 + COUNT.load(Ordering::SeqCst) as u8 + last
}
