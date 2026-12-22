//! An ordinary Rust Cargo binary with a companion Danger concurrency model
//! (`src/handoff.dg`).
//!
//! Unlike `examples/mixed_cargo`, `main.rs` does not import `handoff.dg` directly,
//! so `cargo build`, `danger build`, and `danger test` all work locally on macOS,
//! Linux, and Windows with zero Rattle setup:
//!
//! - `danger test examples/cargo_companion`                 checks `src/handoff.dg` locally
//! - `danger check examples/cargo_companion --variant publish_early` shows the failing schedule
//! - `danger run examples/cargo_companion`                  builds and runs this Rust binary

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;

fn main() {
    let ready = Arc::new(AtomicBool::new(false));
    let slot = Arc::new(AtomicU64::new(0));
    let (r_p, s_p) = (Arc::clone(&ready), Arc::clone(&slot));

    let producer = thread::spawn(move || {
        for i in 1..=4 {
            while r_p.load(Ordering::Acquire) {}
            s_p.store(i, Ordering::Relaxed);
            r_p.store(true, Ordering::Release);
        }
    });

    let mut sum = 0;
    for i in 1..=4 {
        while !ready.load(Ordering::Acquire) {}
        let value = slot.load(Ordering::Relaxed);
        assert_eq!(value, i);
        sum += value;
        ready.store(false, Ordering::Release);
    }
    producer.join().unwrap();
    println!("cargo_companion ok: sum={sum}");
}
