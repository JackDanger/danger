// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A program with a claim about IO may wait for a signal.

use std::io;
use std::signal::{Signal, Signals};

fn is_stopped() -> bool
    always io { specs.Own specs.OpensNothing io.log }
    ensures io { result ≡ true → specs.WasStopped io.new }
{
    // A `let … else` or a `_` would drop the whole result, which may close a descriptor.
    let signals = match Signals::new(&[Signal::Interrupt, Signal::Terminate]) {
        Ok(signals) => signals,
        Err(_error) => return false,
    };
    let _ = io::write(1, b"ready\n");
    let taken = signals.wait();
    let _ = signals.close();
    match taken {
        Ok(Signal::Terminate) => return true,
        _ => return false,
    }
}

fn main() -> u8
    always io { specs.Own specs.OpensNothing io.log }
{
    if is_stopped() { 0 } else { 1 }
}
