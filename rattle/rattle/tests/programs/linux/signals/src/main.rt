//! Keeps a worker until it is asked to shut down, and exits with the number of the signal that asked.

use std::signal::{Signal, Signals};
use std::thread;

#[unconfined]
fn main() -> u8 {
    let Ok(signals) = Signals::new(&[Signal::Interrupt, Signal::Terminate]) else {
        return 101;
    };

    // A signal would kill the process if this thread didn't block it too.
    thread::spawn_detached(|| loop {
        thread::park();
    });
    if Signals::new(&[Signal::Hangup]).is_ok() {
        return 102;
    }

    println!("ready");
    match signals.wait() {
        Ok(signal) => signal.number() as u8,
        Err(_) => 103,
    }
}
