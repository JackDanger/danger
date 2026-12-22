//! Leave the receiver armed, then race a new wait with a send or the last sender's drop.
use std::sync::mpsc::{channel, RecvTimeoutError};
use std::thread;
use std::time::Duration;

fn main() {
    let (tx, rx) = channel::<u32>();
    let (ready, go) = channel::<()>();
    let worker = thread::spawn(move || {
        for n in 0..16u32 {
            go.recv().unwrap();
            tx.send(n).unwrap();
        }
        go.recv().unwrap();
    });
    for n in 0..=16u32 {
        // The sender cannot run ahead. Neither timeout relies on the scheduler.
        for _ in 0..2 {
            match rx.recv_timeout(Duration::from_micros(1)) {
                Err(RecvTimeoutError::Timeout) => {}
                _ => panic!("unexpected message or disconnect"),
            }
        }
        ready.send(()).unwrap();
        if n < 16 {
            assert_eq!(rx.recv().unwrap(), n);
        } else {
            assert!(rx.recv().is_err());
        }
    }
    worker.join().unwrap();
    println!("messages in order, then disconnected");
}
