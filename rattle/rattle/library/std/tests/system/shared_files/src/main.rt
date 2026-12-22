// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads share a file, by a reference or an `Arc`.

use std::fs::File;
use std::io::{self, PipeReader, PipeWriter, Read};
use std::net::{TcpListener, TcpStream, UdpSocket};
use std::os::fd::OwnedFd;
use std::os::unix::net::{UnixDatagram, UnixListener, UnixStream};
use std::sync::Arc;
use std::thread;

fn crosses<T: Send + Sync>() {}

#[unconfined]
fn rest(mut file: &File) -> usize {
    file.read(&mut [0; 4]).unwrap_or(9)
}

#[unconfined]
fn run() -> io::Result<()> {
    crosses::<
        (
            TcpStream,
            TcpListener,
            UdpSocket,
            UnixStream,
            UnixListener,
            UnixDatagram,
        ),
    >();
    crosses::<(OwnedFd, PipeReader, PipeWriter)>();

    let file = File::open("/dev/null")?;
    let lent = &file;
    let by_reference = thread::scope(|scope| scope.spawn(|| rest(lent)).join());

    let file = Arc::new(file);
    let other = file.clone();
    let by_count = thread::spawn(move || rest(&other)).join();
    println!("{by_reference} {by_count}");
    Ok(())
}

#[unconfined]
fn main() -> u8 {
    match run() {
        Ok(()) => 0,
        Err(_) => 1,
    }
}
