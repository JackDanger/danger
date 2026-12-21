// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io::{self, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream, UdpSocket};
use std::os::unix::net::UnixStream;
use std::sync::Arc;
use std::thread;

fn main() -> io::Result<()> {
    let listener = Arc::new(TcpListener::bind("127.0.0.1:0")?);
    let other = listener.clone();
    let accepting = thread::spawn(move || other.accept());
    let client = TcpStream::connect(listener.local_addr()?)?;
    let (mut server, _) = accepting.join().unwrap()?;
    thread::scope(|scope| {
        for _ in 0..2 {
            scope.spawn(|| (&client).write_all(b"x").unwrap());
        }
    });
    client.shutdown(Shutdown::Write)?;
    let mut text = String::new();
    server.read_to_string(&mut text)?;
    println!("{text}");

    let socket = UdpSocket::bind("127.0.0.1:0")?;
    let address = socket.local_addr()?;
    thread::scope(|scope| scope
        .spawn(|| socket.send_to(b"abc", address))
        .join()
        .unwrap())?;
    println!("{}", socket.recv(&mut [0; 8])?);

    let (one, other) = UnixStream::pair()?;
    thread::scope(|scope| scope.spawn(|| (&one).write_all(b"y")).join().unwrap())?;
    println!("{}", (&other).read(&mut [0; 8])?);
    Ok(())
}
