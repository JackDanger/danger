// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io;
use std::net::UdpSocket;

fn main() -> io::Result<()> {
    let (from, to) = (UdpSocket::bind("127.0.0.1:0")?, UdpSocket::bind("127.0.0.1:0")?);
    let mut buffer = [0; 4];

    assert!(from.send_to(&[], to.local_addr()?)? == 0);
    from.connect(to.local_addr()?)?;
    assert!(from.send(&[])? == 0);
    assert!(from.send(&[7])? == 1);

    let (size, sender) = to.recv_from(&mut buffer)?;
    assert!(size == 0 && sender == from.local_addr()?);
    assert!(to.recv(&mut buffer)? == 0);
    assert!(to.recv(&mut buffer)? == 1);
    assert!(to.send(&[]).is_err());

    // An empty buffer uses up a datagram.
    assert!(to.send_to(&[7], sender)? == 1);
    assert!(to.send_to(&[], sender)? == 0);
    assert!(from.recv(&mut [])? == 0);
    assert!(from.recv(&mut buffer)? == 0);
    Ok(())
}
