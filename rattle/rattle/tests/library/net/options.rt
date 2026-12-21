// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io;
use std::net::{Ipv4Addr, Ipv6Addr, TcpListener, TcpStream, UdpSocket};
use std::time::Duration;

fn time_to_live() -> io::Result<()> {
    let listener = TcpListener::bind("127.0.0.1:0")?;
    let stream = TcpStream::connect(listener.local_addr()?)?;
    let socket = UdpSocket::bind("127.0.0.1:0")?;
    println!("{} {}", socket.ttl()?, socket.multicast_ttl_v4()?);

    listener.set_ttl(10)?;
    stream.set_ttl(20)?;
    socket.set_ttl(30)?;
    socket.set_multicast_ttl_v4(40)?;
    println!("{} {} {} {}", listener.ttl()?, stream.ttl()?, socket.ttl()?, socket.multicast_ttl_v4()?);
    println!("{}", socket.set_ttl(256).is_err());
    Ok(())
}

fn group_v4() -> io::Result<()> {
    let group = Ipv4Addr::new(239, 1, 2, 3);
    let member = UdpSocket::bind("0.0.0.0:0")?;
    let sender = UdpSocket::bind("127.0.0.1:0")?;
    let port = member.local_addr()?.port();
    member.set_read_timeout(Some(Duration::from_secs(5)))?;

    // Only the second datagram reaches it.
    sender.send_to(&[1], (group, port))?;
    member.join_multicast_v4(&group, &Ipv4Addr::LOCALHOST)?;
    sender.send_to(&[2], (group, port))?;
    let mut received = [0; 1];
    member.recv(&mut received)?;
    println!("{received:?}");

    member.leave_multicast_v4(&group, &Ipv4Addr::LOCALHOST)?;
    println!("{}", member.leave_multicast_v4(&group, &Ipv4Addr::LOCALHOST).is_err());

    let before = sender.multicast_loop_v4()?;
    sender.set_multicast_loop_v4(false)?;
    println!("{before} {}", sender.multicast_loop_v4()?);
    Ok(())
}

fn group_v6() -> io::Result<()> {
    let group = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 0x123);
    let member = UdpSocket::bind("[::]:0")?;

    // The loopback's index is 1.
    member.join_multicast_v6(&group, 1)?;
    println!("{}", member.join_multicast_v6(&group, 1).is_err());
    member.leave_multicast_v6(&group, 1)?;
    println!("{}", member.leave_multicast_v6(&group, 1).is_err());

    let before = member.multicast_loop_v6()?;
    member.set_multicast_loop_v6(false)?;
    println!("{before} {}", member.multicast_loop_v6()?);
    Ok(())
}

fn main() {
    println!("{}", time_to_live().is_ok());
    println!("{}", group_v4().is_ok());
    println!("{}", group_v6().is_ok());
}
