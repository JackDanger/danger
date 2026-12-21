// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::os::fd::{FromRawFd, IntoRawFd};
use std::os::unix::net::UnixStream;
use std::time::{Duration, Instant};

fn listening(host: &str) -> io::Result<()> {
    let listener = TcpListener::bind((host, 0))?;
    let address = listener.local_addr()?;
    println!("{} again: {:?}", address.ip(), TcpListener::bind(address).err());

    listener.set_nonblocking(true)?;
    println!("no client: {:?}", listener.accept().err());
    listener.set_nonblocking(false)?;

    let mut client = TcpStream::connect_timeout(&address, Duration::from_secs(60))?;
    let descriptor = listener.incoming().next().unwrap()?.into_raw_fd();
    let mut server = unsafe { TcpStream::from_raw_fd(descriptor) };
    let mut buffer = [0; 3];
    server.write_all(b"raw")?;
    client.read_exact(&mut buffer)?;
    println!("through a descriptor: {buffer:?}");

    drop(listener);
    println!("no server: {:?}", TcpStream::connect(address).err());
    println!("no time: {:?}", TcpStream::connect_timeout(&address, Duration::ZERO).err());
    Ok(())
}

fn streaming(host: &str) -> io::Result<()> {
    let listener = TcpListener::bind((host, 0))?;
    let address = listener.local_addr()?;
    let mut client = TcpStream::connect(address.to_string())?;
    let (mut server, peer) = listener.accept()?;
    println!("addresses: {} {}", peer == client.local_addr()?, client.peer_addr()? == address);

    writeln!(client, "line {}", 1)?;
    (&client).write_all(b"line 2\n")?;
    client.shutdown(Shutdown::Write)?;
    let mut buffer = [0; 3];
    println!("peek: {:?} {:?}", server.peek(&mut buffer), buffer);
    for line in BufReader::new(&server).lines() {
        println!("{}", line?);
    }
    println!("shut down: {:?} {:?}", client.write(b"x"), server.read(&mut buffer));

    client.set_nodelay(true)?;
    client.set_write_timeout(Some(Duration::from_secs(3)))?;
    println!("options: {:?} {:?} {:?}", client.nodelay(), client.read_timeout(), client.write_timeout());

    client.set_read_timeout(Some(Duration::from_millis(40)))?;
    let start = Instant::now();
    println!("timed out: {:?} {}", client.read(&mut buffer), start.elapsed() >= Duration::from_millis(20));
    client.set_read_timeout(None)?;

    let mut copy = server.try_clone()?;
    drop(server);
    copy.write_all(b"from a clone")?;
    drop(copy);
    let mut text = String::new();
    client.read_to_string(&mut text)?;
    println!("{text}");
    Ok(())
}

fn datagrams(host: &str) -> io::Result<()> {
    let (sender, receiver) = (UdpSocket::bind((host, 0))?, UdpSocket::bind((host, 0))?);
    let (from, to) = (sender.local_addr()?, receiver.local_addr()?);
    println!("no peer: {:?} {:?}", sender.send(b"x"), sender.peer_addr());

    let mut buffer = [0; 4];
    sender.send_to(b"abcdef", to)?;
    let (peeked, received) = (receiver.peek_from(&mut buffer)?, receiver.recv_from(&mut buffer)?);
    println!("cut short: {} {} {buffer:?}", peeked == (4, from), received == (4, from));

    receiver.set_nonblocking(true)?;
    println!("nothing left: {:?}", receiver.recv(&mut buffer));
    receiver.set_nonblocking(false)?;

    sender.connect(to)?;
    sender.set_broadcast(true)?;
    println!("connected: {:?} {:?} {:?}", sender.send(b"hi"), receiver.recv(&mut buffer), sender.broadcast());
    Ok(())
}

fn pair() -> io::Result<()> {
    let (mut one, mut other) = UnixStream::pair()?;
    one.write_all(b"pair")?;
    one.shutdown(Shutdown::Write)?;
    let mut text = String::new();
    other.read_to_string(&mut text)?;
    println!("{text}: {}", other.peer_addr()?.is_unnamed());

    drop(one);
    println!("closed: {:?}", other.write(b"x"));
    Ok(())
}

fn main() -> io::Result<()> {
    for host in ["127.0.0.1", "::1"] {
        listening(host)?;
        streaming(host)?;
        datagrams(host)?;
    }
    let nowhere: &[SocketAddr] = &[];
    println!("no port: {:?}", TcpStream::connect("host").err());
    println!("no address: {:?}", TcpStream::connect(nowhere).err());
    pair()
}
