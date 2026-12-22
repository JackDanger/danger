// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looking up a name reports why it couldn't read the list of hosts.

use std::io;
use std::net::ToSocketAddrs;
use std::os::fd::AsFd;

#[unconfined]
fn main() {
    let mut copies = Vec::new();
    let refusal = loop {
        match io::stdout().as_fd().try_clone_to_owned() {
            Ok(copy) => copies.push(copy),
            Err(error) => break error,
        }
    };
    println!("copying: {:?}", refusal.raw_os_error());

    for host in ["localhost", "no-such-host.invalid"] {
        match (host, 80).to_socket_addrs() {
            Ok(_) => println!("{host}: found"),
            Err(error) => println!("{host}: {:?}", error.raw_os_error()),
        }
    }
    println!("{:?}", ("10.0.0.1", 80).to_socket_addrs().map(|mut found| found.next()).ok());
}
