// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

fn main() {
    let texts = [
        "10.0.0.1", "10.0.0.01", "10.0.0.256", "10.0.0", "::", "1:0:0:2:0:0:0:3", "1:0:0:2:3:0:0:4", "1:2:3:4:5:6:7::",
        "1:2:3:4::5:6:7:8", "::FFFF:1.2.3.4", "1.2.3.4::", "1:::2", "12345::", "+1::",
    ];
    for text in texts {
        match text.parse::<IpAddr>() {
            Ok(ip) => println!("{ip} {} {}", ip.to_canonical(), ip.is_unspecified()),
            Err(error) => println!("{text}: {error}"),
        }
    }
    for text in ["127.0.0.1:80", "[fe80::1%2]:443", "[::1]:65536", "::1:80"] {
        println!("{:?}", text.parse::<SocketAddr>());
    }

    let private = Ipv4Addr::new(172, 31, 0, 9);
    println!("{private:>16}|{} {:?} {}", private.is_private(), private.octets(), private.to_ipv6_mapped());

    let mut address = SocketAddr::from(([127, 0, 0, 1], 3000));
    println!("{}", address.ip() == IpAddr::V4(Ipv4Addr::LOCALHOST));
    address.set_ip(Ipv6Addr::LOCALHOST.into());
    println!("{address} {}", address.ip().is_loopback());
}
