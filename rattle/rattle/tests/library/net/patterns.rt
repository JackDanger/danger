// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::{BTreeSet, HashSet};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4};

fn kind(address: IpAddr) -> &'static str {
    match address {
        IpAddr::V4(Ipv4Addr::LOCALHOST) | IpAddr::V6(Ipv6Addr::LOCALHOST) => "this machine",
        IpAddr::V4(Ipv4Addr::BROADCAST) => "everyone",
        _ => "another",
    }
}

fn main() {
    let texts = ["::2", "255.255.255.255", "::1:0", "0.0.1.0", "ff::", "127.0.0.1", "::1", "0.0.0.255", "::1"];
    let addresses: Vec<IpAddr> = texts.iter().map(|text| text.parse().unwrap()).collect();
    println!("{:?}", addresses.iter().map(|address| kind(*address)).collect::<Vec<_>>());
    println!("{:?}", addresses.iter().collect::<BTreeSet<_>>());
    println!("{}", addresses.iter().collect::<HashSet<_>>().len());
    print!("{} {} ", size_of::<IpAddr>(), align_of::<Ipv6Addr>());
    println!("{} {}", size_of::<SocketAddrV4>(), size_of::<SocketAddr>());
}
