// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV6};

const PIECES: [&str; 24] = [
    ":", ":", ":", "::", ".", ".", "0", "1", "00", "09", "25", "255", "256", "1000", "f", "Ab", "fFfF", "12345", "g", "[",
    "]", "%", "1.2.3.4", "1:2:3",
];

fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn mix(sum: &mut u64, text: &str) {
    for byte in text.bytes() {
        *sum = (*sum ^ byte as u64).wrapping_mul(0x100_0000_01b3);
    }
}

/// Texts made of pieces of addresses, bare and with a port.
fn random_texts() {
    let (mut state, mut sum, mut accepted) = (7, 0, [0; 3]);
    for _ in 0..60000 {
        let mut text = String::new();
        for _ in 0..next(&mut state) % 14 {
            text.push_str(PIECES[(next(&mut state) % 24) as usize]);
        }
        let ip = text.parse::<IpAddr>();
        let v4 = format!("{text}:80").parse::<SocketAddr>();
        let v6 = format!("[{text}]:65535").parse::<SocketAddr>();
        accepted[0] += ip.is_ok() as u32;
        accepted[1] += v4.is_ok() as u32;
        accepted[2] += v6.is_ok() as u32;
        mix(&mut sum, &format!("{ip:?} {v4:?} {v6:?}"));
    }
    println!("{accepted:?} {sum:x}");
}

/// Each byte, where a digit of a segment or of an octet could be.
fn each_byte() {
    let mut accepted = String::new();
    for byte in 0..128u8 {
        let letter = byte as char;
        if format!("1::{letter}2").parse::<Ipv6Addr>().is_ok() {
            accepted.push(letter);
        }
        if format!("1.2.3.1{letter}").parse::<Ipv4Addr>().is_ok() {
            accepted.push(letter);
        }
    }
    println!("{accepted} {:?}", "1::é".parse::<Ipv6Addr>());
}

/// Each pattern of zero segments, and each length of a segment or an octet.
fn shown() {
    let mut sum = 0;
    for zeros in 0..256 {
        let mut segments = [0xf, 0x10, 0xff, 0x100, 0xfff, 0x1000, 0xffff, 0xa];
        for index in 0..8 {
            if zeros >> index & 1 == 1 {
                segments[index] = 0;
            }
        }
        let address = Ipv6Addr::from(segments);
        assert!(address.to_string().parse::<Ipv6Addr>() == Ok(address));
        mix(&mut sum, &format!("{address}|{address:>30}|{address:.7}"));
    }
    for octet in 0..=255 {
        let address = Ipv4Addr::new(octet, 255 - octet, octet / 3, 9);
        assert!(address.to_string().parse::<Ipv4Addr>() == Ok(address));
        mix(&mut sum, &format!("{address}|{address:<16}|{}", address.to_ipv6_mapped()));
    }
    println!("{sum:x}");
    println!("{} {}", Ipv6Addr::from_bits(u128::MAX), Ipv4Addr::BROADCAST.to_ipv6_mapped());
}

fn main() {
    random_texts();
    each_byte();
    shown();
    for text in ["1.2.3.4:00080", "1.2.3.4:65536", "1.2.3.4:", "1.2.3.4:+1", "1.2.3.4:99999999999999999999"] {
        println!("{:?}", text.parse::<SocketAddr>());
    }
    for text in ["[::%4294967295]:1", "[::%4294967296]:1", "[::%]:1", "[::%007]:1", "[::]1", "[1:2:3:4:5:6:1.2.3.4]:0"] {
        println!("{:?}", text.parse::<SocketAddrV6>());
    }
}
