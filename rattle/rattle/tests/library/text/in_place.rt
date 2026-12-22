// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is shown, joined or repeated with no text in between.

#![dialect(Rust)]

use std::ffi::{CString, OsStr};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddrV4, SocketAddrV6};
use std::os::unix::ffi::OsStrExt;
use std::time::Duration;

fn durations() {
    let nanos = [0, 999, 1_050, 1_500, 2_500, 999_499, 999_500, 1_000_001, 500_000_000, 500_000_001, 999_999_999];
    for secs in [0, 2, 9, u64::MAX] {
        for nano in nanos {
            let it = Duration::new(secs, nano);
            println!("{it:?} {it:.0?} {it:.1?} {it:+.3?} {it:.8?} {it:.12?} [{it:9?}] [{it:>12.2?}] [{it:*^+25.0?}]");
        }
    }
}

fn addresses() {
    for port in [0, 10, 65_535] {
        let four = SocketAddrV4::new(Ipv4Addr::new(255, 255, 255, 255), port);
        println!("{four} [{four:>23}] [{four:.17}] {four:+}");
        for scope in [0, 7, u32::MAX] {
            let long = SocketAddrV6::new(Ipv6Addr::from(u128::MAX), port, 3, scope);
            let mapped = SocketAddrV6::new(Ipv4Addr::new(255, 0, 10, 200).to_ipv6_mapped(), port, 0, scope);
            let short = SocketAddrV6::new(Ipv6Addr::UNSPECIFIED, port, 0, scope);
            println!("{long} {mapped:?} [{short:<12}]");
        }
    }
}

fn quoted() {
    for bytes in [&b""[..], b"plain", b"'\"\\\n\t\x01\x7f", b"\xff\xc3\xa9\xc3", "e\u{301}\u{200b}".as_bytes()] {
        println!("{:?} {:?}", OsStr::from_bytes(bytes), CString::new(bytes).unwrap());
    }
}

fn joined() {
    let words = [String::from("ab"), String::new(), String::from("é")];
    let lists = [vec![1, 2], vec![], vec![3]];
    let parts: Vec<&[i32]> = lists.iter().map(|list| list.as_slice()).collect();
    let arrays = [[1, 2], [3, 4], [5, 6]];
    for count in 0..4 {
        println!("{:?} {:?}", words[..count].join(", "), words[..count].concat());
        println!("{:?} {:?}", lists[..count].join(&0), lists[..count].concat());
        println!("{:?} {:?}", parts[..count].join(&[8, 9][..]), parts[..count].concat());
        println!("{:?} {:?}", arrays[..count].join(&0), arrays[..count].concat());
    }
}

fn repeated() {
    let mut text = String::from("aé");
    for start in [0, 1, 3, 6] {
        text.extend_from_within(start..);
        text.extend_from_within(..start);
        text.extend_from_within(start..start);
        println!("{text}");
    }
}

fn main() {
    durations();
    addresses();
    quoted();
    joined();
    repeated();
}
