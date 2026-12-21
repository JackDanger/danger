// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `SocketAddr` as Linux's `sockaddr_in` or `sockaddr_in6`.

use crate::io::{self, Error, message};
use crate::net::socket::{AF_INET, AF_INET6, Family, RawAddress};
use crate::net::{Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};

pub(super) fn family(address: SocketAddr) -> Family {
    if address.is_ipv4() { Family::V4 } else { Family::V6 }
}

pub(super) fn encode(address: SocketAddr) -> RawAddress {
    let mut raw = RawAddress::new(if address.is_ipv4() { AF_INET } else { AF_INET6 });
    raw.push(&address.port().to_be_bytes());
    match address {
        SocketAddr::V4(it) => {
            raw.push(&it.ip().octets());
            raw.push(&[0; 8]);
        }
        SocketAddr::V6(it) => {
            raw.push(&it.flowinfo().to_le_bytes());
            raw.push(&it.ip().octets());
            raw.push(&it.scope_id().to_le_bytes());
        }
    }
    raw
}

#[partial]
#[never_panics]
pub(super) fn decode(address: RawAddress) -> io::Result<SocketAddr> {
    try_decode(address.as_slice()).ok_or(Error::with_message(message!(InvalidInput, "invalid argument")))
}

#[partial]
#[never_panics]
fn try_decode(bytes: &[u8]) -> Option<SocketAddr> {
    let family = u16::from_le_bytes(field(bytes, 0)?);
    let port = u16::from_be_bytes(field(bytes, 2)?);
    if family == AF_INET as u16 {
        Some(SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::from_octets(field(bytes, 4)?), port)))
    } else if family == AF_INET6 as u16 {
        let flowinfo = u32::from_le_bytes(field(bytes, 4)?);
        let ip = Ipv6Addr::from_octets(field(bytes, 8)?);
        let scope_id = u32::from_le_bytes(field(bytes, 24)?);
        Some(SocketAddr::V6(SocketAddrV6::new(ip, port, flowinfo, scope_id)))
    } else {
        None
    }
}

fn field<const N: usize>(bytes: &[u8], offset: usize) -> Option<[u8; N]> {
    Some(*bytes.get(offset..)?.first_chunk::<N>()?)
}
