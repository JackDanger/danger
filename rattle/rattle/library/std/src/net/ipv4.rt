// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rattle)]

use core::marker::Model;
use core::ops::{BitAnd, BitOr, Not};
use core::str::FromStr;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::net::parse::{self, AddrParseError, Expected};
use crate::net::unaligned::Bits32;
use crate::net::{Ipv6Addr, show};

/// An address such as `127.0.0.1`. A contract sees its bits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ipv4Addr {
    bits: Bits32,
}

impl Model for Ipv4Addr {
    ghost Value = { ℕ };
    ghost Ipv4Addr = { λ bits. bits };
}

impl Ipv4Addr {
    pub const BITS: u32 = 32;

    pub const BROADCAST: Ipv4Addr = Ipv4Addr::from_bits(0xffff_ffff);
    pub const LOCALHOST: Ipv4Addr = Ipv4Addr::from_bits(0x7f00_0001);
    pub const UNSPECIFIED: Ipv4Addr = Ipv4Addr::from_bits(0);

    pub const fn new(a: u8, b: u8, c: u8, d: u8) -> Ipv4Addr
        ensures { result ≡ specs.net.of_octets [ a, b, c, d ] }
    {
        Ipv4Addr::from_bits(a as u32 * 0x100_0000 + b as u32 * 0x1_0000 + c as u32 * 0x100 + d as u32)
    }

    pub const fn from_octets(octets: [u8; 4]) -> Ipv4Addr
        ensures { result ≡ specs.net.of_octets octets }
    {
        Ipv4Addr::new(octets[0], octets[1], octets[2], octets[3])
    }

    pub const fn octets(&self) -> [u8; 4]
        ensures { specs.net.of_octets result ≡ self.now }
    {
        let bits = self.bits.get();
        [(bits >> 24) as u8, (bits >> 16 & 0xff) as u8, (bits >> 8 & 0xff) as u8, (bits & 0xff) as u8]
    }

    #[inline]
    pub const fn from_bits(bits: u32) -> Ipv4Addr
        ensures { result ≡ bits }
    {
        Ipv4Addr { bits: Bits32::new(bits) }
    }

    #[inline]
    pub const fn to_bits(self) -> u32
        ensures { result ≡ self }
    {
        self.bits.get()
    }

    /// `::a.b.c.d`
    pub const fn to_ipv6_compatible(&self) -> Ipv6Addr
        ensures { (result ≡ self.now) × result < 2 ^ 32 }
    {
        Ipv6Addr::from_bits(self.bits.get() as u128)
    }

    /// `::ffff:a.b.c.d`
    pub const fn to_ipv6_mapped(&self) -> Ipv6Addr
        ensures { (result / 2 ^ 32 ≡ 0xffff) × (result % 2 ^ 32 ≡ self.now) }
    {
        Ipv6Addr::from_bits(0xffff_0000_0000 + self.bits.get() as u128)
    }

    // ---- The reserved ranges

    /// `0.0.0.0`
    pub const fn is_unspecified(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_unspecified (inl self.now) }
    {
        self.bits.get() == 0
    }

    /// `127.0.0.0/8`
    pub const fn is_loopback(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_loopback (inl self.now) }
    {
        self.bits.get() >> 24 == 127
    }

    /// `10.0.0.0/8`, `172.16.0.0/12` and `192.168.0.0/16`
    pub const fn is_private(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_private self.now }
    {
        self.bits.get() >> 24 == 10 || self.bits.get() >> 20 == 0xac1 || self.bits.get() >> 16 == 0xc0a8
    }

    /// `169.254.0.0/16`
    pub const fn is_link_local(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_in_v4 [ 169, 254, 0, 0 ] 16 self.now }
    {
        self.bits.get() >> 16 == 0xa9fe
    }

    /// `192.0.2.0/24`, `198.51.100.0/24` and `203.0.113.0/24`
    pub const fn is_documentation(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_documentation self.now }
    {
        matches!(self.bits.get() >> 8, 0xc0_0002 | 0xc6_3364 | 0xcb_0071)
    }

    /// `224.0.0.0/4`
    pub const fn is_multicast(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_multicast (inl self.now) }
    {
        self.bits.get() >> 28 == 0xe
    }

    /// `255.255.255.255`
    pub const fn is_broadcast(&self) -> bool
        ensures { result ≡ eqb self.now (specs.net.of_octets [ 255, 255, 255, 255 ]) }
    {
        self.bits.get() == u32::MAX
    }
}

impl From<[u8; 4]> for Ipv4Addr {
    ghost from_gives = { λ octets result. result ≡ specs.net.of_octets octets };

    fn from(octets: [u8; 4]) -> Ipv4Addr {
        Ipv4Addr::from_octets(octets)
    }
}

impl From<u32> for Ipv4Addr {
    ghost from_gives = { λ bits result. result ≡ bits };

    fn from(bits: u32) -> Ipv4Addr {
        Ipv4Addr::from_bits(bits)
    }
}

impl From<Ipv4Addr> for u32 {
    ghost from_gives = { λ address result. result ≡ address };

    fn from(address: Ipv4Addr) -> u32 {
        address.bits.get()
    }
}

impl BitAnd for Ipv4Addr {
    type Output = Ipv4Addr;

    ghost gives = { specs.operators.IsAnd };

    fn bitand(self, other: Ipv4Addr) -> Ipv4Addr {
        Ipv4Addr::from_bits(self.bits.get() & other.bits.get())
    }
}

impl BitOr for Ipv4Addr {
    type Output = Ipv4Addr;

    ghost gives = { specs.operators.IsOr };

    fn bitor(self, other: Ipv4Addr) -> Ipv4Addr {
        Ipv4Addr::from_bits(self.bits.get() | other.bits.get())
    }
}

impl Not for Ipv4Addr {
    type Output = Ipv4Addr;

    ghost gives = { λ a result. result ≡ 2 ^ 32 - 1 - a };

    fn not(self) -> Ipv4Addr {
        Ipv4Addr::from_bits(!self.bits.get())
    }
}

impl Display for Ipv4Addr {
    ghost shows = { λ address. Some (specs.fmt.exactly (specs.net.ipv4_text address)) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(show::ipv4(*self).as_str())
    }
}

impl Debug for Ipv4Addr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl FromStr for Ipv4Addr {
    type Err = AddrParseError;

    ghost from_str_gives = { specs.net.Parses specs.net.IsIpv4 };

    #[partial]
    #[never_panics]
    fn from_str(text: &str) -> Result<Ipv4Addr, AddrParseError> {
        match parse::ipv4(text) {
            Some(address) => Ok(address),
            None => Err(AddrParseError(Expected::Ipv4)),
        }
    }
}
