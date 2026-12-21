// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rattle)]

use core::marker::Model;
use core::ops::{BitAnd, BitOr, Not};
use core::str::FromStr;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::net::parse::{self, AddrParseError, Expected};
use crate::net::unaligned::Bits128;
use crate::net::{IpAddr, Ipv4Addr, show};

/// An address such as `2001:db8::1`. A contract sees its bits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Ipv6Addr {
    bits: Bits128,
}

impl Model for Ipv6Addr {
    ghost Value = { ℕ };
    ghost Ipv6Addr = { λ bits. bits };
}

impl Ipv6Addr {
    pub const BITS: u32 = 128;

    pub const LOCALHOST: Ipv6Addr = Ipv6Addr::from_bits(1);
    pub const UNSPECIFIED: Ipv6Addr = Ipv6Addr::from_bits(0);

    pub const fn new(a: u16, b: u16, c: u16, d: u16, e: u16, f: u16, g: u16, h: u16) -> Ipv6Addr
        ensures { result ≡ specs.net.of_segments [ a, b, c, d, e, f, g, h ] }
    {
        Ipv6Addr::from_halves(half(a, b, c, d), half(e, f, g, h))
    }

    pub const fn from_segments(segments: [u16; 8]) -> Ipv6Addr
        ensures { result ≡ specs.net.of_segments segments }
    {
        let [a, b, c, d, e, f, g, h] = segments;
        Ipv6Addr::new(a, b, c, d, e, f, g, h)
    }

    pub const fn segments(&self) -> [u16; 8]
        ensures { result ≡ specs.net.segments_of self.now }
    {
        let [a, b, c, d] = quarters(self.high());
        let [e, f, g, h] = quarters(self.low());
        [a, b, c, d, e, f, g, h]
    }

    pub const fn from_octets(octets: [u8; 16]) -> Ipv6Addr
        ensures { result ≡ specs.net.of_octets octets }
    {
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = octets;
        Ipv6Addr::from_halves(word_of([a, b, c, d, e, f, g, h]), word_of([i, j, k, l, m, n, o, p]))
    }

    pub const fn octets(&self) -> [u8; 16]
        ensures { specs.net.of_octets result ≡ self.now }
    {
        let [a, b, c, d, e, f, g, h] = octets_of(self.high());
        let [i, j, k, l, m, n, o, p] = octets_of(self.low());
        [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]
    }

    #[inline]
    const fn from_halves(high: u64, low: u64) -> Ipv6Addr
        ensures { result ≡ high * 2 ^ 64 + low }
    {
        Ipv6Addr { bits: Bits128::new(high, low) }
    }

    #[inline]
    const fn high(self) -> u64
        ensures { result ≡ self / 2 ^ 64 }
    {
        self.bits.halves().0
    }

    #[inline]
    const fn low(self) -> u64
        ensures { result ≡ self % 2 ^ 64 }
    {
        self.bits.halves().1
    }

    #[inline]
    pub const fn from_bits(bits: u128) -> Ipv6Addr
        ensures { result ≡ bits }
    {
        Ipv6Addr::from_halves((bits >> 64) as u64, (bits & 0xffff_ffff_ffff_ffff) as u64)
    }

    #[inline]
    pub const fn to_bits(self) -> u128
        ensures { result ≡ self }
    {
        self.bits.get()
    }

    // ---- Those that hold an `Ipv4Addr`

    /// From `::ffff:a.b.c.d` or `::a.b.c.d`.
    pub const fn to_ipv4(&self) -> Option<Ipv4Addr>
        ensures {
            result ≡ cond (eqb (self.now / 2 ^ 32) 0 || eqb (self.now / 2 ^ 32) 0xffff) (Some (self.now % 2 ^ 32)) None
        }
    {
        if self.bits.get() >> 32 == 0 { Some(self.tail()) } else { self.to_ipv4_mapped() }
    }

    /// From `::ffff:a.b.c.d`.
    pub const fn to_ipv4_mapped(&self) -> Option<Ipv4Addr>
        ensures { result ≡ cond (eqb (self.now / 2 ^ 32) 0xffff) (Some (self.now % 2 ^ 32)) None }
    {
        if self.bits.get() >> 32 == 0xffff { Some(self.tail()) } else { None }
    }

    pub const fn to_canonical(&self) -> IpAddr
        ensures { result ≡ specs.net_ranges.canonical (inr self.now) }
    {
        let Some(mapped) = self.to_ipv4_mapped() else { return IpAddr::V6(*self) };
        IpAddr::V4(mapped)
    }

    const fn tail(self) -> Ipv4Addr
        ensures { result ≡ self % 2 ^ 32 }
    {
        Ipv4Addr::from_bits((self.bits.get() & 0xffff_ffff) as u32)
    }

    // ---- The reserved ranges

    /// `::`
    pub const fn is_unspecified(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_unspecified (inr self.now) }
    {
        self.bits.get() == 0
    }

    /// `::1`
    pub const fn is_loopback(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_loopback (inr self.now) }
    {
        self.bits.get() == 1
    }

    /// `fc00::/7`
    pub const fn is_unique_local(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_in_v6 0xfc00 7 self.now }
    {
        self.bits.get() >> 121 == 0xfc >> 1
    }

    /// `fe80::/10`
    pub const fn is_unicast_link_local(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_in_v6 0xfe80 10 self.now }
    {
        self.bits.get() >> 118 == 0xfe80 >> 6
    }

    /// `ff00::/8`
    pub const fn is_multicast(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_multicast (inr self.now) }
    {
        self.bits.get() >> 120 == 0xff
    }
}

const fn half(a: u16, b: u16, c: u16, d: u16) -> u64
    ensures { result ≡ specs.net.of_segments [ a, b, c, d ] }
{
    a as u64 * 0x1_0000_0000_0000 + b as u64 * 0x1_0000_0000 + c as u64 * 0x1_0000 + d as u64
}

const fn quarters(half: u64) -> [u16; 4]
    ensures { result ≡ [ half / 2 ^ 48, half / 2 ^ 32 % 2 ^ 16, half / 2 ^ 16 % 2 ^ 16, half % 2 ^ 16 ] }
{
    [(half >> 48) as u16, (half >> 32 & 0xffff) as u16, (half >> 16 & 0xffff) as u16, (half & 0xffff) as u16]
}

#[inline(always)]
const fn word_of(octets: [u8; 8]) -> u64
    ensures { result ≡ specs.net.of_octets octets }
{
    let [a, b, c, d, e, f, g, h] = octets;
    let high = a as u64 * 0x100_0000 + b as u64 * 0x1_0000 + c as u64 * 0x100 + d as u64;
    let low = e as u64 * 0x100_0000 + f as u64 * 0x1_0000 + g as u64 * 0x100 + h as u64;
    high * 0x1_0000_0000 + low
}

#[inline(always)]
const fn octets_of(word: u64) -> [u8; 8]
    ensures { specs.net.of_octets result ≡ word }
{
    [
        (word >> 56) as u8,
        (word >> 48 & 0xff) as u8,
        (word >> 40 & 0xff) as u8,
        (word >> 32 & 0xff) as u8,
        (word >> 24 & 0xff) as u8,
        (word >> 16 & 0xff) as u8,
        (word >> 8 & 0xff) as u8,
        (word & 0xff) as u8,
    ]
}

impl From<[u8; 16]> for Ipv6Addr {
    ghost from_gives = { λ octets result. result ≡ specs.net.of_octets octets };

    fn from(octets: [u8; 16]) -> Ipv6Addr {
        Ipv6Addr::from_octets(octets)
    }
}

impl From<[u16; 8]> for Ipv6Addr {
    ghost from_gives = { λ segments result. result ≡ specs.net.of_segments segments };

    fn from(segments: [u16; 8]) -> Ipv6Addr {
        Ipv6Addr::from_segments(segments)
    }
}

impl From<u128> for Ipv6Addr {
    ghost from_gives = { λ bits result. result ≡ bits };

    fn from(bits: u128) -> Ipv6Addr {
        Ipv6Addr::from_bits(bits)
    }
}

impl From<Ipv6Addr> for u128 {
    ghost from_gives = { λ address result. result ≡ address };

    fn from(address: Ipv6Addr) -> u128 {
        address.bits.get()
    }
}

impl BitAnd for Ipv6Addr {
    type Output = Ipv6Addr;

    ghost gives = { specs.operators.IsAnd };

    fn bitand(self, other: Ipv6Addr) -> Ipv6Addr {
        Ipv6Addr::from_bits(self.bits.get() & other.bits.get())
    }
}

impl BitOr for Ipv6Addr {
    type Output = Ipv6Addr;

    ghost gives = { specs.operators.IsOr };

    fn bitor(self, other: Ipv6Addr) -> Ipv6Addr {
        Ipv6Addr::from_bits(self.bits.get() | other.bits.get())
    }
}

impl Not for Ipv6Addr {
    type Output = Ipv6Addr;

    ghost gives = { λ a result. result ≡ 2 ^ 128 - 1 - a };

    fn not(self) -> Ipv6Addr {
        Ipv6Addr::from_bits(!self.bits.get())
    }
}

impl Display for Ipv6Addr {
    ghost shows = { λ address. Some (specs.fmt.exactly (specs.net.ipv6_text address)) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(show::ipv6(*self).as_str())
    }
}

impl Debug for Ipv6Addr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl FromStr for Ipv6Addr {
    type Err = AddrParseError;

    ghost from_str_gives = { specs.net.Parses specs.net.IsIpv6 };

    #[partial]
    #[never_panics]
    fn from_str(text: &str) -> Result<Ipv6Addr, AddrParseError> {
        match parse::ipv6(text) {
            Some(address) => Ok(address),
            None => Err(AddrParseError(Expected::Ipv6)),
        }
    }
}
