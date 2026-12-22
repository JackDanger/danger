// Modified by Anthropic, 2026-12-14

//! Reading addresses from text.

#![dialect(Rattle)]

use core::lang::rust::native::{Eq, PartialEq};
use crate::error::Error;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};

#[derive(Clone, Debug, Drop, PartialEq, Eq)]
pub struct AddrParseError(pub(super) Expected);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Expected {
    Ip,
    Ipv4,
    Ipv6,
    Socket,
    SocketV4,
    SocketV6,
}

impl Display for AddrParseError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad_message(match self.0 {
            Expected::Ip => "invalid IP address syntax",
            Expected::Ipv4 => "invalid IPv4 address syntax",
            Expected::Ipv6 => "invalid IPv6 address syntax",
            Expected::Socket => "invalid socket address syntax",
            Expected::SocketV4 => "invalid IPv4 socket address syntax",
            Expected::SocketV6 => "invalid IPv6 socket address syntax",
        })
    }
}

impl Error for AddrParseError {}

pub(super) fn ip(text: &str) -> Option<IpAddr>
    ensures { (address : ℕ ⊎ ℕ) → result ≡ Some address ↔ specs.net.IsIp text.now address }
{
    match ipv4(text) {
        Some(address) => Some(IpAddr::V4(address)),
        None => Some(IpAddr::V6(ipv6(text)?)),
    }
}

pub(super) fn ipv4(text: &str) -> Option<Ipv4Addr>
    ensures { (ip : ℕ) → result ≡ Some ip ↔ specs.net.IsIpv4 text.now ip }
{
    let (bits, rest) = take_ipv4(text.as_bytes())?;
    if rest.is_empty() { Some(Ipv4Addr::from_bits(bits)) } else { None }
}

pub(super) fn ipv6(text: &str) -> Option<Ipv6Addr>
    ensures { (ip : ℕ) → result ≡ Some ip ↔ specs.net.IsIpv6 text.now ip }
{
    let (bits, rest) = take_ipv6(text.as_bytes())?;
    if rest.is_empty() { Some(Ipv6Addr::from_bits(bits)) } else { None }
}

pub(super) fn socket(text: &str) -> Option<SocketAddr>
    ensures {
        (address : specs.net.SocketV4 ⊎ specs.net.SocketV6)
          → result ≡ Some address ↔ specs.net.IsSocket text.now address
    }
{
    match socket_v4(text) {
        Some(address) => Some(SocketAddr::V4(address)),
        None => Some(SocketAddr::V6(socket_v6(text)?)),
    }
}

pub(super) fn socket_v4(text: &str) -> Option<SocketAddrV4>
    ensures { (address : specs.net.SocketV4) → result ≡ Some address ↔ specs.net.IsSocketV4 text.now address }
{
    let (bits, rest) = take_ipv4(text.as_bytes())?;
    Some(SocketAddrV4::new(Ipv4Addr::from_bits(bits), port(rest)?))
}

pub(super) fn socket_v6(text: &str) -> Option<SocketAddrV6>
    ensures { (address : specs.net.SocketV6) → result ≡ Some address ↔ specs.net.IsSocketV6 text.now address }
{
    let (bits, rest) = take_ipv6(after(b'[', text.as_bytes())?)?;
    let (scope, rest) = take_scope(rest)?;
    Some(SocketAddrV6::new(Ipv6Addr::from_bits(bits), port(after(b']', rest)?)?, 0, scope))
}

/// A colon, and then a number.
fn port(text: &[u8]) -> Option<u16>
    ensures { (port : ℕ) → result ≡ Some port ↔ specs.net.IsPort text.now port }
{
    let (number, rest) = take_number(after(b':', text)?, 0xffff)?;
    if rest.is_empty() { Some(number as u16) } else { None }
}

// ---- Each of these reads from the start of its text, and also returns the rest.

fn take_ipv4(text: &[u8]) -> Option<(u32, &[u8])>
    ensures { specs.net_reading.seen result ≡ specs.net_reading.take_ipv4 text.now }
{
    let (a, rest) = take_octet(text)?;
    let (b, rest) = take_octet(after(b'.', rest)?)?;
    let (c, rest) = take_octet(after(b'.', rest)?)?;
    let (d, rest) = take_octet(after(b'.', rest)?)?;
    Some((a * 0x100_0000 + b * 0x1_0000 + c * 0x100 + d, rest))
}

/// It can't have a leading zero, which some other readers take to mean octal.
#[inline(always)]
fn take_octet(text: &[u8]) -> Option<(u32, &[u8])>
    ensures reads { specs.net_reading.seen result ≡ specs.net_reading.take_octet text.now }
    ensures fits { elim result [ Some it ↦ it.0 < 0x100 | None ↦ ⊤ ] }
{
    let (first, after_one) = take_digit(text)?;
    let Some((second, after_two)) = take_digit(after_one) else {
        return Some((first, after_one));
    };
    if first == 0 {
        return None;
    }
    let Some((third, after_three)) = take_digit(after_two) else {
        return Some((first * 10 + second, after_two));
    };
    let octet = first * 100 + second * 10 + third;
    if octet <= 0xff { Some((octet, after_three)) } else { None }
}

/// `::` stands for one or more segments that are zero.
fn take_ipv6(text: &[u8]) -> Option<(u128, &[u8])>
    ensures { specs.net_reading.seen result ≡ specs.net_reading.take_ipv6 text.now }
{
    let head = take_segments(text, 8);
    if head.room == 0 {
        return Some((head.bits, head.rest));
    }
    if head.is_dotted {
        return None;
    }
    let tail = take_segments(after(b':', after(b':', head.rest)?)?, head.room - 1);
    Some((head.bits << (16 * (head.room - 1)) << 16 | tail.bits, tail.rest))
}

#[derive(Clone, Copy)]
struct Segments<'a> {
    bits: u128,
    /// How many more there could have been.
    room: u32,
    /// The last two were written as an `Ipv4Addr`.
    is_dotted: bool,
    rest: &'a [u8],
}

/// As many as there are with single colons between them, up to `most`.
fn take_segments(text: &[u8], most: u32) -> Segments<'_>
    requires { most ≤ 8 }
    ensures reads {
        record { bits = result.bits; room = result.room; is_dotted = result.is_dotted; rest = result.rest.now }
          ≡ specs.net_reading.take_segments text.now most
    }
    ensures fits { result.room ≤ most × result.bits < 2 ^ (16 * (most - result.room)) }
{
    let (mut bits, mut room, mut next, mut rest) = (0u128, most, text, text);
    while room > 0 {
        let Some((segment, end)) = take_segment(next) else { break };
        if after(b'.', end).is_some() {
            if room >= 2 && let Some((last, end)) = take_ipv4(next) {
                return Segments { bits: bits * 0x1_0000_0000 + last as u128, room: room - 2, is_dotted: true, rest: end };
            }
            break;
        }

        bits = bits * 0x1_0000 + segment as u128;
        room -= 1;
        rest = end;
        let Some(later) = after(b':', end) else { break };
        next = later;
    }
    Segments { bits, room, is_dotted: false, rest }
}

/// One to four hexadecimal digits.
fn take_segment(text: &[u8]) -> Option<(u32, &[u8])>
    ensures reads { specs.net_reading.seen result ≡ specs.net_reading.take_segment text.now }
    ensures fits { elim result [ Some it ↦ it.0 < 0x1_0000 | None ↦ ⊤ ] }
{
    let (mut segment, mut rest) = take_hex_digit(text)?;
    let mut room = 3u32;
    while room > 0 {
        let Some((digit, later)) = take_hex_digit(rest) else { break };
        segment = segment * 16 + digit;
        rest = later;
        room -= 1;
    }
    Some((segment, rest))
}

/// It is 0 unless it is written, after a `%`.
fn take_scope(text: &[u8]) -> Option<(u32, &[u8])>
    ensures { specs.net_reading.seen result ≡ specs.net_reading.take_scope text.now }
{
    match after(b'%', text) {
        Some(digits) => take_number(digits, u32::MAX),
        None => Some((0, text)),
    }
}

/// Unlike `str::parse`, this allows no sign.
fn take_number(text: &[u8], most: u32) -> Option<(u32, &[u8])>
    ensures reads { specs.net_reading.seen result ≡ specs.net_reading.take_number text.now most }
    ensures fits { elim result [ Some it ↦ it.0 ≤ most | None ↦ ⊤ ] }
{
    let (first, mut rest) = take_digit(text)?;
    let mut number = first as u64;
    while number <= most as u64 {
        let Some((digit, later)) = take_digit(rest) else {
            return Some((number as u32, rest));
        };
        number = number * 10 + digit as u64;
        rest = later;
    }
    None
}

fn take_digit(text: &[u8]) -> Option<(u32, &[u8])>
    ensures reads { specs.net_reading.seen result ≡ specs.net_reading.take_digit text.now }
    ensures fits { elim result [ Some it ↦ it.0 < 10 | None ↦ ⊤ ] }
{
    let (byte, rest) = text.split_first()?;
    if *byte >= b'0' && *byte <= b'9' { Some(((*byte - b'0') as u32, rest)) } else { None }
}

/// Digits and letters come in no order, so nothing here branches on which it is.
fn take_hex_digit(text: &[u8]) -> Option<(u32, &[u8])>
    ensures reads { specs.net_reading.seen result ≡ specs.net_reading.take_hex_digit text.now }
    ensures fits { elim result [ Some it ↦ it.0 < 16 | None ↦ ⊤ ] }
{
    let (byte, rest) = text.split_first()?;
    let byte = *byte as u32;
    let is_digit = (byte / 16 == 3) & (byte % 16 <= 9);
    let is_letter = (byte / 64 == 1) & (byte % 32 >= 1) & (byte % 32 <= 6);
    if is_digit | is_letter { Some((byte % 16 + byte / 64 * 9, rest)) } else { None }
}

/// What follows `byte`, if the text starts with it.
fn after(byte: u8, text: &[u8]) -> Option<&[u8]>
    ensures { specs.net_reading.seen_text result ≡ specs.net_reading.after byte text.now }
{
    let (first, rest) = text.split_first()?;
    if *first == byte { Some(rest) } else { None }
}
