// Modified by Anthropic, 2026-12-14

//! Showing an address or a socket.

#![dialect(Rattle)]

use core::marker::Model;
use core::str;
use crate::fmt::{self, Formatter};
use crate::net::encoding::decode;
use crate::net::socket::Socket;
use crate::net::{Ipv4Addr, Ipv6Addr, SocketAddrV4, SocketAddrV6};

pub(super) fn ipv4(address: Ipv4Addr) -> Text
    ensures { result ≡ specs.net.ipv4_text address }
{
    let mut text = Text::new();
    text.push_ipv4(address);
    text
}

/// In the form that RFC 5952 recommends.
pub(super) fn ipv6(address: Ipv6Addr) -> Text
    ensures { result ≡ specs.net.ipv6_text address }
{
    let mut text = Text::new();
    text.push_ipv6(address);
    text
}

pub(super) fn socket_v4(address: &SocketAddrV4) -> Text
    ensures { result ≡ specs.net.socket_v4_text address.now }
{
    let mut text = Text::new();
    text.push_ipv4(*address.ip());
    text.push(b':');
    text.push_number(address.port() as u32);
    text
}

pub(super) fn socket_v6(address: &SocketAddrV6) -> Text
    ensures { result ≡ specs.net.socket_v6_text address.now }
{
    let mut text = Text::new();
    text.push(b'[');
    text.push_ipv6(*address.ip());
    text.push_scope(address.scope_id());
    text.push(b']');
    text.push(b':');
    text.push_number(address.port() as u32);
    text
}

/// The start and the length of the first of the longest runs.
fn longest_zeros(segments: &[u16]) -> (usize, usize)
    ensures finds { (result.0, result.1) ≡ specs.net.longest_zeros segments.now }
    ensures fits { result.0 + result.1 ≤ length segments.now }
{
    let (mut index, mut run) = (segments.len(), 0);
    let (mut start, mut count) = (index, 0);
    while index > 0 {
        index -= 1;
        run = if segments[index] == 0 { run + 1 } else { 0 };
        if run >= count {
            (start, count) = (index, run);
        }
    }
    (start, count)
}

/// Eight segments of four digits, each with a colon, and then brackets, a scope and a port.
const ROOM: usize = 64;

/// An address's text so far. A contract sees the list of its bytes.
#[derive(Drop)]
pub(super) struct Text {
    bytes: [u8; ROOM],
    len: usize,
    ghost fits: { len ≤ length bytes × (length bytes ≡ 64) },
    ghost is_utf8: { specs.str.is_utf8 (take len bytes) ≡ true },
}

impl Model for Text {
    ghost Value = { List ℕ };
    ghost Text = { λ bytes len. take len bytes };
}

impl Text {
    fn new() -> Text
        ensures { result ≡ [] }
    {
        Text { bytes: [0; ROOM], len: 0 }
    }

    pub(super) fn as_str(&self) -> &str
        ensures { result.now ≡ self.now }
    {
        let bytes: &[u8] = &self.bytes;
        unsafe { str::from_utf8_unchecked(bytes.split_at(self.len).0) }
    }

    fn push(&mut self, byte: u8)
        requires { byte < 0x80 × length self.old < 64 }
        ensures { self.new ≡ self.old ++ [ byte ] }
    {
        self.bytes[self.len] = byte;
        self.len += 1;
    }

    fn push_ipv4(&mut self, address: Ipv4Addr)
        requires { length self.old + 15 ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.net.ipv4_text address }
        ensures is_short { length self.new ≤ length self.old + 15 }
    {
        let [a, b, c, d] = address.octets();
        self.push_octet(a);
        self.push(b'.');
        self.push_octet(b);
        self.push(b'.');
        self.push_octet(c);
        self.push(b'.');
        self.push_octet(d);
    }

    fn push_octet(&mut self, octet: u8)
        requires { length self.old + 3 ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.decimal.of_natural octet }
        ensures is_short { length self.new ≤ length self.old + 3 }
    {
        if octet >= 100 {
            self.push(b'0' + octet / 100);
        }
        if octet >= 10 {
            self.push(b'0' + octet / 10 % 10);
        }
        self.push(b'0' + octet % 10);
    }

    fn push_number(&mut self, number: u32)
        requires { length self.old + length (specs.decimal.of_natural number) ≤ 64 }
        ensures { self.new ≡ self.old ++ specs.decimal.of_natural number }
    {
        if number >= 10 {
            self.push_number(number / 10);
        }
        self.push(b'0' + (number % 10) as u8);
    }

    fn push_scope(&mut self, scope: u32)
        requires { length self.old + 11 ≤ 64 }
        ensures writes {
            self.new ≡ self.old ++ cond (eqb scope 0) [] (specs.net.percent ∷ specs.decimal.of_natural scope)
        }
        ensures is_short { length self.new ≤ length self.old + 11 }
    {
        if scope == 0 {
            return;
        }
        self.push(b'%');
        self.push_number(scope);
    }

    fn push_ipv6(&mut self, address: Ipv6Addr)
        requires { length self.old + 40 ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.net.ipv6_text address }
        ensures is_short { length self.new ≤ length self.old + 40 }
    {
        match address.to_ipv4_mapped() {
            Some(mapped) => self.push_mapped(mapped),
            None => self.push_shortened(&address.segments()),
        }
    }

    fn push_mapped(&mut self, mapped: Ipv4Addr)
        requires { length self.old + 22 ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.net.mapped_text mapped }
        ensures is_short { length self.new ≤ length self.old + 22 }
    {
        self.push(b':');
        self.push(b':');
        self.push_segment(0xffff);
        self.push(b':');
        self.push_ipv4(mapped);
    }

    fn push_shortened(&mut self, segments: &[u16])
        requires { length self.old + 5 * length segments.now ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.net.shortened segments.now }
        ensures is_short { length self.new ≤ length self.old + 5 * length segments.now }
    {
        let (start, count) = longest_zeros(segments);
        if count < 2 {
            return self.push_segments(segments);
        }
        self.push_segments(segments.split_at(start).0);
        self.push(b':');
        self.push(b':');
        self.push_segments(segments.split_at(start + count).1);
    }

    fn push_segments(&mut self, segments: &[u16])
        requires { length self.old + 5 * length segments.now ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.net.joined segments.now }
        ensures is_short { length self.new ≤ length self.old + 5 * length segments.now }
    {
        let mut index = 0;
        while index < segments.len() {
            if index > 0 {
                self.push(b':');
            }
            self.push_segment(segments[index]);
            index += 1;
        }
    }

    fn push_segment(&mut self, segment: u16)
        requires { length self.old + 4 ≤ 64 }
        ensures writes { self.new ≡ self.old ++ specs.net.segment_text segment }
        ensures is_short { length self.new ≤ length self.old + 4 }
    {
        if segment >= 0x1000 {
            self.push_hex_digit(segment / 0x1000 % 16);
        }
        if segment >= 0x100 {
            self.push_hex_digit(segment / 0x100 % 16);
        }
        if segment >= 0x10 {
            self.push_hex_digit(segment / 0x10 % 16);
        }
        self.push_hex_digit(segment % 16);
    }

    fn push_hex_digit(&mut self, digit: u16)
        requires { digit < 16 × length self.old < 64 }
        ensures { self.new ≡ self.old ++ [ specs.net.hex_digit digit ] }
    {
        self.push(if digit < 10 { b'0' + digit as u8 } else { b'a' - 10 + digit as u8 });
    }
}

/// It has whichever addresses Linux gives.
#[partial]
#[unconfined]
pub(super) fn socket(name: &str, socket: &Socket, shows_peer: bool, f: &mut Formatter<'_>) -> fmt::Result {
    let mut fields = f.debug_struct(name);
    if let Ok(bytes) = socket.local_address() && let Ok(address) = decode(bytes) {
        fields.field("addr", &address);
    }
    if shows_peer && let Ok(bytes) = socket.peer_address() && let Ok(address) = decode(bytes) {
        fields.field("peer", &address);
    }
    fields.field("fd", &socket.0.descriptor).finish()
}
