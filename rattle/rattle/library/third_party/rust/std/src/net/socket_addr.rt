// Modified by Anthropic, 2026-12-14

//! An address with a port.

use core::lang::rust::native::{Eq, Hash, Ord, PartialEq, PartialOrd};
use core::marker::Model;
use core::str::FromStr;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::net::parse::{self, AddrParseError, Expected};
use crate::net::{IpAddr, Ipv4Addr, Ipv6Addr, show};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SocketAddr {
    V4(SocketAddrV4),
    V6(SocketAddrV6),
}

impl Model for SocketAddr {
    ghost Value = { specs.net.SocketV4 ⊎ specs.net.SocketV6 };
    ghost V4 = { λ address. inl address };
    ghost V6 = { λ address. inr address };
}

impl SocketAddr {
    pub const fn new(ip: IpAddr, port: u16) -> SocketAddr
        ensures { result ≡ specs.net_ranges.socket ip port }
    {
        match ip {
            IpAddr::V4(ip) => SocketAddr::V4(SocketAddrV4::new(ip, port)),
            IpAddr::V6(ip) => SocketAddr::V6(SocketAddrV6::new(ip, port, 0, 0)),
        }
    }

    pub const fn ip(&self) -> IpAddr
        ensures { result ≡ specs.net_ranges.ip_of self.now }
    {
        match self {
            SocketAddr::V4(it) => IpAddr::V4(it.ip),
            SocketAddr::V6(it) => IpAddr::V6(it.ip),
        }
    }

    pub const fn set_ip(&mut self, ip: IpAddr)
        ensures { self.new ≡ specs.net_ranges.with_ip self.old ip }
    {
        *self = match (*self, ip) {
            (SocketAddr::V6(old), IpAddr::V6(ip)) => SocketAddr::V6(SocketAddrV6 { ip, ..old }),
            (old, ip) => SocketAddr::new(ip, old.port()),
        };
    }

    pub const fn port(&self) -> u16
        ensures { result ≡ specs.net_ranges.port_of self.now }
    {
        match self {
            SocketAddr::V4(it) => it.port,
            SocketAddr::V6(it) => it.port,
        }
    }

    pub const fn set_port(&mut self, port: u16)
        ensures { self.new ≡ specs.net_ranges.with_port self.old port }
    {
        match self {
            SocketAddr::V4(it) => it.port = port,
            SocketAddr::V6(it) => it.port = port,
        }
    }

    pub const fn is_ipv4(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_v4 self.now }
    {
        matches!(self, SocketAddr::V4(_))
    }

    pub const fn is_ipv6(&self) -> bool
        ensures { result ≡ not (specs.net_ranges.is_v4 self.now) }
    {
        matches!(self, SocketAddr::V6(_))
    }
}

impl From<SocketAddrV4> for SocketAddr {
    ghost from_gives = { λ address result. result ≡ inl address };

    fn from(address: SocketAddrV4) -> SocketAddr {
        SocketAddr::V4(address)
    }
}

impl From<SocketAddrV6> for SocketAddr {
    ghost from_gives = { λ address result. result ≡ inr address };

    fn from(address: SocketAddrV6) -> SocketAddr {
        SocketAddr::V6(address)
    }
}

impl<I: Into<IpAddr>> From<(I, u16)> for SocketAddr {
    ghost from_gives = {
        λ parts result. (ip : _) × I-Into.into_gives parts.0 ip × (result ≡ specs.net_ranges.socket ip parts.1)
    };

    fn from(parts: (I, u16)) -> SocketAddr {
        let (ip, port) = parts;
        SocketAddr::new(I::into(ip), port)
    }
}

impl Display for SocketAddr {
    ghost shows = { λ address. Some (specs.fmt.exactly (specs.net.socket_text address)) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            SocketAddr::V4(it) => Display::fmt(it, f),
            SocketAddr::V6(it) => Display::fmt(it, f),
        }
    }
}

impl Debug for SocketAddr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl FromStr for SocketAddr {
    type Err = AddrParseError;

    ghost from_str_gives = { specs.net.Parses specs.net.IsSocket };

    #[partial]
    #[never_panics]
    fn from_str(text: &str) -> Result<SocketAddr, AddrParseError> {
        match parse::socket(text) {
            Some(address) => Ok(address),
            None => Err(AddrParseError(Expected::Socket)),
        }
    }
}

/// Such as `127.0.0.1:80`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SocketAddrV4 {
    ip: Ipv4Addr,
    port: u16,
}

impl Model for SocketAddrV4 {
    ghost Value = { specs.net.SocketV4 };
    ghost SocketAddrV4 = { λ ip port. record { ip = ip; port = port } };
}

impl SocketAddrV4 {
    pub const fn new(ip: Ipv4Addr, port: u16) -> SocketAddrV4
        ensures { result ≡ record { ip = ip; port = port } }
    {
        SocketAddrV4 { ip, port }
    }

    pub const fn ip(&self) -> &Ipv4Addr
        ensures { result.now ≡ self.now.ip }
    {
        &self.ip
    }

    pub const fn set_ip(&mut self, ip: Ipv4Addr)
        ensures { self.new ≡ record (self.old) { ip = ip } }
    {
        self.ip = ip;
    }

    pub const fn port(&self) -> u16
        ensures { result ≡ self.now.port }
    {
        self.port
    }

    pub const fn set_port(&mut self, port: u16)
        ensures { self.new ≡ record (self.old) { port = port } }
    {
        self.port = port;
    }
}

impl Display for SocketAddrV4 {
    ghost shows = { λ address. Some (specs.fmt.exactly (specs.net.socket_v4_text address)) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(show::socket_v4(self).as_str())
    }
}

impl Debug for SocketAddrV4 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl FromStr for SocketAddrV4 {
    type Err = AddrParseError;

    ghost from_str_gives = { specs.net.Parses specs.net.IsSocketV4 };

    #[partial]
    #[never_panics]
    fn from_str(text: &str) -> Result<SocketAddrV4, AddrParseError> {
        match parse::socket_v4(text) {
            Some(address) => Ok(address),
            None => Err(AddrParseError(Expected::SocketV4)),
        }
    }
}

/// Such as `[::1]:80`, or `[fe80::1%2]:80` with a scope.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SocketAddrV6 {
    ip: Ipv6Addr,
    port: u16,
    flowinfo: u32,
    scope_id: u32,
}

impl Model for SocketAddrV6 {
    ghost Value = { specs.net.SocketV6 };
    ghost SocketAddrV6 = {
        λ ip port flowinfo scope_id. record { ip = ip; port = port; flowinfo = flowinfo; scope_id = scope_id }
    };
}

impl SocketAddrV6 {
    pub const fn new(ip: Ipv6Addr, port: u16, flowinfo: u32, scope_id: u32) -> SocketAddrV6
        ensures { result ≡ record { ip = ip; port = port; flowinfo = flowinfo; scope_id = scope_id } }
    {
        SocketAddrV6 { ip, port, flowinfo, scope_id }
    }

    pub const fn ip(&self) -> &Ipv6Addr
        ensures { result.now ≡ self.now.ip }
    {
        &self.ip
    }

    pub const fn set_ip(&mut self, ip: Ipv6Addr)
        ensures { self.new ≡ record (self.old) { ip = ip } }
    {
        self.ip = ip;
    }

    pub const fn port(&self) -> u16
        ensures { result ≡ self.now.port }
    {
        self.port
    }

    pub const fn set_port(&mut self, port: u16)
        ensures { self.new ≡ record (self.old) { port = port } }
    {
        self.port = port;
    }

    pub const fn flowinfo(&self) -> u32
        ensures { result ≡ self.now.flowinfo }
    {
        self.flowinfo
    }

    pub const fn set_flowinfo(&mut self, flowinfo: u32)
        ensures { self.new ≡ record (self.old) { flowinfo = flowinfo } }
    {
        self.flowinfo = flowinfo;
    }

    pub const fn scope_id(&self) -> u32
        ensures { result ≡ self.now.scope_id }
    {
        self.scope_id
    }

    pub const fn set_scope_id(&mut self, scope_id: u32)
        ensures { self.new ≡ record (self.old) { scope_id = scope_id } }
    {
        self.scope_id = scope_id;
    }
}

impl Display for SocketAddrV6 {
    ghost shows = { λ address. Some (specs.fmt.exactly (specs.net.socket_v6_text address)) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(show::socket_v6(self).as_str())
    }
}

impl Debug for SocketAddrV6 {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl FromStr for SocketAddrV6 {
    type Err = AddrParseError;

    ghost from_str_gives = { specs.net.Parses specs.net.IsSocketV6 };

    #[partial]
    #[never_panics]
    fn from_str(text: &str) -> Result<SocketAddrV6, AddrParseError> {
        match parse::socket_v6(text) {
            Some(address) => Ok(address),
            None => Err(AddrParseError(Expected::SocketV6)),
        }
    }
}
