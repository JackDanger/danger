// Modified by Anthropic, 2026-12-14

use core::lang::rust::native::{Eq, Hash, Ord, PartialEq, PartialOrd};
use core::marker::Model;
use core::str::FromStr;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::net::parse::{self, AddrParseError, Expected};
use crate::net::{Ipv4Addr, Ipv6Addr};

/// A contract sees the bits, on the left for `V4` and on the right for `V6`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IpAddr {
    V4(Ipv4Addr),
    V6(Ipv6Addr),
}

impl Model for IpAddr {
    ghost Value = { ℕ ⊎ ℕ };
    ghost V4 = { λ ip. inl ip };
    ghost V6 = { λ ip. inr ip };
}

impl IpAddr {
    pub const fn is_ipv4(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_v4 self.now }
    {
        matches!(self, IpAddr::V4(_))
    }

    pub const fn is_ipv6(&self) -> bool
        ensures { result ≡ not (specs.net_ranges.is_v4 self.now) }
    {
        matches!(self, IpAddr::V6(_))
    }

    pub const fn is_unspecified(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_unspecified self.now }
    {
        match self {
            IpAddr::V4(it) => it.is_unspecified(),
            IpAddr::V6(it) => it.is_unspecified(),
        }
    }

    pub const fn is_loopback(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_loopback self.now }
    {
        match self {
            IpAddr::V4(it) => it.is_loopback(),
            IpAddr::V6(it) => it.is_loopback(),
        }
    }

    pub const fn is_multicast(&self) -> bool
        ensures { result ≡ specs.net_ranges.is_multicast self.now }
    {
        match self {
            IpAddr::V4(it) => it.is_multicast(),
            IpAddr::V6(it) => it.is_multicast(),
        }
    }

    /// This turns `::ffff:a.b.c.d` into `a.b.c.d`.
    pub const fn to_canonical(&self) -> IpAddr
        ensures { result ≡ specs.net_ranges.canonical self.now }
    {
        match self {
            IpAddr::V4(_) => *self,
            IpAddr::V6(it) => it.to_canonical(),
        }
    }
}

impl From<Ipv4Addr> for IpAddr {
    ghost from_gives = { λ address result. result ≡ inl address };

    fn from(address: Ipv4Addr) -> IpAddr {
        IpAddr::V4(address)
    }
}

impl From<Ipv6Addr> for IpAddr {
    ghost from_gives = { λ address result. result ≡ inr address };

    fn from(address: Ipv6Addr) -> IpAddr {
        IpAddr::V6(address)
    }
}

impl From<[u8; 4]> for IpAddr {
    ghost from_gives = { λ octets result. result ≡ inl (specs.net.of_octets octets) };

    fn from(octets: [u8; 4]) -> IpAddr {
        IpAddr::V4(Ipv4Addr::from_octets(octets))
    }
}

impl From<[u8; 16]> for IpAddr {
    ghost from_gives = { λ octets result. result ≡ inr (specs.net.of_octets octets) };

    fn from(octets: [u8; 16]) -> IpAddr {
        IpAddr::V6(Ipv6Addr::from_octets(octets))
    }
}

impl From<[u16; 8]> for IpAddr {
    ghost from_gives = { λ segments result. result ≡ inr (specs.net.of_segments segments) };

    fn from(segments: [u16; 8]) -> IpAddr {
        IpAddr::V6(Ipv6Addr::from_segments(segments))
    }
}

impl Display for IpAddr {
    ghost shows = { λ address. Some (specs.fmt.exactly (specs.net.ip_text address)) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            IpAddr::V4(it) => Display::fmt(it, f),
            IpAddr::V6(it) => Display::fmt(it, f),
        }
    }
}

impl Debug for IpAddr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

impl FromStr for IpAddr {
    type Err = AddrParseError;

    ghost from_str_gives = { specs.net.Parses specs.net.IsIp };

    #[partial]
    #[never_panics]
    fn from_str(text: &str) -> Result<IpAddr, AddrParseError> {
        match parse::ip(text) {
            Some(address) => Ok(address),
            None => Err(AddrParseError(Expected::Ip)),
        }
    }
}
