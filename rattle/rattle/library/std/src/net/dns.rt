// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Asks name servers for a host's addresses, as RFC 1035 has a stub resolver do.

mod exchange;
pub mod message;
mod settings;

pub use settings::Resolver;

use crate::io::{self, Error};
use crate::net::IpAddr;
use crate::vec::Vec;
use exchange::Outcome;
use message::Name;

impl Resolver {
    /// The IPv4 addresses, and then the IPv6 ones. It tries the name under each domain of the search list.
    /// It leaves that list at a domain that gets no answer, so that lost packets can't choose a later one's host.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn look_up(&self, host: &str) -> io::Result<Vec<IpAddr>> {
        let mut has_failed = false;
        for names in self.candidates(host.as_bytes()) {
            for name in names {
                match exchange::ask(self, &name)? {
                    Outcome::Found(addresses) => return Ok(addresses),
                    Outcome::Absent => {}
                    Outcome::ServerFailure => has_failed = true,
                    Outcome::Unanswered => {
                        has_failed = true;
                        break;
                    }
                }
            }
        }

        let message = if has_failed {
            io::message!(Uncategorized, "failed to lookup address information: no name server answered")
        } else {
            io::message!(Uncategorized, "failed to lookup address information: the name isn't known")
        };
        Err(Error::with_message(message))
    }

    /// The name alone and the names under the search list, in the order to try them. A name that ends in a dot
    /// is only tried alone, and one with enough dots is tried alone first.
    #[partial]
    #[never_panics]
    fn candidates(&self, host: &[u8]) -> [Vec<Name>; 2] {
        let (mut alone, mut searched) = (Vec::new(), Vec::new());
        if let Some(whole) = host.strip_suffix(b".") {
            alone.extend(Name::new(whole, &[]));
            return [alone, searched];
        }

        alone.extend(Name::new(host, &[]));
        for domain in self.search.iter() {
            searched.extend(Name::new(host, domain.as_slice()));
        }
        let dots = host.iter().filter(|byte| **byte == b'.').count();
        if dots >= self.dots { [alone, searched] } else { [searched, alone] }
    }
}
