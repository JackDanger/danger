// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that `return` leaves, with a measure that counts what another crate's hidden type holds.

use core::marker::Model;
use piles::Pile;

pub struct Drawer<T> {
    socks: Pile<T>,
}

impl<T> Model for Drawer<T> {
    ghost Value = { List T };
    ghost Drawer = { λ socks. socks };
}

impl<T> Drawer<T> {
    /// How many socks get a partner, when they are taken two at a time.
    #[total]
    pub fn matched(&self) -> usize
        ensures even { result % 2 ≡ 0 }
        ensures within { result ≤ length self.now }
        ensures nearly_all { length self.now < result + 2 }
    {
        let mut taken = 0;
        loop {
            if self.socks.len() - taken < 2 {
                return taken;
            }
            taken += 2;
        }
    }
}
