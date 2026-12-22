// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ranges whose items are several words long.

ghost { from Rattle.mid.types use Addr };
ghost { from Rattle.vector.specs.Turns.Ranged use Scaled, Spaced, Tabled, stride_of };
ghost { from Rattle.vector.specs.Sizes use RangesSized };

use crate::ranges::{Ranges, lowest};
use machine::Scale;
use mid::{Addr, Index, Reg};

/// The longest items whose words go to lanes one by one.
const MAX_SPACED: u64 = 64;

impl Ranges {
    /// Whether each range steps by a word at most, as lanes do, or with `spaced` by a few whole
    /// words.
    pub fn fit_lanes(&self, spaced: bool) -> bool
        requires { RangesSized self.now }
    {
        for k in 0..self.len {
            let stride = self.all[k].stride;
            if stride > 8 && (!spaced || stride % 8 != 0 || stride > MAX_SPACED) {
                return false;
            }
        }
        true
    }

    /// Whether the row's range steps by a few whole words.
    pub fn is_spaced(&self, row: usize) -> bool
        requires { Tabled self.now × (row < 512) }
        ensures { result ≡ true → Spaced (stride_of self.now row) }
    {
        let stride = self.stride(row);
        if stride <= 8 || stride > MAX_SPACED {
            return false;
        }
        stride % 8 == 0
    }

    /// Where the row's lowest access of `turns` turns lies, once the range has moved by `count`
    /// words.
    pub fn address_by_words(
        &self,
        row: usize,
        disp: i32,
        count: Reg,
        turns: u32,
        way: u64,
    ) -> Option<Addr>
        requires {
            Tabled self.now
            × (row < 512)
            × (1 ≤ turns)
            × (turns ≤ 1024)
            × (stride_of self.now row % 8 ≡ 0)
        }
        ensures {
            (found : Addr)
            → result ≡ Option.some found
            → Scaled (stride_of self.now row / 8) self.now turns way count row disp found
        }
    {
        let (reg, scale) = (count, Scale::X8);
        let index = Index::Scaled { reg, scale };
        lowest(&self.all[self.of[row]], index, disp, turns, way)
    }
}
