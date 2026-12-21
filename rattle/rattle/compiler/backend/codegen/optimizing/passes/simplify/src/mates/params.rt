// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words that the caller hands in.

ghost { from Rattle.simplify.specs.Kept use Good };

use crate::mates::kinds::is_float;
use crate::mates::moves::UNKNOWN;
use crate::mates::{Built, MAX_BUILT, Source, Tables, Wanted};
use mid::{Func, Reg};

impl Tables {
    pub fn note_params(&mut self, f: &Func)
        requires { Good f.now }
    {
        for k in 0..f.params.len {
            let param = f.results[(f.params.first + k) as usize];
            self.set_source(param, Source::Param);
        }
    }

    /// Plans a copy of two parameters to a new pair, at the entry.
    pub fn build_params(&mut self, f: &Func, x: Reg, y: Reg) {
        let has_room = self.nbuilt < MAX_BUILT && self.has_room();
        let stay = self.stays(x) && self.stays(y) && is_float(f, x) && is_float(f, y);
        if has_room && stay && self.built_of(x, y).is_none() {
            let words = Wanted { low: x, high: y };
            let low = self.new_pair();
            self.push_built(Built {
                words,
                low,
                last: y,
                numbers: UNKNOWN,
            });
            self.set_plain(x);
            self.set_plain(y);
        }
    }
}
