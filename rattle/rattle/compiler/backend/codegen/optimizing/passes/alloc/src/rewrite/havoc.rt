// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places that a havoc names after allocation.

ghost { from Rattle.register_alloc.specs.Ranges use InBlock, Stepped };

use crate::rewrite::{RewriteCx, shifts, usable};
use crate::vregs;
use crate::vregs::{Kind, VReg};
use low_func::build;
use low_func::target::Machine;
use wide_low::{Inst, Loc};

impl<'a, M: Machine<Op = Op, Cond = Cond>, Op: Copy, Cond: Copy> RewriteCx<'a, M, Op, Cond> {
    /// Where a havoc writes: its own place, or for a dead one a place that holds nothing, a free
    /// register if there is one.
    fn havoc_place(&mut self, vreg: VReg, dead: bool) -> Loc
        requires { InBlock self.old × (vreg.id < self.old.vregs.now.count) }
        ensures { Stepped self.old self.new }
    {
        if !dead {
            return self.assigned(vreg);
        }
        let class = self.vregs.class(vreg);
        let spare = usable(
            self.vregs.file(class),
            false,
            true,
            self.free_in,
            self.free_out,
        ) & !self.cache.regs;
        if spare != 0 {
            return vregs::register(u64::trailing_zeros(spare));
        }
        self.junk_slot(class)
    }

    /// The check pairs havocs, so a dead one stays.
    pub(super) fn rewrite_havoc(&mut self, before: Loc, dead: bool)
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        let mut dst = before;
        if let Kind::Virtual { vreg } = self.vregs.bundle_of(before) {
            dst = self.havoc_place(vreg, dead);
            self.cache.regs &= !self.cached_in(vreg);
        }
        build::push(self.out, Inst::Havoc { dst });
        match self.vregs.bundle_of(before) {
            Kind::Virtual { vreg } if !dead => shifts::write_through(self, vreg),
            _ => {}
        }
    }
}
