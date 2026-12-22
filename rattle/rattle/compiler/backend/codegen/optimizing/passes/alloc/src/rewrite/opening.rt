// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where a cluster opens it takes its register, and where it is left the slot is made current.

ghost { from Rattle.register_alloc.specs.Ranges use InBlock, Stepped };

use crate::clusters::{CLUSTERS, Cluster};
use crate::rewrite::RewriteCx;
use crate::vregs;
use crate::vregs::Assignment;
use low_func::target::Machine;

impl<'a, M: Machine<Op = Op, Cond = Cond>, Op: Copy, Cond: Copy> RewriteCx<'a, M, Op, Cond> {
    fn open_cluster(&mut self, c: Cluster, bit: u32)
        requires { InBlock self.old × (c.bundle.id < self.old.vregs.now.count) × (bit < 64) }
        ensures { Stepped self.old self.new }
    {
        if self.splitter.holds(c.bundle, self.block) {
            return;
        }
        if c.loads {
            let hits = self.cached_in(c.bundle);
            let mut from = self.home(c.bundle);
            if hits != 0 {
                from = vregs::register(u64::trailing_zeros(hits));
            }
            self.load(self.vregs.constant(c.bundle), vregs::register(bit), from);
            self.cache.regs &= !(1 << bit);
        }
        self.open |= 1 << bit;
        self.holders[bit as usize] = c;
    }

    /// Opens the clusters that start at the current instruction and have a register.
    pub(super) fn open_clusters(&mut self)
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        let mut next = self.next_cluster;
        while next < self.clusters.len && next < CLUSTERS {
            let c = self.clusters.rows[next];
            if c.first > self.point / 2 {
                return;
            }
            next += 1;
            self.next_cluster = next;
            match c.assigned {
                Assignment::Reg { bit } if bit < 64 && c.bundle.id < self.vregs.count => {
                    self.open_cluster(c, bit)
                }
                _ => {}
            }
        }
    }

    /// Runs after this instruction. Stores the register if that was the cluster's last write,
    /// and ends the cluster if that was its last instruction.
    fn leave_cluster(&mut self, bit: u32)
        requires { InBlock self.old × (bit < 64) }
        ensures { Stepped self.old self.new }
    {
        let c = self.holders[bit as usize];
        if c.stores && c.last_write == self.point / 2 && c.bundle.id < self.vregs.count {
            let home = self.home(c.bundle);
            self.push_move(home, vregs::register(bit));
        }
        if c.last <= self.point / 2 {
            self.open &= !(1 << bit);
            self.cache(c.bundle, bit);
        }
    }

    pub(super) fn leave_clusters(&mut self)
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        let mut rest = self.open;
        while rest != 0 {
            let bit = u64::trailing_zeros(rest);
            rest &= rest - 1;
            if bit < 64 {
                self.leave_cluster(bit);
            }
        }
    }
}
