// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The free registers, the reloads that they hold, and those that are reserved.

ghost { from Rattle.register_alloc.specs.Ranges use InBlock, Stepped };
ghost { from Rattle.register_alloc.specs.TheConstants use order-POINTS as POINTS };

use crate::occupancy::Occupancy;
use crate::rewrite::{RewriteCx, usable};
use crate::vregs::{Assignment, Kind, VReg};
use crate::{occupancy, vregs};
use ids::Class;
use low_func::target::Machine;
use wide_low::Loc;

/// A register that is reserved at one instruction may spill a value whose reload fails at another.
/// After this many rounds, registers are reserved for the whole function.
const LOCAL_ROUNDS: u32 = 6;

fn highest(set: u64) -> u64 {
    if set == 0 {
        0
    } else {
        1 << (63 - u64::leading_zeros(set))
    }
}

/// Returns the registers that it reserved: one of each class that some instruction has already,
/// and that is not among those of earlier rounds.
pub fn spread(
    round: u32,
    points: u32,
    earlier: u64,
    reserved: &mut [u64],
    fixed: &mut Occupancy,
) -> u64
    requires { (points ≤ POINTS) × (length reserved.old ≡ POINTS) }
    ensures { length reserved.new ≡ POINTS }
{
    if round < LOCAL_ROUNDS {
        return 0;
    }
    let mut asked = 0;
    for point in 0..points {
        asked |= reserved[point as usize] & !earlier;
    }
    let words = highest(asked & occupancy::bits(Class::Int));
    let set = words | highest(asked & occupancy::bits(Class::Float));
    for index in 0..points / 2 {
        let (read, end) = (2 * index, 2 * index + 2);
        let open = set & !fixed.within(read, end);
        reserved[read as usize] |= open;
        reserved[read as usize + 1] |= open;
        fixed.mark(read, end, open);
    }
    set
}

impl<'a, M: Machine<Op = Op, Cond = Cond>, Op: Copy, Cond: Copy> RewriteCx<'a, M, Op, Cond> {
    /// The registers that neither the input, a bundle nor a cluster uses at the point, plus those
    /// that `reserve` has set aside for reloads there.
    pub(super) fn free_at(&self, point: u32) -> u64
        requires { InBlock self.now × (point < POINTS) }
    {
        !self.taken.at(point) | self.reserved[point as usize]
    }

    pub(super) fn cached_in(&self, b: VReg) -> u64 {
        let mut set = 0;
        let mut rest = self.cache.regs;
        while rest != 0 {
            let bit = u64::trailing_zeros(rest);
            rest &= rest - 1;
            if bit < 64 && self.cache.holds[bit as usize].id == b.id {
                set |= 1 << bit;
            }
        }
        set
    }

    pub(super) fn cache(&mut self, b: VReg, bit: u32)
        requires { InBlock self.old × (bit < 64) }
        ensures { Stepped self.old self.new }
    {
        self.cache.regs |= 1 << bit;
        self.cache.holds[bit as usize] = b;
    }

    /// Records that the bundle has a new value, which is at `at`.
    pub(super) fn note_write(&mut self, b: VReg, at: Loc)
        requires { InBlock self.old × (b.id < self.old.vregs.now.count) }
        ensures { Stepped self.old self.new }
    {
        if let Assignment::Slot { .. } = self.vregs.assigned[b.id as usize] {
            self.cache.regs &= !self.cached_in(b);
            if let Kind::Physical { bit } = self.vregs.kind_of(at) {
                self.cache(b, bit);
            }
        }
    }

    /// Fails the round, and reserves one more register for the current instruction if one is open.
    /// A caller-saved register needs no save, and assignment tries the highest last.
    fn reserve(&mut self, class: Class)
        requires { InBlock self.old × (self.old.point + 2 ≤ POINTS) }
        ensures { Stepped self.old self.new }
    {
        self.failed = true;
        let fixed = self.fixed.within(self.point, self.point + 2);
        let open = self.vregs.file(class) & !self.vregs.files.kept & !fixed;
        if open != 0 {
            let set = 1 << (63 - u64::leading_zeros(open));
            self.reserved[self.point as usize] |= set;
            self.reserved[self.point as usize + 1] |= set;
            self.fixed.mark(self.point, self.point + 2, set);
        }
    }

    /// The registers an operand can use. If none is free the round fails, and any register of the
    /// class will do.
    fn free_or_reserve(&mut self, class: Class, reads: bool, writes: bool) -> u64
        requires { InBlock self.old × (self.old.point + 2 ≤ POINTS) }
        ensures { Stepped self.old self.new × (0 < result) × (result < 2 ^ 64) }
    {
        let set = usable(
            self.vregs.file(class),
            reads,
            writes,
            self.free_in,
            self.free_out,
        );
        if set != 0 {
            return set;
        }
        self.reserve(class);
        occupancy::bits(class)
    }

    /// A temporary register, which leaves the cache.
    pub(super) fn temporary(&mut self, class: Class, reads: bool, writes: bool) -> u32
        requires { InBlock self.old × (self.old.point + 2 ≤ POINTS) }
        ensures { Stepped self.old self.new × (result < 64) }
    {
        let set = self.free_or_reserve(class, reads, writes);
        let uncached = set & !self.cache.regs;
        let bit = u64::trailing_zeros(if uncached != 0 { uncached } else { set });
        self.cache.regs &= !(1 << bit);
        bit
    }

    /// The slot after the last one, which holds nothing.
    pub(super) fn junk_slot(&mut self, class: Class) -> Loc
        requires { InBlock self.old }
        ensures { Stepped self.old self.new }
    {
        self.uses_junk_slot = true;
        match class {
            Class::Int => vregs::location(class, self.slots.gprs),
            Class::Float | Class::Low | Class::High => vregs::location(class, self.slots.xmms),
        }
    }
}
