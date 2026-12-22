// This file was initially derived from the files
// `js/src/jit/BacktrackingAllocator.h` and
// `js/src/jit/BacktrackingAllocator.cpp` in Mozilla Firefox, and was
// originally licensed under the Mozilla Public License 2.0. We
// subsequently relicensed it to Apache-2.0 WITH LLVM-exception (see
// https://github.com/bytecodealliance/regalloc2/issues/7).
//
// Since the initial port, the design has been substantially evolved
// and optimized.
// Modified by Anthropic, 2026-12-14

//! Slots in the frame. Lives with a call between them may share one.

ghost {
  from Rattle.flat.specs.Internal.Writing.Scan use
    AddsSlot, Grows, HasRoom, IsVacated, Keeps, MovesIn, Plan, Scans, registers, slots
};
ghost { from native.List use get_or };

use crate::allocate::Allocator;
use crate::sweep::Sweeper;
use flat_ir::*;
use limits::MAX_SLOTS_TRIED;

/// The latest life in a slot. The others there end no later.
#[derive(Clone, Copy)]
pub struct Tenant {
    life: u32,
    end: u32,
    is_float: bool,
}

pub const NO_TENANT: Tenant = Tenant {
    life: NONE,
    end: NONE,
    is_float: false,
};

impl Allocator {
    /// The position of the latest call so far, or zero.
    #[inline(always)]
    #[total]
    pub(super) fn last_call(&self) -> u32
        ensures { result ≡ (get_or self.now.calls self.now.calls_left (0, 0)).0 }
    {
        self.calls.item_if_any(self.calls_left, (0, 0)).0
    }

    /// It may be that of lives which ended before `call`.
    #[total]
    pub(super) fn give_slot(
        &mut self,
        s: &mut Sweeper,
        index: u32,
        is_float: bool,
        end: u32,
        call: u32,
    )
        requires { (index < length s.old.lives) × HasRoom self.old 16 }
        ensures keeps { Keeps s.old s.new }
        ensures grows { Grows self.old self.new 16 }
        ensures registers { registers s.new ≡ registers s.old }
        ensures gives {
            (plan : Plan) (placed : List ℕ) (now : ℕ)
            → MovesIn plan index is_float end call
            → Scans plan placed now s.old self.old
            → Scans plan placed now s.new self.new × ¬ (slots s.new index ≡ 0xffffffff)
        }
    {
        if s.lives.item(index).slot != NONE {
            return;
        }
        let tenant = Tenant {
            life: index,
            end,
            is_float,
        };
        let word = self.vacant(is_float, end, call);
        if word != NONE {
            s.lives.item_mut(index).slot = word << 3;
            self.tenants.put(word, tenant);
            self.next_tenant = word;
            return;
        }
        s.lives.item_mut(index).slot = self.frame_size;
        self.add_slot(tenant);
    }

    #[inline(always)]
    #[total]
    fn add_slot(&mut self, tenant: Tenant)
        requires { HasRoom self.old 16 }
        ensures { AddsSlot self.old self.new tenant }
    {
        self.tenants.push(tenant);
        self.next_tenant = self.next_tenant.wrapping_add(MAX_SLOTS_TRIED);
        if tenant.is_float {
            self.tenants.push(NO_TENANT);
            self.frame_size += 16;
        } else {
            self.frame_size += 8;
        }
    }

    /// The word at which a slot starts whose lives ended before the call, or `NONE`.
    #[total]
    fn vacant(&self, is_float: bool, end: u32, call: u32) -> u32
        ensures { (result ≡ 0xffffffff) ⊎ IsVacated self.now.tenants result is_float end call }
    {
        let count = self.tenants.len();
        if call == 0 || count == 0 {
            return NONE;
        }
        let mut word = self.next_tenant % count;
        for _ in 0..count.min(MAX_SLOTS_TRIED) {
            let it = self.tenants.item(word);
            if it.end < call && it.is_float == is_float && it.end <= end {
                return word;
            }
            word = if word + 1 == count { 0 } else { word + 1 };
        }
        NONE
    }
}
