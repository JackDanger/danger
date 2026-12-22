// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every choice of what to specialize and inline. None can change what a program does.

ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsInside };
ghost { from Rattle.specializer.types use code-Op as Kind };

pub mod exposed;
pub mod fuel;
pub mod inlining;
pub mod ledger;
pub mod survey;
pub mod tags;
pub mod vectors;

use crate::code::{Code, Instruction, Op, Store};
use crate::graph::{Plan, Template};
use crate::library::Hint;
use crate::table::NONE;
use crate::terms::SCALAR_COUNT;
use mir::{Intrinsic, Rvalue, Statement};

/// A short function often calls much generic code, so each counts as this many instructions longer.
const HEAD_START: u32 = 64;

/// Each call in a function's own code may add this much by inlining, whatever came before it.
pub(crate) const ROOM_PER_CALL: u32 = 64;

/// A larger function isn't considered for inlining, even if it is marked `inline(always)`.
const INSISTENT_SIZE: u32 = 256;

const MOST_SAVED: u32 = 64;

/// What goes with a call, so that a callee may be larger by as much.
#[derive(Clone, Copy)]
pub struct Savings {
    pub argument: u32,
    /// For a result that isn't a scalar and that several returns give, since the caller often tests which.
    pub choice: u32,
}

/// Where a call stands.
#[derive(Clone, Copy)]
pub(crate) struct Site {
    pub is_in_loop: bool,
    /// As `helps` says of the caller.
    pub helps: bool,
}

/// Sizes are in statements.
#[derive(Clone, Copy)]
pub struct Policy {
    /// For each instruction of a function that isn't generic, how many it may have specialized.
    pub fuel: u32,
    /// A larger function isn't considered for inlining.
    pub candidate_size: u32,
    /// The same for one that is marked `inline`.
    pub marked_candidate_size: u32,
    /// The same for one that isn't generic either.
    pub plain_candidate_size: u32,
    /// The largest function that is inlined anywhere.
    pub tiny_size: u32,
    /// The largest that is inlined in a loop.
    pub loop_size: u32,
    /// The same for one that is favored.
    pub favored_size: u32,
    /// The largest favored one that is inlined outside loops.
    pub outside_size: u32,
    /// A caller with no loop, up to this size, is likely to be called in one.
    pub helper_size: u32,
    /// It takes a callee that leaves no call, up to this size.
    pub helped_size: u32,
    pub savings: Savings,
    /// The most for a plain function with a loop, beside which a call costs little.
    pub looping_size: u32,
    /// How much inlining may add to one function, apart from tiny ones, before each call has only its
    /// own room.
    pub inlining_room: u32,
    /// Whether a function also buys the callees that it exposes.
    pub buys_exposed: bool,
}

impl Policy {
    #[never_panics]
    pub fn new(fuel: u32) -> Policy {
        Policy {
            fuel,
            candidate_size: 80,
            marked_candidate_size: 128,
            plain_candidate_size: 48,
            tiny_size: 12,
            loop_size: 20,
            favored_size: 192,
            outside_size: 16,
            helper_size: 80,
            helped_size: 64,
            savings: Savings {
                argument: 3,
                choice: 12,
            },
            looping_size: 16,
            inlining_room: 500,
            buys_exposed: false,
        }
    }

    #[never_panics]
    pub fn with_exposed(fuel: u32) -> Policy {
        Policy {
            buys_exposed: true,
            ..Policy::new(fuel)
        }
    }

    #[never_panics]
    pub(crate) fn allowance(self, own_price: u32) -> u32 {
        own_price
            .saturating_add(HEAD_START)
            .saturating_mul(self.fuel)
            .saturating_sub(own_price)
    }

    /// What a function that gets all that it reaches may have besides, in first copies of generic
    /// functions. So a short one can call a large library that is generic throughout.
    #[never_panics]
    pub(crate) fn first_copies(self) -> u32 {
        self.fuel.saturating_mul(self.fuel) / 4
    }

    /// A caller's thread finishes its small callees, and theirs. A plain function rarely shrinks,
    /// so it has to be small already.
    #[never_panics]
    pub(crate) fn is_small(self, code: &Code, hint: Hint, is_generic: bool) -> bool {
        let largest = if hint == Hint::Always {
            INSISTENT_SIZE
        } else if hint == Hint::Inline {
            self.marked_candidate_size
        } else if is_generic {
            self.candidate_size
        } else {
            self.plain_candidate_size
        };
        hint != Hint::Never && code.size <= largest
    }

    #[never_panics]
    pub(crate) fn helps(self, code: &Code) -> bool {
        !code.has_loop && code.size <= self.helper_size
    }

    #[never_panics]
    fn saved_by(self, callee: &Code) -> u32 {
        let mut saved = callee.parameter_count.saturating_mul(self.savings.argument);
        if callee.result >= SCALAR_COUNT && callee.returns_early {
            saved = saved.saturating_add(self.savings.choice);
        }
        saved.min(MOST_SAVED)
    }

    #[never_panics]
    pub(crate) fn largest_inlined(
        self,
        it: Template,
        plan: Plan,
        callee: &Code,
        site: Site,
    ) -> u32 {
        if it.hint == Hint::Always {
            return self.favored_size;
        }
        let largest = self.largest_at(it.hint, plan, callee, site);
        if callee.has_loop && !it.is_copied && it.hint != Hint::Inline {
            largest.min(self.looping_size)
        } else {
            largest
        }
    }

    /// A function is favored if it is marked `inline`, or if inlining it and its callees leaves no
    /// call. Then an iterator that it borrows can live in registers, under any number of adapters.
    ///
    /// A member of a cycle is often needed on its own as well, so a mark alone doesn't copy more of it.
    #[never_panics]
    fn largest_at(self, hint: Hint, plan: Plan, callee: &Code, site: Site) -> u32 {
        let is_favored = hint == Hint::Inline || plan.whole_cost <= self.favored_size;
        let in_loop = if is_favored {
            self.favored_size
        } else {
            self.loop_size
        };
        if plan.cycle != NONE {
            return if site.is_in_loop {
                in_loop
            } else {
                self.tiny_size
            };
        }

        let mut largest = if site.is_in_loop {
            in_loop
        } else if is_favored {
            self.outside_size
        } else {
            self.tiny_size
        };
        if site.helps && plan.whole_cost <= self.helped_size {
            largest = largest.max(self.helped_size);
        }
        largest.saturating_add(self.saved_by(callee))
    }
}

/// Whether it starts with a switch on the variant that its first parameter points to.
#[never_panics]
pub(crate) fn asks_variant(store: &Store<'_>, code: &Code) -> bool
    requires { IsInside code.now.instructions store.now.instructions }
{
    let (rows, first) = (code.instructions, code.parameter_count);
    // A body of one row has no switch.
    if first == 0 || first as u64 + 2 > rows.len as u64 {
        return false;
    }
    let test = store.instructions.later(rows.start, first);
    test.op == Op::VariantAt
        && test.a == 0
        && store.instructions.later(rows.start, first + 1).op == Op::Switch
}

/// A caller may know the variant, so such a function is finished as if it were marked.
#[never_panics]
pub(crate) fn sized_as(store: &Store<'_>, code: &Code, hint: Hint) -> Hint
    requires { IsInside code.now.instructions store.now.instructions }
{
    if hint == Hint::Unmarked && asks_variant(store, code) {
        Hint::Inline
    } else {
        hint
    }
}

/// The member of a cycle with the most is the least likely to be inlined. One with a loop also gains
/// the most from inlining others.
#[never_panics]
pub(crate) fn bulk(template: Template) -> u64 {
    let weight = if matches!(template.hint, Hint::Inline | Hint::Always) {
        1
    } else {
        4
    };
    (template.has_loop as u64) << 32 | template.price.saturating_mul(weight) as u64
}

/// `flat` sees through a `black_box`, so the function that has one stays a call, which hides the value.
#[never_panics]
pub(crate) fn is_black_box(store: &Store<'_>, it: Instruction) -> bool
    requires { it.op ≡ Kind.Other → it.c < length store.now.others }
{
    if let Op::Other = it.op
        && let Some(Statement::Assign(_, value)) = store.others[it.c as usize]
            .statement
            .clone()
            .next()
    {
        return matches!(value, Rvalue::Intrinsic(Intrinsic::BlackBox(_), _));
    }
    false
}

/// This many of a switch's keys, or of an instruction's operands, count as an instruction.
pub(crate) const LISTED_PER_INSTRUCTION: u32 = 8;

/// What one copy of a function costs.
#[never_panics]
pub(crate) fn price(code: &Code, listed: u32) -> u32 {
    code.instructions
        .len
        .saturating_add(code.terms.len)
        .saturating_add(listed / LISTED_PER_INSTRUCTION)
        .max(1)
}
