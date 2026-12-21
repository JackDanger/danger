// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one source of fresh tables.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid.specs.Grown use Sized as MidSized };
ghost { use Rattle.o3_emit.specs.Ready as Emit };
ghost { use Rattle.o3_passes.specs.Ready as Passes };
ghost { from Rattle.o3_pipeline.specs.Ready use Ready as Ready_ };
ghost { from Rattle.register_alloc.specs.Ranges use ScratchSized as AllocatorSized };
ghost { from Rattle.simplify.specs.Bounds.Lent use SavedSized, ScratchSized as SimplifySized };
ghost { from Rattle.wide_low.specs.Grown use Sized as LowSized };
ghost { from Rattle.x64_select.specs.Shorter use ShorterSized };
ghost { from Rattle.x64_select.specs.Steps use ScratchSized as SelectSized };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as element_at };

use o3::Tables;
use o3_passes::counts::Trained;
use o3_passes::{Back, Middle};
use refusal::Outcome;
use simplify::skipped;

/// The size of each table. No proof checks that the list is whole.
fn sizes() -> [usize; 17] {
    let function = size_of::<mid::Func>();
    let low = size_of::<wide_x64_low::Func>();
    [
        function,
        function,
        size_of::<ids::Signatures>(),
        size_of::<equation_func::Tables>(),
        size_of::<simplify::Saved>(),
        size_of::<simplify::Scratch>(),
        low,
        low,
        low,
        size_of::<x64_select::Scratch>(),
        size_of::<x64_double::Tables>(),
        size_of::<register_alloc::Scratch>(),
        size_of::<x64_layout::apart::Scratch>(),
        size_of::<x64_layout::base::Scratch>(),
        size_of::<tails::Scratch<x64::Cond>>(),
        size_of::<x64_select::shorter::Scratch>(),
        size_of::<o3_emit::Tables>(),
    ]
}

/// The addresses that `tables` takes.
pub fn bytes() -> usize {
    let mut sum: usize = 0;
    for size in sizes() {
        sum = sum.saturating_add(size);
    }
    sum
}

/// `None` if the system has no room for them.
pub fn tables() -> Option<Tables>
    ensures { IfSome result Ready_ }
{
    if !has_addresses() {
        return None;
    }
    let passes = o3_passes::Tables {
        function: leak_first(zeroed_mid_func())?,
        signatures: leak_first(zeroed_ids_signatures())?,
        equations: leak_first(zeroed_equation_func_tables())?,
        middle: middle()?,
        back: back()?,
    };
    let emitter = leak_first(zeroed_o3_emit_tables())?;
    Some(Tables {
        passes,
        emitter,
        refused_plan: false,
    })
}

fn middle() -> Option<Middle>
    ensures { IfSome result Passes.MiddleReady }
{
    Some(Middle {
        spare: leak_first(zeroed_mid_func())?,
        saved: leak_first(zeroed_simplify_saved())?,
        simplify: leak_first(zeroed_simplify_scratch())?,
        skipped: skipped::NONE,
        refused_simplified: None,
        is_scalar: false,
        last: Outcome::Ok,
    })
}

fn back() -> Option<Back>
    ensures { IfSome result Passes.BackReady }
{
    Some(Back {
        selected: leak_first(zeroed_wide_x64_low_func())?,
        spare: leak_first(zeroed_wide_x64_low_func())?,
        allocated: leak_first(zeroed_wide_x64_low_func())?,
        trained: Trained::none(),
        select: leak_first(zeroed_x64_select_scratch())?,
        double: leak_first(zeroed_x64_double_tables())?,
        allocator: leak_first(zeroed_register_alloc_scratch())?,
        apart: leak_first(zeroed_x64_layout_apart_scratch())?,
        base: leak_first(zeroed_x64_layout_base_scratch())?,
        tails: leak_first(zeroed_tails_scratch())?,
        shorter: leak_first(zeroed_x64_select_shorter_scratch())?,
        last: Outcome::Ok,
        refused_pairs: false,
    })
}

/// The heap keeps a freed block up to this size, and clears it for the table that takes it next.
const MAX_CLEARED: usize = 4 << 20;

/// Whether the system gives every large table its addresses. A page costs no memory until it is written.
/// Each table is a block of its own, since a machine may refuse one that is larger than its memory.
fn has_addresses() -> bool {
    let mut held = Vec::new();
    for size in sizes() {
        let mut part = Vec::<u8>::new();
        if size > MAX_CLEARED && part.try_reserve_exact(size).is_err() {
            return false;
        }
        held.push(part);
    }
    true
}

fn leak_first<T: Drop + 'static>(all: Vec<T>) -> Option<&'static mut T>
    ensures { IfSome result λ it. element_at all 0 ≡ Some it.old }
{
    all.leak().first_mut()
}

// Zeros are a valid value of every field of a table.

#[total]
fn zeroed_mid_func() -> Vec<mid::Func>
    ensures { IfSome (element_at result 0) MidSized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_wide_x64_low_func() -> Vec<wide_x64_low::Func>
    ensures { IfSome (element_at result 0) LowSized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_ids_signatures() -> Vec<ids::Signatures> {
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_equation_func_tables() -> Vec<equation_func::Tables>
    ensures { IfSome (element_at result 0) λ it. StateOk it.state }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_simplify_saved() -> Vec<simplify::Saved>
    ensures { IfSome (element_at result 0) SavedSized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_simplify_scratch() -> Vec<simplify::Scratch>
    ensures { IfSome (element_at result 0) SimplifySized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_x64_select_scratch() -> Vec<x64_select::Scratch>
    ensures { IfSome (element_at result 0) SelectSized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_x64_double_tables() -> Vec<x64_double::Tables> {
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_register_alloc_scratch() -> Vec<register_alloc::Scratch>
    ensures { IfSome (element_at result 0) AllocatorSized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_x64_layout_apart_scratch() -> Vec<x64_layout::apart::Scratch> {
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_x64_layout_base_scratch() -> Vec<x64_layout::base::Scratch> {
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_tails_scratch() -> Vec<tails::Scratch<x64::Cond>> {
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_x64_select_shorter_scratch() -> Vec<x64_select::shorter::Scratch>
    ensures { IfSome (element_at result 0) ShorterSized }
{
    unsafe { Vec::one_zeroed() }
}

#[total]
fn zeroed_o3_emit_tables() -> Vec<o3_emit::Tables>
    ensures { IfSome (element_at result 0) Emit.Ready }
{
    unsafe { Vec::one_zeroed() }
}
