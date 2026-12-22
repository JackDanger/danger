// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instruction selection and register allocation.

ghost { from Rattle.equation_func.specs.Views use StateOk };
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.o3_passes.specs.Internal use IsAllocatedFrom, IsSelectedFrom };
ghost { from Rattle.o3_passes.specs.Ready use BackReady };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_x64_low.specs.Low use graph as low };
ghost { from RattleLemmas.Results use IsOk };

use crate::counts;
use crate::middle::ITSELF;
use crate::options::Options;
use crate::pass::{Pass, check};
use crate::tables::{Back, first};
use equation_func::Tables as Equations;
use ids::Signatures;
use machine::Reg;
use mid::{Func, Inst, LaneOp};
use mid_func::lanes::shows_vector;
use refusal::Outcome;
use x64_double::cost;
use x64_layout::apart;
use x64_machine::X64;

/// `r14` finds the thread's locals, and `r15` is its stack's limit.
const RESERVED_REGISTERS: u64 = 0xC000;

/// How many more operations on single floats than twice those on lanes make a function scalar.
const SCALAR_MARGIN: usize = 16;

/// Leaves the result in `back.selected`.
pub fn select(
    function: &Func,
    signatures: &Signatures,
    options: Options,
    back: &mut Back,
) -> Result<(), Pass>
    requires ready { BackReady back.old }
    requires counted { function.now.ninsts ≤ INSTS }
    ensures ready { BackReady back.new }
    ensures selected {
        IsOk result → IsSelectedFrom signatures.now (graph function.now) (low back.new.selected.old)
    }
{
    hooks::mid(function);
    select_once(true, function, signatures, options, back)?;

    // A lone 256-bit broadcast or test of bytes would make the function move and spill every float
    // as 32 bytes.
    if cost::only_spreads(back.selected) || cost::signs_alone(back.selected) {
        return select_once(false, function, signatures, options, back);
    }
    Ok(())
}

fn select_once(
    broadcasts: bool,
    function: &Func,
    signatures: &Signatures,
    options: Options,
    back: &mut Back,
) -> Result<(), Pass>
    requires ready { BackReady back.old }
    requires counted { function.now.ninsts ≤ INSTS }
    ensures ready { BackReady back.new }
    ensures selected {
        IsOk result → IsSelectedFrom signatures.now (graph function.now) (low back.new.selected.old)
    }
{
    let outcome = x64_select::select(
        broadcasts,
        function,
        ITSELF,
        signatures,
        back.selected,
        back.select,
    );
    back.last = outcome;
    back.refused_pairs = false;
    check(Pass::Select, outcome)?;
    if !options.doubles || is_mostly_scalar(function, back.selected) {
        return Ok(());
    }

    // If its check fails, the function stays as it was.
    let paired = x64_double::double(back.selected, back.spare, signatures, back.double);
    back.refused_pairs = matches!(paired, Outcome::Refused { .. });
    Ok(())
}

/// Whether the function computes mostly on single floats, and calls on a way that doesn't trap.
fn is_mostly_scalar(function: &Func, selected: &wide_x64_low::Func) -> bool
    requires { (function.now.ninsts ≤ INSTS) × Sized selected.now }
{
    let (mut on_floats, mut on_lanes) = (0usize, 0usize);
    for instruction in first(&function.insts, function.ninsts) {
        match instruction {
            Inst::FloatBin { .. }
            | Inst::Lanes {
                op: LaneOp::Lowest { .. },
                ..
            } => on_floats += 1,
            line if shows_vector(line) => on_lanes += 1,
            _ => {}
        }
    }
    on_floats > 2 * on_lanes + SCALAR_MARGIN
        && cost::calls_and_goes_on(selected)
        && !cost::leans_on_lanes(selected)
}

fn bit_of(base: Option<Reg>) -> u64 {
    match base {
        Some(reg) => 1 << (reg.n % 32),
        None => 0,
    }
}

/// Takes `back.selected` to `back.allocated`.
pub fn allocate<level l>(
    signatures: &Signatures,
    options: Options,
    back: &mut Back,
    equations: &mut Equations,
) -> Result<(), Pass>
where
    l >= 1,
    logic l
    requires { BackReady back.old × StateOk equations.old.state }
    ensures ready { BackReady back.new × StateOk equations.new.state }
    ensures allocated {
        IsOk result
        → IsAllocatedFrom signatures.now (low back.old.selected.old) (low back.new.allocated.old)
    }
{
    hooks::selected(&*back.selected);
    let base = match x64_layout::base::wanted(back.selected) {
        Some(reg) if x64_layout::base::uses_frame(back.selected) => Some(reg),
        _ => None,
    };
    let base_bit = bit_of(base);
    let choices = register_alloc::Choices {
        splits: options.splits_live_ranges,
        spared: RESERVED_REGISTERS | base_bit,
        base: base_bit,
    };
    let counts = counts::of_selected(back);
    let outcome = register_alloc::allocate::<X64>(
        back.selected,
        signatures,
        choices,
        &counts,
        back.spare,
        back.allocated,
        back.allocator,
    );
    back.last = outcome;
    check(Pass::Allocate, outcome)?;

    apart::by_use(back.allocated, back.apart);
    apart::spread(back.allocated, signatures, back.apart);
    let saves = x64_layout::saves::raise(back.allocated, signatures);
    x64_layout::base::plant(back.allocated, signatures, base, back.base);
    saves.gather(back.allocated);
    let sharing = share::Options {
        shares: options.shares_tails,
        falls_back: true,
        base,
    };
    let checked = share::share_and_check::<X64>(
        sharing,
        signatures,
        back.selected,
        back.allocated,
        back.spare,
        back.tails,
        equations,
    );
    back.last = checked;
    check(Pass::CheckAllocation, checked)?;

    x64_select::shorter::shorten(back.allocated, back.shorter);
    Ok(())
}
