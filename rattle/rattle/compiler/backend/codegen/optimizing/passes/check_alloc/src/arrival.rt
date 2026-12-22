// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The start of a call. A virtual register holds any value there, so it may as well hold what one
//! equation asks of it. Every other location holds the same in both functions.

ghost { from Rattle.alloc_theory.specs.Allocated use Met };
ghost { from Rattle.check_alloc.specs.Walked use Arrives, Chose, Ready as Ready_, side_of };
ghost { from Rattle.equation_func.specs.Views use EntriesOk, LimitsFit, SideFit, StateFit };

use equation::{Equation, Val};
use equation_func::equations::Entries;
use equation_func::locs;
use equation_func::state::{Side, State};
use ids::Label;
use low_func::target::Machine;
use wide_low::Loc;

/// In this file alone, a `Val::Entry` among the values of `before` names a location after
/// allocation.
fn choose<M: Machine>(before: &mut Side, x: Loc, val: Val)
    requires { SideFit before.old × LimitsFit before.old.limits }
    ensures { Chose M-Machine.target before.old before.new }
{
    if locs::is_virtual(x, M::first_virtual()) && before.limits.within(x) {
        before.values.set(x, val);
    }
}

fn is_met(st: &State, e: Equation) -> bool
    requires { SideFit st.now.before }
    ensures { result ≡ true → Met (side_of st.now.before) e }
{
    match e {
        Equation::Same {
            before: x,
            after: l,
        } => {
            st.before.limits.within(x)
                && st.after.limits.within(l)
                && locs::is_vector(x) == locs::is_vector(l)
                && match st.before.values.get(x) {
                    Val::Entry { loc } => locs::same(loc, l),
                    Val::Local { .. } | Val::Const { .. } => false,
                }
        }
        Equation::BeforeIs { before: x, value } => {
            st.before.limits.within(x)
                && match st.before.values.get(x) {
                    Val::Const { value: chosen } => chosen == value,
                    Val::Entry { .. } | Val::Local { .. } => false,
                }
        }
        Equation::AfterIs { .. } => false,
    }
}

/// Whether the equations of block 0 can hold where the call starts. It has to have one run.
pub fn holds<M: Machine>(st: &mut State, entries: &Entries) -> bool
    requires { Ready_ st.old × EntriesOk entries.now 1 }
    ensures state_ok { StateFit st.new }
    ensures arrives { result ≡ true → Arrives M-Machine.target entries.now }
{
    let also = entries.also[0];
    if also.len > 0 {
        return false;
    }
    st.start(Label { id: 0 });
    let run = entries.of[0];
    for k in 0..run.len {
        match entries.rows[(run.first + k) as usize] {
            Equation::Same {
                before: x,
                after: l,
            } => choose::<M>(&mut st.before, x, Val::Entry { loc: l }),
            Equation::BeforeIs { before: x, value } => {
                choose::<M>(&mut st.before, x, Val::Const { value })
            }
            Equation::AfterIs { .. } => {}
        }
    }
    let mut met = !st.before.values.full;
    for k in 0..run.len {
        met &= is_met(st, entries.rows[(run.first + k) as usize]);
    }
    met
}
