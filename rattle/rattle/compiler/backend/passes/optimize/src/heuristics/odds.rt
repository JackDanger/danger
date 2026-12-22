// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Guesses how likely a call is to be hot, from what is known before the program runs.
//!
//! The unit is an eighth of a doubling. The weights come from counts of calls in many programs.

use super::sites::Site;
use crate::finished::Summary;

const STEPS: u32 = 8;

/// How much growth a call is worth, before what speaks for or against it.
const USUAL: u32 = 138;

/// For each doubling of the caller's own calls.
const CALLER_IS_CALLED: u32 = 5;

const MARKED_INLINE: u32 = 8;

const ARGUMENT: u32 = 2;

/// For each doubling of the program, of which each call is a smaller part.
const PROGRAM_SIZE: u32 = 5;

const RUNS_ONCE: u32 = 31;

/// For each step of the site's rarity.
const RARITY: u32 = 3;

const LATE: u32 = 6;

const CALLEE_CALLS: u32 = 12;

/// For each level of the callee's loops, which take the time that the call doesn't.
const CALLEE_LOOP: u32 = 4;

/// For a call that the first run left.
const LEFT: u32 = 15;

/// Greater numbers tell no more.
const MOST_COUNTED: u32 = 4096;

const MOST_RARITY: u32 = 16;

const MOST_LOOPS: u32 = 2;

const MOST_DOUBLINGS: u32 = 24;

const FUNCTIONS_PER_UNIT: u32 = 8;

/// What the plan and the callee add to a site.
#[derive(Clone, Copy)]
pub struct Setting {
    pub functions: u32,
    pub calls_of_caller: u32,
    pub callee: Summary,
    pub callee_calls: bool,
    /// The caller is optimized for the second time.
    pub is_again: bool,
}

/// The most that inlining the call may add, in this unit. Higher is more likely hot.
pub fn worth(site: &Site, setting: Setting) -> u32 {
    let for_it = USUAL
        + CALLER_IS_CALLED * doublings(setting.calls_of_caller)
        + only_if(setting.callee.hint.is_inline, MARKED_INLINE)
        + ARGUMENT * site.arguments().min(MOST_COUNTED);
    let against = PROGRAM_SIZE * doublings(setting.functions / FUNCTIONS_PER_UNIT)
        + only_if(site.runs_once, RUNS_ONCE)
        + RARITY * site.rarity.min(MOST_RARITY)
        + only_if(site.is_late, LATE)
        + only_if(setting.callee_calls, CALLEE_CALLS)
        + only_if(setting.is_again, LEFT)
        + CALLEE_LOOP * setting.callee.loop_depth.min(MOST_LOOPS);
    for_it.saturating_sub(against)
}

/// The most statements that so many steps stand for. Between two doublings it rises evenly.
pub fn statements(worth: u32) -> u32 {
    let (doublings, rest) = ((worth / STEPS).min(MOST_DOUBLINGS), worth % STEPS);
    ((STEPS + rest) << doublings) / STEPS
}

/// Those from one up to `count + 1`.
fn doublings(count: u32) -> u32
    ensures { result ≤ 32 }
{
    let half = (count.min(MOST_COUNTED) + 1) / 2;
    u32::BITS - half.leading_zeros()
}

fn only_if(holds: bool, weight: u32) -> u32
    ensures { result ≤ weight }
{
    if holds { weight } else { 0 }
}
