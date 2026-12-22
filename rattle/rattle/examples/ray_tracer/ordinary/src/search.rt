// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looks for two things that fight. They overlap, so wherever we cut, one side has them both.

use crate::Flaw;
use crate::ties::{Axis, fight};
use optics::Thing;

ghost { from Rattle.ordinary.specs.Flaws use IsSide, NoFights };

/// Each cut halves one of three ranges of 16 bits.
pub(crate) const DEPTH: u8 = 48;

pub(crate) fn by_halves(things: &[Thing], depth: u8) -> Result<(), Flaw>
    ensures { result ≡ Ok tt → NoFights things.now }
{
    if depth == 0 || things.len() <= 12 {
        return by_pairs(things);
    }
    let Some(cut) = choose(things) else {
        return by_pairs(things)
    };
    by_halves(&side(things, cut, false), depth - 1)?;
    by_halves(&side(things, cut, true), depth - 1)
}

fn by_pairs(things: &[Thing]) -> Result<(), Flaw>
    ensures { result ≡ Ok tt → NoFights things.now }
{
    for a in things {
        for b in things {
            if fight(*a, *b) {
                return Err(Flaw::ZFighting(a.shape, b.shape));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct Cut {
    axis: Axis,
    at: i32,
}

fn side(things: &[Thing], cut: Cut, is_above: bool) -> Vec<Thing>
    ensures { IsSide things.now cut is_above result }
{
    let mut kept = Vec::new();
    for thing in things {
        let (start, end) = cut.axis.span(thing.shape);
        let reaches = if is_above {
            cut.at < end
        } else {
            start < cut.at
        };
        if reaches {
            kept.push(*thing);
        }
    }
    kept
}

/// Midway between the two things that are furthest apart, unless they all overlap.
fn choose(things: &[Thing]) -> Option<Cut> {
    let (mut best, mut widest) = (None, 0);
    for axis in [Axis::X, Axis::Y, Axis::Z] {
        let (mut first_end, mut last_start) = (i32::MAX, i32::MIN);
        for thing in things {
            let (start, end) = axis.span(thing.shape);
            first_end = first_end.min(end);
            last_start = last_start.max(start);
        }
        let gap = last_start.saturating_sub(first_end);
        if gap >= widest {
            best = Some(Cut {
                axis,
                at: first_end.midpoint(last_start),
            });
            widest = gap;
        }
    }
    best
}
