// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Exponentials, logarithms, powers and trigonometry.
//!
//! Most functions of `f64` split their argument into a *mark*, whose value is in a *row* of a table, and a small
//! *rest*, for which a polynomial is enough. Where the marks are evenly spaced, a *step* is the distance between two.
//! A number's *size* is its absolute value. Where 53 bits are too few, a `Double` holds a number as two floats.
//!
//! Those of `f32` are in `narrow`, but for `powi`.

mod arc;
mod common;
mod double;
mod exact;
mod exp;
mod faithful;
pub(crate) mod lanes;
mod log;
mod narrow;
mod nearest;
mod power;
mod powi;
mod quarter_turns;
mod roots;
mod tables;
mod trig;
