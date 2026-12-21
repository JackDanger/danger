// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a whole program leaves out the thunks, descriptors and recipes that nothing reaches,
//! and that a build which leaves out one that is needed gives no executable.

mod extras;
mod programs;
mod samples;
mod steps;

use pool::Pool;
use steps::Level;

const LEVELS: [(&str, Level); 2] = [("one pass", Level::OnePass), ("O3", Level::O3)];

fn main() {
    let pool = Pool::new(1);
    programs::check(&pool);
    extras::check(&pool);
}
