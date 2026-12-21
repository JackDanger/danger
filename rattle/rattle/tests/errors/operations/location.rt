// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::panicking::Location;

fn written(_: u8, _: Location) {}

trait Report {
    fn report(&self, at: Location);
}

fn first(_: Location, _: u8) {}

#[track_caller]
fn marked(_: Location) {}

fn main() {}
