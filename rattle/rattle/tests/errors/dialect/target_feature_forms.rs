// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[target_feature(enable = "avx3")]
unsafe fn unknown() {}

#[target_feature(disable = "avx2")]
unsafe fn malformed() {}

trait Shape {
    fn area(&self) -> u32;
}

struct Square;

impl Shape for Square {
    #[target_feature(enable = "avx2")]
    fn area(&self) -> u32 {
        4
    }
}

#[target_feature(enable = "neon,avx2")]
unsafe fn mixed() {}

fn main() {}
