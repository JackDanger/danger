// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 21

mod colors {
    #[derive(Clone, Copy)]
    pub enum Color { Red, Green }
}

const STEP: u8 = 1;

fn inner() -> u8 {
    use colors::Color::{self as Shade, *};
    const STEP: u8 = 10;
    #[derive(Clone, Copy)]
    struct Scale(u8);
    fn weigh(it: Shade, scale: Scale) -> u8 {
        let times = |n: u8| n * scale.0;
        match it { Red => times(STEP), Green => 0 }
    }
    weigh(Red, Scale(2)) + weigh(Green, Scale(3))
}

fn main() -> u8 { inner() + STEP }
