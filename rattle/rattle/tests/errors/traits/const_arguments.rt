// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A const argument has its parameter's type.

fn byte<const VALUE: u8>() {}

const WORD: usize = 1;

fn wider<const VALUE: u32>() {
    byte::<VALUE>();
}

fn length<const VALUE: u8>() {
    let _ = [0u8; VALUE];
}

fn named() {
    byte::<WORD>();
}

fn large() {
    byte::<256>();
}

trait Repeat {
    fn times<const COUNT: u8>();
}

impl Repeat for bool {
    fn times<const COUNT: char>() {}
}
