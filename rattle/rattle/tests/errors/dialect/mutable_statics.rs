// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

static mut COUNT: u32 = 0;

fn read() -> u32 {
    COUNT
}

fn write() {
    COUNT = 1;
}

fn main() {
    write();
    read();
}
