// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

use std::io::IoSlice;
use std::os::linux;

fn main() {
    let parts = [IoSlice::new(b"hello, "), IoSlice::new(b"vectored\n")];
    let written = linux::writev(1, &parts);
    let parts = [IoSlice::new(b"and spliced\n")];
    let spliced = linux::vmsplice(1, &parts);
    println!("{written} {spliced} {} {}", linux::PAGE_SIZE, linux::IOV_MAX);
}
