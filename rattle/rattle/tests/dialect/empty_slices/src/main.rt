// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn nothing<'a, T>() -> &'a [T] {
    &[]
}

fn take<'a>(slice: &mut &'a mut [u8]) -> &'a mut [u8] {
    std::mem::replace(slice, &mut [])
}

fn main() {
    let mut bytes = [1, 2];
    let mut slice: &mut [u8] = &mut bytes;
    let taken = take(&mut slice).len();
    println!("{taken} {} {}", slice.len(), nothing::<u8>().len());
}
