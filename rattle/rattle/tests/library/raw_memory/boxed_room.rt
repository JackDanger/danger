// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    let mut room = Box::<[u32; 1000]>::new_uninit();
    unsafe { room.as_mut_ptr().write([7; 1000]) };
    let full = unsafe { room.assume_init() };
    let text = Box::write(Box::new_uninit(), String::from("text"));
    let zeros = unsafe { Box::<(u8, u64)>::new_zeroed().assume_init() };
    drop(Box::<String>::new_uninit());
    let nothing = Box::write(Box::new_zeroed(), ());
    println!("{} {} {:?} {:?}", full.iter().sum::<u32>(), text, zeros, nothing);
}
