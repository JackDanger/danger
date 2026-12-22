// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::ptr::{self, NonNull};
use std::rc::Rc;
use std::sync::Arc;

fn hex<T>(pointer: *const T) -> String {
    format!("{:#x}", pointer.addr())
}

fn double(x: u8) -> u8 {
    x.wrapping_mul(2)
}

fn fixed_addresses() {
    let pointer = ptr::null::<u8>().wrapping_add(0x1f40);
    println!("{pointer:p} {pointer:?} {pointer:#p} {pointer:#?}");
    println!("[{pointer:10p}] [{pointer:<10p}] [{pointer:^10p}] [{pointer:010p}] [{pointer:#10p}] [{pointer:*<#4p}]");
    println!("{:p} {:#p} {:?}", ptr::null::<u8>(), ptr::null_mut::<u8>(), Some(ptr::null::<u8>()));
    println!("{:p} {:?}", NonNull::<u64>::dangling(), NonNull::<u16>::dangling());
    let largest = ptr::null_mut::<u8>().wrapping_sub(1);
    println!("{} {}", format!("{largest:p}").len(), format!("{largest:#p}").len());
}

fn addresses_of_values() {
    let (number, mut other) = (5u32, 6u32);
    println!("{}", format!("{:p}", &number) == hex(&number));
    let address = hex(&other);
    println!("{}", format!("{:p}", &mut other) == address);

    let (boxed, counted, shared, pinned) = (
        Box::new(1u8),
        Rc::new(2u8),
        Arc::new(3u8),
        Box::pin(4u8),
    );
    println!("{}", format!("{boxed:p}") == hex(&*boxed));
    println!("{}", format!("{counted:p}") == hex(Rc::as_ptr(&counted)));
    println!("{}", format!("{shared:p}") == hex(Arc::as_ptr(&shared)));
    println!("{}", format!("{pinned:p}") == hex(&*pinned));

    let (slice, text): (&[u16], &str) = (&[1, 2, 3], "four");
    let shown = format!("{slice:p}").replace(&hex(slice.as_ptr()), "_");
    println!("{shown} {}", format!("{text:p}").replace(&hex(text.as_ptr()), "_"));

    let function: fn(u8) -> u8 = double;
    println!("{} {}", format!("{function:p}{function:?}").matches("0x").count() == 2, function(2));
}

fn main() {
    fixed_addresses();
    addresses_of_values();
}
