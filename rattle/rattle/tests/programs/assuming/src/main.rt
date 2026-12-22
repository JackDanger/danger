// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A verdict that takes foreign functions' contracts as axioms.

#![total]

use numbers::{exchange, quotient, second};

unsafe extern "C" {
    #[total]
    #[link_name = "htons"]
    safe fn swap_bytes(x: u16) -> u16
        ensures { result ≡ x % 256 * 256 + x / 256 };
}

mod text {
    #[rust_path = "std::string"]
    unsafe extern "Rust" {
        #[rust_name = "String"]
        pub type Text;

        #[total]
        #[rust_name = "String::new"]
        pub safe fn empty() -> Text;
    }

    unsafe impl Drop for Text {
        #[total]
        fn drop(&mut self);
    }
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let (mut x, mut y) = (2, second(7, 84));
    let _text = text::empty();
    exchange(&mut x, &mut y);
    if quotient(x, y) == 42 && swap_bytes(1) == 256 { 42 } else { 1 }
}
