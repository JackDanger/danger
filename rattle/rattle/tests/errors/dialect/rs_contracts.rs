// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `.rs` file has no contracts or ghost code, wherever they are.

fn with_a_clause(a: u8) -> u8 requires { a < 9 } { a }

struct Fielded { ghost kept: { ℕ } }

trait Ghostly {
    ghost member: { ℕ };

    fn method(&self) panics_only_if { ⊥ };
}

fn with_a_level<level l>() logic l {}

mod inner {
    impl super::Fielded {
        fn in_a_body() {
            prove!{ 0 ≡ 0 };
            let _closure = |a: u8| -> u8 ensures { result ≡ a } { a };

            fn nested() {
                fn twice() total_if { ⊤ } {}
            }
        }
    }
}

fn only_a_level() {
    fn nested<level l>() {}
}

fn only_a_target() {
    let _closure = || for "x86-64-v3" { code } {};
}
