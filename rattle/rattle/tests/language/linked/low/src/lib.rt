// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "Rattle" {
    #[total]
    pub safe fn next(value: u8) -> u8
        requires { value < 100 }
        ensures { result ≡ value + 1 };

    pub safe fn read(value: &impl Copy);

    #[total]
    pub safe fn keep(value: &(impl Copy + 'static));

    #[total]
    pub safe fn copy(value: &impl Copy)
        ghost other: { impl-Copy }
        requires { value.now ≡ other };
}

#[total]
pub fn first() -> u8
    ensures { result ≡ 1 }
{
    next(0)
}

pub mod token {
    unsafe extern "Rattle" {
        pub type Token;
    }

    pub const SIZE: usize = size_of::<Token>();

    pub struct Tagged(pub Token, pub u8);
}
