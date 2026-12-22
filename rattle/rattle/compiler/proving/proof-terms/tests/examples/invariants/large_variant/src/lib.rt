// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A goal has the facts of an enum's variants, and that enum's type is large enough to get names.

pub struct Both<A, B>(A, B);

type Twice<T> = Both<T, T>;
type Sixteen<T> = Twice<Twice<Twice<Twice<T>>>>;
pub type Block = Sixteen<Sixteen<u8>>;

fn checked<T>(it: T) -> Result<T, u8> {
    Ok(it)
}

pub fn with_count(block: Block) -> (Result<Block, u8>, u8)
    ensures { result.1 ≡ 1 }
{
    (checked(block), 1)
}
