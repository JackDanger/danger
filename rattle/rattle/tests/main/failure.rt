// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn half(number: u32) -> Result<u32, u32> {
    if number % 2 == 0 { Ok(number / 2) } else { Err(number) }
}

#[unconfined]
fn main() -> Result<(), u32> {
    half(half(6)?)?;
    Ok(())
}
