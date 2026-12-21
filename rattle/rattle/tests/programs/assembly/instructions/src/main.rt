// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Instructions on fixed numbers. It fails where the processor gives another result than the logic.

#![total]

asm fn scalars() -> u64
    ensures { result ≡ 0x67a9_20d7_b679_ac04 }
    for "x86-64-v3" { specs.scalars }
{
    0x67a9_20d7_b679_ac04
}

asm fn vectors() -> u64
    ensures { result ≡ 0xd8a4_df61_302a_9aef }
    for "x86-64-v3" { specs.vectors }
{
    0xd8a4_df61_302a_9aef
}

asm fn memory(bytes: &mut [u8; 8]) -> u64
    ensures { (result ≡ 0x6f79_3fe6_7d11_cf2a) × (bytes.new ≡ [ 0, 0, 0, 0, 0, 0, 0, 0 ]) }
    for "x86-64-v3" { specs.memory }
{
    *bytes = [0, 0, 0, 0, 0, 0, 0, 0];
    0x6f79_3fe6_7d11_cf2a
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    let mut bytes = [1, 2, 3, 4, 5, 6, 7, 8];
    if scalars() != 0x67a9_20d7_b679_ac04 {
        return 1;
    }
    if vectors() != 0xd8a4_df61_302a_9aef {
        return 2;
    }
    if memory(&mut bytes) != 0x6f79_3fe6_7d11_cf2a {
        return 3;
    }
    7
}
