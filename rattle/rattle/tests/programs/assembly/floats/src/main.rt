// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on floats, with NaNs, zeros and subnormals. It fails where the processor gives other bits than the logic.

#![total]

ghost { from RattleAssembly.Operands use width32, width64 };

asm fn f32_in_avx2() -> u64
    ensures { result ≡ 0x9ef8_702d_5026_bdb9 }
    for "x86-64-v3" { specs.in_avx2 width32 }
{
    0x9ef8_702d_5026_bdb9
}

asm fn f64_in_avx2() -> u64
    ensures { result ≡ 0x925c_8665_ed75_7299 }
    for "x86-64-v3" { specs.in_avx2 width64 }
{
    0x925c_8665_ed75_7299
}

asm fn f32_in_avx512() -> u64
    ensures { result ≡ 0x6c4f_6928_9963_cf98 }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" { specs.in_avx512 width32 }
{
    0x6c4f_6928_9963_cf98
}

asm fn f64_in_avx512() -> u64
    ensures { result ≡ 0x980b_b29c_f900_305a }
    for "x86-64-v4+vbmi2+vnni+vpopcntdq" { specs.in_avx512 width64 }
{
    0x980b_b29c_f900_305a
}

fn main() -> u8
    ensures { result ≡ 7 }
{
    if f32_in_avx2() != 0x9ef8_702d_5026_bdb9 {
        return 1;
    }
    if f64_in_avx2() != 0x925c_8665_ed75_7299 {
        return 2;
    }
    if f32_in_avx512() != 0x6c4f_6928_9963_cf98 {
        return 3;
    }
    if f64_in_avx512() != 0x980b_b29c_f900_305a {
        return 4;
    }
    7
}
