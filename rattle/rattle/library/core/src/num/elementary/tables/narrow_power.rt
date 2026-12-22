// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The powers of two from which `f32::powf` starts.

use crate::intrinsics::wrapping_add;
use crate::num::elementary::double::from_bits;
use crate::num::elementary::exact::Real;

/// For j from 0 to 63, the bits of the float nearest to `c * 2^(j/64)`, less `j << 46`. The factor c is the last
/// coefficient of the polynomial that follows, which saves that an operation.
const POWERS: &[u64; 64] = &[
    0x3fac6b0dbd68d228, 0x3fac7a46188906f4, 0x3fac8a5b4a578b76, 0x3fac9b4fba73af8a,
    0x3facad25d730e7e6, 0x3facbfe015a97e23, 0x3facd380f1d174d8, 0x3face80aee89a066,
    0x3facfd8095b2f4f3, 0x3fad13e478420a47, 0x3fad2b392e52d601, 0x3fad41c0ab9e4e69,
    0x3fad2e5fccd30da5, 0x3fad1b7b51ccf371, 0x3fad0914954d83e5, 0x3facf72cf5dce612,
    0x3face5c5d5d46aae, 0x3facd4e09b693011, 0x3facc47eb0b6e3d9, 0x3facb4a183caa293,
    0x3faca54a86adf5af, 0x3fac967b2f71f017, 0x3fac8834f83a69c0, 0x3fac7a795f495a8f,
    0x3fac6d49e70a54e5, 0x3fac60a8161e2020, 0x3fac549577667389, 0x3fac49139a11d1de,
    0x3fac3e2411a785fd, 0x3fac33c87613c0f0, 0x3fac2a0263b3d9c2, 0x3fac20d37b62af77,
    0x3fac183d62852d91, 0x3fac1041c316f372, 0x3fac08e24bb71f07, 0x3fac0220afb53b1b,
    0x3fabfbfea71e51b8, 0x3fabf67deeca22fa, 0x3fabf1a0486880ae, 0x3fabed677a8ecf3d,
    0x3fabe9d550c5ac30, 0x3fabe6eb9b96bac8, 0x3fabe4ac309a9705, 0x3fabe318ea86ef9e,
    0x3fabe233a93cc73c, 0x3fabe1fe51d6dd75, 0x3fabe27aceb83ff7, 0x3fabe3ab0f9b0448,
    0x3fabe591099f2a99, 0x3fabe82eb759aa13, 0x3fabeb8618e3a71c, 0x3fabef9933e9d3fd,
    0x3fabf46a13bbfc6d, 0x3fabf9fac95cbc71, 0x3fac004d6b916302, 0x3fac076416f20107,
    0x3fac0f40edf9a50b, 0x3fac17e61916c439, 0x3fac2155c6bbd10f, 0x3fac2b922b70005a,
    0x3fac369d81e03ce8, 0x3fac427a0af04a82, 0x3fac4f2a0dcc18a9, 0x3fac5cafd7f94599,
];

/// The float nearest to `c * 2^(k/64)`. The low 18 bits of `steps` are those of k, which has to keep it normal.
#[inline]
pub(crate) fn scaled_power(steps: u64) -> Real
    ensures { result ≡ specs.narrow_power_model.scaled_power steps }
{
    from_bits(wrapping_add(POWERS[(steps % 64) as usize], steps << 46))
}
