// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The two formats, and their bits.

use crate::marker::Model;

#[derive(Clone, Copy)]
pub(super) enum Format {
    Single,
    Double,
}

impl Model for Format {
    ghost Value = { specs.rounding.Format };

    ghost Single = { specs.rounding.binary32 };

    ghost Double = { specs.rounding.binary64 };
}

impl Format {
    /// The binary digits of a significand, with its leading one.
    pub(super) fn digits(self) -> u64
        ensures { result ≡ specs.rounding.prec self }
    {
        match self {
            Format::Single => 24,
            Format::Double => 53,
        }
    }

    /// The least float above 0 is 2 to the negative of this.
    pub(super) fn lowest(self) -> u64
        ensures { result ≡ specs.rounding.low self }
    {
        match self {
            Format::Single => 149,
            Format::Double => 1074,
        }
    }

    pub(super) fn infinity(self) -> u64
        ensures { result ≡ specs.rounding.infinity_bits self }
    {
        match self {
            Format::Single => 0x7f80_0000,
            Format::Double => 0x7ff0_0000_0000_0000,
        }
    }

    pub(super) fn nan(self) -> u64
        ensures { specs.rounding.IsSize self specs.rounding.canonical_nan result }
    {
        match self {
            Format::Single => 0x7fc0_0000,
            Format::Double => 0x7ff8_0000_0000_0000,
        }
    }

    pub(super) fn sign(self) -> u64
        ensures { result ≡ specs.rounding.top self }
    {
        match self {
            Format::Single => 0x8000_0000,
            Format::Double => 0x8000_0000_0000_0000,
        }
    }

    /// The bits of `significand * 2^exponent` times the least float, or those of infinity. The significand's
    /// leading one adds to the exponent's field, and so does a carry out of it.
    pub(super) fn join(self, significand: u64, exponent: u64) -> u64
        requires { (significand ≤ 2 ^ 53) × (exponent < 4000) }
        ensures { result ≡ specs.rounding.scaled_bits self significand exponent }
    {
        let (bits, infinity) = (
            (exponent << (self.digits() - 1)) + significand,
            self.infinity(),
        );
        if bits < infinity { bits } else { infinity }
    }
}
