// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers of about 100 bits, as the sum of two floats.

use super::exact::{Real, product, sum};
use crate::num::MaybeNan;

/// Each operation leaves `high` as the nearest float, if everything is finite.
#[derive(Clone, Copy)]
pub(super) struct Double {
    pub(super) high: Real,
    pub(super) low: Real,
}

impl Double {
    #[inline]
    pub(super) fn new(high: Real, low: Real) -> Double
        ensures { (result.high ≡ high) × (result.low ≡ low) }
    {
        Double { high, low }
    }

    #[inline]
    pub(super) fn exactly(value: Real) -> Double
        ensures { (result.high, result.low) ≡ specs.double.exactly value }
    {
        Double {
            high: value,
            low: 0.0,
        }
    }

    #[inline]
    pub(super) fn ln_2() -> Double
        ensures { (result.high, result.low) ≡ specs.double.ln_2 }
    {
        Double {
            high: 0.6931471805599453,
            low: 2.3190468138462996e-17,
        }
    }

    /// `a + b` with no error, in either order of size. If it is infinite, so is `high`.
    #[inline]
    pub(super) fn sum(a: Real, b: Real) -> Double
        ensures { (result.high, result.low) ≡ specs.double.sum a b }
    {
        let high = a + b;
        let from_b = high - a;
        Double {
            high,
            low: (a - (high - from_b)) + (b - from_b),
        }
    }

    #[inline]
    pub(super) fn square(a: Real) -> Double
        ensures { (result.high, result.low) ≡ specs.double.square a }
    {
        let (high, low) = product(a, a);
        Double { high, low }
    }

    #[inline]
    pub(super) fn normalized(high: Real, low: Real) -> Double
        ensures { (result.high, result.low) ≡ specs.double.fast_sum high low }
    {
        let (high, low) = sum(high, low);
        Double { high, low }
    }

    #[inline]
    pub(super) fn times(self, factor: Real) -> Double
        ensures { (result.high, result.low) ≡ specs.double.times (self.high, self.low) factor }
    {
        let (high, error) = product(self.high, factor);
        Double::normalized(high, self.low * factor + error)
    }

    #[inline]
    pub(super) fn sqrt(self) -> Double
        ensures { (result.high, result.low) ≡ specs.double.sqrt (self.high, self.low) }
    {
        if self.high == 0.0 {
            return self;
        }

        let root = self.high.sqrt();
        let rest = root.mul_add(-root, self.high) + self.low;
        Double::normalized(root, rest / (root + root))
    }

    #[inline]
    pub(super) fn add(self, other: Double) -> Double
        ensures { (result.high, result.low) ≡ specs.double.add (self.high, self.low) (other.high, other.low) }
    {
        let highs = Double::sum(self.high, other.high);
        Double::normalized(highs.high, highs.low + (self.low + other.low))
    }

    #[inline]
    pub(super) fn mul(self, other: Double) -> Double
        ensures { (result.high, result.low) ≡ specs.double.mul (self.high, self.low) (other.high, other.low) }
    {
        let (high, error) = product(self.high, other.high);
        Double::normalized(high, self.high * other.low + self.low * other.high + error)
    }
}

#[inline]
pub(super) fn from_bits(bits: u64) -> Real
    ensures { result ≡ specs.float_operations.from_bits bits }
{
    MaybeNan::new(f64::from_bits(bits))
}

/// A NaN gets fixed bits, so that the result depends on the argument alone.
#[inline]
pub(super) fn to_bits(value: Real) -> u64
    ensures { result ≡ specs.f64.to_bits value }
{
    if value == value {
        value.to_bits()
    } else {
        0x7ff8 << 48
    }
}

#[inline]
pub(super) fn bits_of_number(value: Real) -> u64
    ensures { specs.f64.NotNan value → result ≡ specs.f64.to_bits value }
{
    value.to_bits()
}
