// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of vectors of numbers.
//!
//! In each trait, `lane` says what the operations do in one lane, and `lanes` lists a vector's lanes.

pub trait SimdUint {
    type Scalar;

    ghost lane: { specs.simd.Lane Self-Scalar };
    ghost lanes: { Self → List Self-Scalar };

    fn wrapping_neg(self) -> Self
        ensures { lanes result ≡ specs.simd.map (lane.sub lane.zero) (lanes self) };

    fn abs_diff(self, other: Self) -> Self
        ensures {
            lanes result
            ≡ specs.simd.zip_with (λ x y. lane.sub (lane.max x y) (lane.min x y)) (lanes self) (lanes other)
        };

    fn saturating_add(self, other: Self) -> Self
        ensures { lanes result ≡ specs.simd.zip_with lane.saturating_add (lanes self) (lanes other) };

    fn saturating_sub(self, other: Self) -> Self
        ensures { lanes result ≡ specs.simd.zip_with lane.saturating_sub (lanes self) (lanes other) };

    fn reduce_sum(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.add lane.zero (lanes self) };

    fn reduce_product(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.mul lane.one (lanes self) };

    fn reduce_min(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.min lane.greatest (lanes self) };

    fn reduce_max(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.max lane.least (lanes self) };

    fn reduce_and(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.and lane.all_ones (lanes self) };

    fn reduce_or(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.or lane.zero (lanes self) };

    fn reduce_xor(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.xor lane.zero (lanes self) };
}

pub trait SimdInt {
    type Scalar;
    type Mask;

    ghost lane: { specs.simd.Lane Self-Scalar };
    ghost lanes: { Self → List Self-Scalar };
    ghost bools: { Self-Mask → List Bool };

    /// The least number stays as it is.
    fn abs(self) -> Self
        ensures { lanes result ≡ specs.simd.map lane.abs (lanes self) };

    fn saturating_neg(self) -> Self
        ensures { lanes result ≡ specs.simd.map (lane.saturating_sub lane.zero) (lanes self) };

    fn is_positive(self) -> Self::Mask
        ensures { bools result ≡ specs.simd.map (lane.lt lane.zero) (lanes self) };

    fn is_negative(self) -> Self::Mask
        ensures { bools result ≡ specs.simd.map (λ x. lane.lt x lane.zero) (lanes self) };

    fn saturating_add(self, other: Self) -> Self
        ensures { lanes result ≡ specs.simd.zip_with lane.saturating_add (lanes self) (lanes other) };

    fn saturating_sub(self, other: Self) -> Self
        ensures { lanes result ≡ specs.simd.zip_with lane.saturating_sub (lanes self) (lanes other) };

    fn reduce_sum(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.add lane.zero (lanes self) };

    fn reduce_product(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.mul lane.one (lanes self) };

    fn reduce_min(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.min lane.greatest (lanes self) };

    fn reduce_max(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.max lane.least (lanes self) };

    fn reduce_and(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.and lane.all_ones (lanes self) };

    fn reduce_or(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.or lane.zero (lanes self) };

    fn reduce_xor(self) -> Self::Scalar
        ensures { result ≡ specs.simd.foldl lane.xor lane.zero (lanes self) };
}

pub trait SimdFloat {
    type Scalar;
    type Mask;

    ghost lane: { specs.simd.FloatLane };
    ghost lanes: { Self → List specs.simd.Float };
    ghost number: { Self-Scalar → specs.simd.Float };
    ghost bools: { Self-Mask → List Bool };

    fn abs(self) -> Self
        ensures { lanes result ≡ specs.simd.map lane.abs (lanes self) };

    fn is_nan(self) -> Self::Mask
        ensures { bools result ≡ specs.simd.map (λ x. not (lane.eq x x)) (lanes self) };

    /// It ignores a NaN.
    fn simd_min(self, other: Self) -> Self
        ensures { lanes result ≡ specs.simd.zip_with specs.plain_floats.least (lanes self) (lanes other) };

    fn simd_max(self, other: Self) -> Self
        ensures { lanes result ≡ specs.simd.zip_with specs.plain_floats.greatest (lanes self) (lanes other) };

    fn reduce_sum(self) -> Self::Scalar
        ensures {
            specs.simd.forget_nan_bits (number result) ≡ specs.simd.foldl lane.add lane.minus_zero (lanes self)
        };

    fn reduce_product(self) -> Self::Scalar
        ensures {
            specs.simd.forget_nan_bits (number result) ≡ specs.simd.foldl lane.mul lane.one (lanes self)
        };
}

pub trait StdFloat {
    ghost format: { specs.lanes.Format };
    ghost lane: { specs.simd.FloatLane };
    ghost lanes: { Self → List specs.simd.Float };

    /// `self * factor + term` in each lane, rounded once.
    fn mul_add(self, factor: Self, term: Self) -> Self
        ensures {
            specs.simd.floats (lanes result)
            ≡ specs.simd.zip_with3 lane.mul_add (lanes self) (lanes factor) (lanes term)
        };

    fn sqrt(self) -> Self
        ensures { specs.simd.floats (lanes result) ≡ specs.simd.map lane.sqrt (lanes self) };

    fn floor(self) -> Self
        ensures { specs.simd.floats (lanes result) ≡ specs.simd.map lane.floor (lanes self) };

    fn ceil(self) -> Self
        ensures { specs.simd.floats (lanes result) ≡ specs.simd.map lane.ceil (lanes self) };

    fn trunc(self) -> Self
        ensures { specs.simd.floats (lanes result) ≡ specs.simd.map lane.trunc (lanes self) };

    fn round(self) -> Self
        ensures { specs.simd.floats (lanes result) ≡ specs.simd.map lane.round (lanes self) };

    fn exp(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.exp (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.exp_model.exp64 (lanes self) (lanes result) };

    fn exp2(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.exp2 (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.exp_model.exp2 (lanes self) (lanes result) };

    fn ln(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.ln (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.log_model.ln64 (lanes self) (lanes result) };

    fn log2(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.log2 (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.log_model.log2 (lanes self) (lanes result) };

    fn log10(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.log10 (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.log_model.log10 (lanes self) (lanes result) };

    fn sin(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.sin (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.trig_model.sin (lanes self) (lanes result) };

    fn cos(self) -> Self
        ensures near { specs.lanes.AllNear format specs.elementary.cos (lanes self) (lanes result) }
        ensures same { specs.lanes.AllSame format specs.trig_model.cos (lanes self) (lanes result) };
}
