// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds out whether an enum's tags count up with its variants.

ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.x64_backend.specs.Places use IsRunIn, count_in, run_from };
ghost { use Rattle.x64_refinement.specs.Internal.Place as spec };
ghost { from RattleLemmas.Options use IfSome };

use layout::Shape;

/// Variant `lowest + i` has the tag `first + i`, which wraps. No other variant has a tag.
#[derive(Clone, Copy)]
pub struct Run {
    pub first: u64,
    pub lowest: u32,
    pub count: u32,
}

impl Run {
    /// `limit` is one more than the largest number that the tag can hold.
    pub fn of(shape: &Shape, limit: u128) -> Option<Run>
        requires { limit ≤ 2 ^ 64 }
        ensures small { IfSome result λ run. run.lowest + run.count < 2 ^ 31 }
        ensures counts { IfSome result (IsRunIn shape.now limit) }
    {
        let run = Run::between_tags(shape);
        if run.is_in(shape, limit) {
            Some(run)
        } else {
            None
        }
    }

    /// From the first variant that has a tag to the last.
    fn between_tags(shape: &Shape) -> Run
        ensures { result.lowest + result.count ≤ count_in shape.now }
    {
        let mut end = shape.variant_count();
        while end > 0 && shape.tag_of_variant(end - 1).is_none() {
            end -= 1;
        }

        for lowest in 0..end {
            if let Some(first) = shape.tag_of_variant(lowest) {
                let count = end - lowest;
                let run = Run {
                    first,
                    lowest,
                    count,
                };
                return run.with_untagged(shape);
            }
        }
        Run {
            first: 0,
            lowest: 0,
            count: 0,
        }
    }

    /// Takes in the untagged variant if it is next to the run. At the start, that saves an
    /// addition. At either end, the optimizer knows the form.
    fn with_untagged(self, shape: &Shape) -> Run
        requires { self.lowest + self.count ≤ count_in shape.now }
        ensures { result.lowest + result.count ≤ count_in shape.now }
    {
        let (total, untagged) = (shape.variant_count(), shape.untagged());
        let end = self.lowest + self.count;
        if end < total && untagged == Some(end) {
            return Run {
                count: self.count + 1,
                ..self
            };
        }
        if self.lowest != 1 || self.first == 0 || untagged != Some(0) {
            return self;
        }
        Run {
            first: self.first - 1,
            lowest: 0,
            count: self.count + 1,
        }
    }

    fn is_in(self, shape: &Shape, limit: u128) -> bool
        requires limit { limit ≤ 2 ^ 64 }
        requires inside { self.lowest + self.count ≤ count_in shape.now }
        ensures small { result ≡ true → self.lowest + self.count < 2 ^ 31 }
        ensures counts { result ≡ true → IsRunIn shape.now limit self }
    {
        let count = shape.variant_count();
        if count >= 1 << 31 || self.first as u128 >= limit || self.count as u128 > limit {
            return false;
        }

        for variant in 0..count {
            let tag = shape.tag_of_variant(variant);
            if !self.has_in_turn(limit, tag, shape.untagged(), variant) {
                return false;
            }
        }
        true
    }

    fn has_in_turn(self, limit: u128, tag: Option<u64>, untagged: Option<u32>, variant: u32) -> bool
        requires { limit ≤ 2 ^ 64 }
        ensures {
            result ≡ spec.is_in_turn
              (run_from self)
              limit
              (to_maybe tag)
              (to_maybe untagged)
              variant
        }
    {
        let is_inside = self.lowest <= variant && variant - self.lowest < self.count;
        match (tag, untagged) {
            (Some(number), _) => is_inside && self.reaches(limit, number, variant - self.lowest),
            (None, Some(untagged)) => untagged == variant || !is_inside,
            (None, None) => true,
        }
    }

    fn reaches(self, limit: u128, number: u64, steps: u32) -> bool
        requires { limit ≤ 2 ^ 64 }
        ensures {
            result ≡ (eqb number (self.first + steps) || eqb (number + limit) (self.first + steps))
        }
    {
        let counted = self.first as u128 + steps as u128;
        number as u128 == counted || number as u128 + limit == counted
    }
}
