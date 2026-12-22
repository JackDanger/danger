// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The operators of `Duration`, which panic where its checked methods give `None`.

use super::Duration;
use crate::iter::Sum;
use crate::ops::{Add, AddAssign, Div, DivAssign, Mul, MulAssign, Sub, SubAssign};

impl Add for Duration {
    type Output = Duration;

    ghost gives = { λ a b result. specs.duration.nanos result ≡ specs.duration.nanos a + specs.duration.nanos b };

    #[inline]
    fn add(self, other: Duration) -> Duration
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.duration.nanos self + specs.duration.nanos other }
    {
        self.checked_add(other).expect("overflow in a Duration")
    }
}

impl AddAssign for Duration {
    ghost gives = { λ a b after. specs.duration.nanos after ≡ specs.duration.nanos a + specs.duration.nanos b };

    #[inline]
    fn add_assign(&mut self, other: Duration)
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.duration.nanos self.old + specs.duration.nanos other }
    {
        *self = self.add(other);
    }
}

impl Sub for Duration {
    type Output = Duration;

    ghost gives = { λ a b result. specs.duration.nanos result ≡ specs.duration.nanos a - specs.duration.nanos b };

    #[inline]
    fn sub(self, other: Duration) -> Duration
        panics_only_if { specs.duration.nanos self < specs.duration.nanos other }
    {
        self.checked_sub(other).expect("overflow in a Duration")
    }
}

impl SubAssign for Duration {
    ghost gives = { λ a b after. specs.duration.nanos after ≡ specs.duration.nanos a - specs.duration.nanos b };

    #[inline]
    fn sub_assign(&mut self, other: Duration)
        panics_only_if { specs.duration.nanos self.old < specs.duration.nanos other }
    {
        *self = self.sub(other);
    }
}

impl Mul<u32> for Duration {
    type Output = Duration;

    ghost gives = { λ a b result. specs.duration.nanos result ≡ specs.duration.nanos a * b };

    #[inline]
    fn mul(self, other: u32) -> Duration
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.duration.nanos self * other }
    {
        self.checked_mul(other).expect("overflow in a Duration")
    }
}

impl MulAssign<u32> for Duration {
    ghost gives = { λ a b after. specs.duration.nanos after ≡ specs.duration.nanos a * b };

    #[inline]
    fn mul_assign(&mut self, other: u32)
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.duration.nanos self.old * other }
    {
        *self = self.mul(other);
    }
}

impl Div<u32> for Duration {
    type Output = Duration;

    ghost gives = { λ a b result. specs.duration.nanos result ≡ specs.duration.nanos a / b };

    #[inline]
    fn div(self, other: u32) -> Duration
        panics_only_if { other ≡ 0 }
    {
        self.checked_div(other).expect("overflow in a Duration")
    }
}

impl DivAssign<u32> for Duration {
    ghost gives = { λ a b after. specs.duration.nanos after ≡ specs.duration.nanos a / b };

    #[inline]
    fn div_assign(&mut self, other: u32)
        panics_only_if { other ≡ 0 }
    {
        *self = self.div(other);
    }
}

impl Mul<Duration> for u32 {
    type Output = Duration;

    ghost gives = { λ a b result. specs.duration.nanos result ≡ specs.duration.nanos b * a };

    #[inline]
    fn mul(self, other: Duration) -> Duration
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.duration.nanos other * self }
    {
        other.mul(self)
    }
}

impl Sum for Duration {
    ghost start_gives = { λ it. elim it [ Some start ↦ specs.duration.nanos start ≡ 0 | None ↦ ⊥ ] };
    ghost step_gives = {
        λ total term goes_on after.
            (goes_on ≡ true) × (specs.duration.nanos after ≡ specs.duration.nanos total + specs.duration.nanos term)
    };

    #[partial]
    fn sum<I: Iterator<Item = Duration> + Drop>(terms: I) -> Duration {
        let mut sum = Duration::ZERO;
        for term in terms {
            sum = sum.checked_add(term).expect("overflow in a Duration");
        }
        sum
    }

    #[inline]
    fn start_sum() -> Option<Duration> {
        Some(Duration::ZERO)
    }

    #[inline]
    #[partial]
    fn sum_one(so_far: &mut Duration, term: Duration) -> bool {
        *so_far = so_far.add(term);
        true
    }
}

impl<'a> Sum<&'a Duration> for Duration {
    ghost start_gives = { λ it. elim it [ Some start ↦ specs.duration.nanos start ≡ 0 | None ↦ ⊥ ] };
    ghost step_gives = {
        λ total term goes_on after.
            (goes_on ≡ true) × (specs.duration.nanos after ≡ specs.duration.nanos total + specs.duration.nanos term.now)
    };

    #[partial]
    fn sum<I: Iterator<Item = &'a Duration> + Drop>(terms: I) -> Duration {
        terms.copied().sum()
    }

    #[inline]
    fn start_sum() -> Option<Duration> {
        Some(Duration::ZERO)
    }

    #[inline]
    #[partial]
    fn sum_one(so_far: &mut Duration, term: &'a Duration) -> bool {
        *so_far = so_far.add(*term);
        true
    }
}
