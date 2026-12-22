// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::ops::{Add, AddAssign, Sub, SubAssign};
use core::time::Duration;
use crate::fmt::{self, Debug, Formatter};
use crate::io;
use crate::time::clock::Reading;

/// A time on a clock that shouldn't go back, for measuring how long something takes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instant(Reading);

impl Instant {
    /// It panics if Linux refuses the call.
    #[partial]
    #[unconfined]
    pub fn now() -> Instant
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock true) io.old) io.log }
        ensures io { specs.time.Reads true io.old io.new λ now. specs.time.instant result ≡ now }
    {
        Instant(Reading::now(true))
    }

    /// Like `now`, but it is an error if Linux refuses the call.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_now() -> io::Result<Instant> {
        Ok(Instant(Reading::try_monotonic()?))
    }

    #[partial]
    #[unconfined]
    pub fn elapsed(&self) -> Duration
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock true) io.old) io.log }
        ensures io {
            specs.time.Reads true io.old io.new λ now. specs.duration.nanos result ≡ now - specs.time.instant self.now
        }
    {
        Instant::now().duration_since(*self)
    }

    /// It is zero if `earlier` is later.
    pub fn duration_since(&self, earlier: Instant) -> Duration
        ensures { specs.duration.nanos result ≡ specs.time.instant self.now - specs.time.instant earlier }
    {
        self.saturating_duration_since(earlier)
    }

    pub fn saturating_duration_since(&self, earlier: Instant) -> Duration
        ensures { specs.duration.nanos result ≡ specs.time.instant self.now - specs.time.instant earlier }
    {
        self.0.since(earlier.0).unwrap_or(Duration::ZERO)
    }

    pub fn checked_duration_since(&self, earlier: Instant) -> Option<Duration>
        ensures { specs.time.IsBetween (specs.time.instant earlier) (specs.time.instant self.now) result }
    {
        self.0.since(earlier.0)
    }

    pub fn checked_add(&self, duration: Duration) -> Option<Instant>
        ensures { specs.time.IsLater specs.time.instant (specs.time.instant self.now) duration result }
    {
        Some(Instant(self.0.checked_add(duration)?))
    }

    pub fn checked_sub(&self, duration: Duration) -> Option<Instant>
        ensures { specs.time.IsEarlier specs.time.instant (specs.time.instant self.now) duration result }
    {
        Some(Instant(self.0.checked_sub(duration)?))
    }
}

impl Add<Duration> for Instant {
    type Output = Instant;

    ghost gives = { λ a b result. specs.time.instant result ≡ specs.time.instant a + specs.duration.nanos b };

    fn add(self, duration: Duration) -> Instant
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.time.instant self + specs.duration.nanos duration }
    {
        self.checked_add(duration).expect("overflow in a time")
    }
}

impl AddAssign<Duration> for Instant {
    ghost gives = { λ a b after. specs.time.instant after ≡ specs.time.instant a + specs.duration.nanos b };

    fn add_assign(&mut self, duration: Duration)
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.time.instant self.old + specs.duration.nanos duration }
    {
        *self = self.checked_add(duration).expect("overflow in a time");
    }
}

impl Sub<Duration> for Instant {
    type Output = Instant;

    ghost gives = { λ a b result. specs.time.instant result + specs.duration.nanos b ≡ specs.time.instant a };

    fn sub(self, duration: Duration) -> Instant
        panics_only_if { specs.time.instant self < specs.duration.nanos duration }
    {
        self.checked_sub(duration).expect("overflow in a time")
    }
}

impl SubAssign<Duration> for Instant {
    ghost gives = { λ a b after. specs.time.instant after + specs.duration.nanos b ≡ specs.time.instant a };

    fn sub_assign(&mut self, duration: Duration)
        panics_only_if { specs.time.instant self.old < specs.duration.nanos duration }
    {
        *self = self.checked_sub(duration).expect("overflow in a time");
    }
}

impl Sub for Instant {
    type Output = Duration;

    ghost gives = { λ a b result. specs.duration.nanos result ≡ specs.time.instant a - specs.time.instant b };

    fn sub(self, earlier: Instant) -> Duration {
        self.duration_since(earlier)
    }
}

impl Debug for Instant {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.0.debug("Instant", f)
    }
}
