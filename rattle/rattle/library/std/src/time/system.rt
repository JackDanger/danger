// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::ops::{Add, AddAssign, Sub, SubAssign};
use core::time::Duration;
use crate::error::Error;
use crate::fmt::{self, Debug, Display, Formatter};
use crate::io::{self, message};
use crate::time::clock::Reading;

/// The start of 1970, in UTC.
pub const UNIX_EPOCH: SystemTime = SystemTime(Reading::ZERO);

/// A date and time. Its clock can be set, so it may go back.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SystemTime(Reading);

impl SystemTime {
    pub const UNIX_EPOCH: SystemTime = UNIX_EPOCH;

    pub(crate) fn from_unix(secs: i64, nanos: u64) -> SystemTime {
        SystemTime(Reading::new(secs, nanos))
    }

    pub(crate) fn to_unix(self) -> (i64, u32) {
        self.0.parts()
    }

    /// It panics if Linux refuses the call.
    #[partial]
    #[unconfined]
    pub fn now() -> SystemTime
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock false) io.old) io.log }
        ensures io { specs.time.Reads false io.old io.new λ now. specs.time.system result ≡ now }
    {
        SystemTime(Reading::now(false))
    }

    #[partial]
    #[unconfined]
    pub fn elapsed(&self) -> Result<Duration, SystemTimeError>
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock false) io.old) io.log }
        ensures io {
            specs.time.Reads false io.old io.new λ now. specs.time.IsSince (specs.time.system self.now) now result
        }
    {
        SystemTime::now().duration_since(*self)
    }

    /// Like `elapsed`, but it is an error too if Linux refuses the call.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_elapsed(&self) -> io::Result<Duration>
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock false) io.old) io.log }
        ensures io { specs.time.Asks false io.old io.new (specs.time.HasPassed (specs.time.system self.now) result) }
    {
        match Reading::try_realtime()?.since(self.0) {
            Some(duration) => Ok(duration),
            None => Err(io::Error::with_message(message!(InvalidData, "second time provided was later than self"))),
        }
    }

    pub fn duration_since(&self, earlier: SystemTime) -> Result<Duration, SystemTimeError>
        ensures { specs.time.IsSince (specs.time.system earlier) (specs.time.system self.now) result }
    {
        match self.0.since(earlier.0) {
            Some(duration) => Ok(duration),
            None => Err(SystemTimeError(earlier.0.since(self.0).unwrap_or(Duration::ZERO))),
        }
    }

    pub fn checked_add(&self, duration: Duration) -> Option<SystemTime>
        ensures { specs.time.IsLater specs.time.system (specs.time.system self.now) duration result }
    {
        Some(SystemTime(self.0.checked_add(duration)?))
    }

    pub fn checked_sub(&self, duration: Duration) -> Option<SystemTime>
        ensures { specs.time.IsEarlier specs.time.system (specs.time.system self.now) duration result }
    {
        Some(SystemTime(self.0.checked_sub(duration)?))
    }
}

impl Add<Duration> for SystemTime {
    type Output = SystemTime;

    ghost gives = { λ a b result. specs.time.system result ≡ specs.time.system a + specs.duration.nanos b };

    fn add(self, duration: Duration) -> SystemTime
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.time.system self + specs.duration.nanos duration }
    {
        self.checked_add(duration).expect("overflow in a time")
    }
}

impl AddAssign<Duration> for SystemTime {
    ghost gives = { λ a b after. specs.time.system after ≡ specs.time.system a + specs.duration.nanos b };

    fn add_assign(&mut self, duration: Duration)
        panics_only_if { 2 ^ 64 * 10 ^ 9 ≤ specs.time.system self.old + specs.duration.nanos duration }
    {
        *self = self.checked_add(duration).expect("overflow in a time");
    }
}

impl Sub<Duration> for SystemTime {
    type Output = SystemTime;

    ghost gives = { λ a b result. specs.time.system result + specs.duration.nanos b ≡ specs.time.system a };

    fn sub(self, duration: Duration) -> SystemTime
        panics_only_if { specs.time.system self < specs.duration.nanos duration }
    {
        self.checked_sub(duration).expect("overflow in a time")
    }
}

impl SubAssign<Duration> for SystemTime {
    ghost gives = { λ a b after. specs.time.system after + specs.duration.nanos b ≡ specs.time.system a };

    fn sub_assign(&mut self, duration: Duration)
        panics_only_if { specs.time.system self.old < specs.duration.nanos duration }
    {
        *self = self.checked_sub(duration).expect("overflow in a time");
    }
}

impl Debug for SystemTime {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.0.debug("SystemTime", f)
    }
}

/// The time that was to be earlier is later.
#[derive(Clone, Drop)]
pub struct SystemTimeError(Duration);

impl SystemTimeError {
    /// How much later it is.
    pub fn duration(&self) -> Duration
        ensures { result ≡ self.now.field-0 }
    {
        self.0
    }
}

impl Debug for SystemTimeError {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SystemTimeError").field(&self.0).finish()
    }
}

impl Display for SystemTimeError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_message("second time provided was later than self")
    }
}

impl Error for SystemTimeError {}
