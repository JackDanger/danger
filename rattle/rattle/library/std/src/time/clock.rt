// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Linux's clocks, and its forms of a time.

use core::time::Duration;
use crate::fmt::{self, Formatter};
use crate::io;
use crate::os::fd::checked;
use crate::os::linux;

const CLOCK_REALTIME: u32 = 0;
const CLOCK_MONOTONIC: u32 = 1;

const SIGN_BIT: u64 = 0x8000_0000_0000_0000;

/// A clock's reading, which may be before its zero.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Reading {
    secs: i64,
    nanos: u32,
}

impl Reading {
    pub(super) const ZERO: Reading = Reading { secs: 0, nanos: 0 };

    #[inline]
    pub(super) fn new(secs: i64, nanos: u64) -> Reading {
        Reading::at(Reading { secs, nanos: 0 }.offset().saturating_add(Duration::from_nanos(nanos)))
    }

    /// The whole seconds, and the nanoseconds after them.
    #[inline]
    pub(super) fn parts(self) -> (i64, u32) {
        (self.secs, self.nanos)
    }

    /// How long it is after the earliest reading.
    fn offset(self) -> Duration
        ensures { specs.duration.nanos result ≡ specs.time.place self }
    {
        let whole = Duration::from_secs(self.secs.cast_unsigned().wrapping_add(SIGN_BIT));
        whole.saturating_add(Duration::from_nanos(self.nanos as u64))
    }

    fn at(offset: Duration) -> Reading
        ensures { specs.time.place result ≡ specs.duration.nanos offset }
    {
        Reading { secs: offset.as_secs().wrapping_add(SIGN_BIT).cast_signed(), nanos: offset.subsec_nanos() }
    }

    pub(super) fn since(self, earlier: Reading) -> Option<Duration>
        ensures { specs.time.IsBetween (specs.time.place earlier) (specs.time.place self) result }
    {
        self.offset().checked_sub(earlier.offset())
    }

    pub(super) fn checked_add(self, duration: Duration) -> Option<Reading>
        ensures { specs.time.IsLater specs.time.place (specs.time.place self) duration result }
    {
        Some(Reading::at(self.offset().checked_add(duration)?))
    }

    pub(super) fn checked_sub(self, duration: Duration) -> Option<Reading>
        ensures { specs.time.IsEarlier specs.time.place (specs.time.place self) duration result }
    {
        Some(Reading::at(self.offset().checked_sub(duration)?))
    }

    #[partial]
    #[unconfined]
    pub(super) fn now(is_monotonic: bool) -> Reading
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock is_monotonic) io.old) io.log }
        ensures io { specs.time.Reads is_monotonic io.old io.new λ now. specs.time.place result ≡ now }
    {
        let mut bytes = [0; 16];
        let answer = if is_monotonic {
            linux::clock_gettime(CLOCK_MONOTONIC, &mut bytes)
        } else {
            linux::clock_gettime(CLOCK_REALTIME, &mut bytes)
        };
        if answer != 0 {
            abort();
        }
        Reading::decode(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(super) fn try_monotonic() -> io::Result<Reading> {
        let mut bytes = [0; 16];
        checked(linux::clock_gettime(CLOCK_MONOTONIC, &mut bytes))?;
        Ok(Reading::decode(bytes))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(super) fn try_realtime() -> io::Result<Reading>
        always io { specs.io.Own (specs.linux.Appends (specs.control.clock false) io.old) io.log }
        ensures io { specs.time.Asks false io.old io.new λ now. specs.time.at_if_ok specs.time.place result ≡ now }
    {
        let mut bytes = [0; 16];
        checked(linux::clock_gettime(CLOCK_REALTIME, &mut bytes))?;
        Ok(Reading::decode(bytes))
    }

    /// Linux keeps the nanoseconds below a second.
    fn decode(bytes: [u8; 16]) -> Reading
        ensures { result ≡ specs.time.decoded bytes }
    {
        let [a, b, c, d, e, f, g, h, i, j, k, l, _, _, _, _] = bytes;
        Reading { secs: i64::from_le_bytes([a, b, c, d, e, f, g, h]), nanos: u32::from_le_bytes([i, j, k, l]) }
    }

    #[partial]
    pub(super) fn debug(self, name: &str, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct(name).field("tv_sec", &self.secs).field("tv_nsec", &self.nanos).finish()
    }
}

/// A `timespec`, whose fraction is in nanoseconds, or a `timeval`, whose fraction is in microseconds.
/// It has at most `i64::MAX` seconds.
pub(crate) fn encoded(secs: u64, fraction: u32) -> [u8; 16] {
    let secs = if secs < SIGN_BIT { secs } else { !SIGN_BIT };
    let [a, b, c, d, e, f, g, h] = secs.to_le_bytes();
    let [i, j, k, l] = fraction.to_le_bytes();
    [a, b, c, d, e, f, g, h, i, j, k, l, 0, 0, 0, 0]
}
