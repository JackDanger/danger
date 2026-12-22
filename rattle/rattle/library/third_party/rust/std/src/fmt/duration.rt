// Modified by Anthropic, 2026-12-14

//! Showing a `Duration`, and the error in making one.

use core::time::{Duration, TryFromFloatSecsError};
use crate::fmt::float::plain::write_zeros;
use crate::fmt::formatter::Options;
use crate::fmt::integer::{self, Radix, wide};
use crate::fmt::{self, Alignment, Debug, Formatter};

/// In the largest unit that fits, such as `1.5s` or `20ms`.
pub(super) fn show(duration: Duration, f: &mut Formatter<'_>) -> fmt::Result
    ensures { specs.fmt.Shows specs.fmt.message f.old f.new result }
{
    let (secs, nanos) = (duration.as_secs(), duration.subsec_nanos());
    let (number, unit) = if secs > 0 {
        (Decimal { whole: secs, carry: 0, fraction: nanos, places: 9 }, "s")
    } else if nanos >= 1_000_000 {
        (Decimal { whole: (nanos / 1_000_000) as u64, carry: 0, fraction: nanos % 1_000_000, places: 6 }, "ms")
    } else if nanos >= 1_000 {
        (Decimal { whole: (nanos / 1_000) as u64, carry: 0, fraction: nanos % 1_000, places: 3 }, "µs")
    } else {
        (Decimal { whole: nanos as u64, carry: 0, fraction: 0, places: 0 }, "ns")
    };
    let number = match f.precision() {
        Some(precision) => number.rounded(precision),
        None => number.trimmed(),
    };
    let (sign, places) = (f.sign(true), f.precision().unwrap_or(number.places));

    // Unlike `Formatter::pad`, this doesn't cut the text at the precision.
    let after = match f.width() {
        Some(_) => {
            let around = sign.len().saturating_add(unit.chars().count());
            f.pad_before(number.len(places).saturating_add(around), Alignment::Left)?
        }
        None => 0,
    };
    f.write_any(sign)?;
    let outer = f.replace_options(Options::new());
    let outcome = number.show(places, f);
    f.replace_options(outer);
    outcome?;
    f.write_str(unit)?;
    f.repeat(f.fill(), after)
}

/// `whole` and `carry` before the point, and `fraction` in `places` digits after it.
#[derive(Clone, Copy)]
struct Decimal {
    whole: u64,
    carry: u64,
    fraction: u32,
    places: usize,
}

impl Decimal {
    /// It ends at its last digit that isn't 0.
    fn trimmed(mut self) -> Decimal {
        while self.places > 0 && self.fraction % 10 == 0 {
            self.fraction /= 10;
            self.places -= 1;
        }
        self
    }

    /// A tie goes to an even digit.
    fn rounded(mut self, precision: usize) -> Decimal {
        let (mut last, mut is_tie) = (0, true);
        while self.places > precision {
            is_tie = is_tie && last == 0;
            last = self.fraction % 10;
            self.fraction /= 10;
            self.places -= 1;
        }
        let is_odd = if self.places == 0 { self.whole % 2 == 1 } else { self.fraction % 2 == 1 };
        if last < 5 || last == 5 && is_tie && !is_odd {
            return self;
        }

        self.fraction += 1;
        if digit_count(self.fraction as u64) > self.places {
            (self.carry, self.fraction) = (1, 0);
        }
        self
    }

    /// How many characters it takes with that many places.
    fn len(self, places: usize) -> usize {
        // The greatest `u64` has as many digits as the number after it.
        let whole = digit_count(self.whole.saturating_add(self.carry));
        if places == 0 { whole } else { whole.saturating_add(1).saturating_add(places) }
    }

    /// Zeros follow its own places. The formatter has no options.
    fn show(self, places: usize, f: &mut Formatter<'_>) -> fmt::Result
        ensures { specs.fmt.Shows specs.fmt.message f.old f.new result }
    {
        wide::show(f, true, self.whole as u128 + self.carry as u128, Radix::Decimal)?;
        if places == 0 {
            return Ok(());
        }
        f.write_str(".")?;
        if self.places > 0 {
            write_zeros(f, self.places.saturating_sub(digit_count(self.fraction as u64)))?;
            integer::show(f, true, self.fraction as u64, Radix::Decimal)?;
        }
        write_zeros(f, places.saturating_sub(self.places))
    }
}

fn digit_count(number: u64) -> usize {
    match number.checked_ilog10() {
        Some(place) => (place as usize).saturating_add(1),
        None => 1,
    }
}

#[partial]
pub(super) fn debug_error(error: &TryFromFloatSecsError, f: &mut Formatter<'_>) -> fmt::Result {
    let kind = if error.is_negative() { Kind::Negative } else { Kind::OverflowOrNan };
    f.debug_struct("TryFromFloatSecsError").field("kind", &kind).finish()
}

#[derive(Clone, Copy, Debug)]
enum Kind {
    Negative,
    OverflowOrNan,
}

pub(super) fn message(error: &TryFromFloatSecsError) -> &'static str {
    if error.is_negative() {
        "cannot convert float seconds to Duration: value is negative"
    } else {
        "cannot convert float seconds to Duration: value is either too big or NaN"
    }
}
