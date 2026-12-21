// Modified by Anthropic, 2026-12-14

//! Showing the errors of conversions and parsing.

use core::array::TryFromSliceError;
use core::convert::Infallible;
use core::num::{FloatErrorKind, FpCategory, IntErrorKind, ParseFloatError, ParseIntError, TryFromIntError};
use core::str::Utf8Error;
use crate::fmt::{Debug, Display, Error, Formatter, Result};
use crate::string::FromUtf8Error;

impl Display for Error {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message("an error occurred when formatting an argument")
    }
}

impl Display for Infallible {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_message("Infallible")
    }
}

impl Debug for Infallible {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("Infallible")
    }
}

impl Display for TryFromIntError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message(message(self.kind()))
    }
}

impl Debug for TryFromIntError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("TryFromIntError").field(self.kind()).finish()
    }
}

impl Display for TryFromSliceError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message("could not convert slice to array")
    }
}

impl Debug for TryFromSliceError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("TryFromSliceError").field(&()).finish()
    }
}

impl Display for ParseFloatError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message(match self.kind() {
            FloatErrorKind::Empty => "cannot parse float from empty string",
            FloatErrorKind::Invalid => "invalid float literal",
        })
    }
}

impl Debug for ParseFloatError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("ParseFloatError").field("kind", self.kind()).finish()
    }
}

impl Debug for FloatErrorKind {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(match self {
            FloatErrorKind::Empty => "Empty",
            FloatErrorKind::Invalid => "Invalid",
        })
    }
}

impl Debug for FpCategory {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(match self {
            FpCategory::Nan => "Nan",
            FpCategory::Infinite => "Infinite",
            FpCategory::Zero => "Zero",
            FpCategory::Subnormal => "Subnormal",
            FpCategory::Normal => "Normal",
        })
    }
}

fn message(kind: &IntErrorKind) -> &'static str {
    match kind {
        IntErrorKind::Empty => "cannot parse integer from empty string",
        IntErrorKind::InvalidDigit => "invalid digit found in string",
        IntErrorKind::PosOverflow => "number too large to fit in target type",
        IntErrorKind::NegOverflow => "number too small to fit in target type",
        IntErrorKind::Zero => "number would be zero for non-zero type",
    }
}

impl Display for ParseIntError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message(message(self.kind()))
    }
}

impl Debug for ParseIntError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("ParseIntError").field("kind", self.kind()).finish()
    }
}

impl Debug for IntErrorKind {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(match self {
            IntErrorKind::Empty => "Empty",
            IntErrorKind::InvalidDigit => "InvalidDigit",
            IntErrorKind::PosOverflow => "PosOverflow",
            IntErrorKind::NegOverflow => "NegOverflow",
            IntErrorKind::Zero => "Zero",
        })
    }
}

impl Display for Utf8Error {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let start = self.valid_up_to();
        match self.error_len() {
            Some(len) => crate::write!(f, "invalid utf-8 sequence of {len} bytes from index {start}"),
            None => crate::write!(f, "incomplete utf-8 byte sequence from index {start}"),
        }
    }
}

impl Debug for Utf8Error {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let (start, len) = (self.valid_up_to(), self.error_len());
        f.debug_struct("Utf8Error").field("valid_up_to", &start).field("error_len", &len).finish()
    }
}

impl Display for FromUtf8Error {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Display::fmt(&self.utf8_error(), f)
    }
}

impl Debug for FromUtf8Error {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let (bytes, error) = (self.as_bytes(), self.utf8_error());
        f.debug_struct("FromUtf8Error").field("bytes", &bytes).field("error", &error).finish()
    }
}
