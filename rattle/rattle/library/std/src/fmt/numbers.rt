// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Showing integers and floats.

use crate::fmt::float::{self, Float, Notation};
use crate::fmt::integer::{self, Radix, show, show_signed, wide};
use crate::fmt::{Binary, Debug, Display, Formatter, LowerExp, LowerHex, Octal, Result, UpperExp, UpperHex, Write};

macro_rules! in_bits {
    ($type:ty, $text:path, |$value:ident, $f:ident, $radix:ident| $show:expr) => {
        in_bits! {
            $type, $text, |$value, $f, $radix| $show,
            Binary false 1, Octal false 3, LowerHex false 4, UpperHex true 4
        }
    };
    (
        $type:ty, $text:path, |$value:ident, $f:ident, $radix:ident| $show:expr,
        $($name:ident $is_upper:literal $bits:literal),+
    ) => {$(
        impl $name for $type {
            ghost shows = { λ n. Some ( $text (specs.writing.in_bits $is_upper $bits ) n) };

            fn fmt(&self, $f: &mut Formatter<'_>) -> Result {
                let ($value, $radix) = (*self, Radix::$name);
                $show
            }
        }
    )+};
}

macro_rules! integers {
    ($($unsigned:ident $signed:ident),*) => {$(
        in_bits!($unsigned, specs::Fmt::unsigned, |value, f, radix| show(f, true, value as u64, radix));
        in_bits!($signed, specs::Fmt::signed, |value, f, radix| {
            show_signed(f, value as i64, !(0 as $unsigned) as u64, radix)
        });
    )*};
}

integers!(u8 i8, u16 i16, u32 i32, u64 i64, usize isize);
in_bits!(u128, specs::Fmt::unsigned, |value, f, radix| wide::show(f, true, value, radix));
in_bits!(i128, specs::Fmt::signed, |value, f, radix| wide::show_signed(f, value, !0, radix));

macro_rules! decimals {
    ($module:ident, $magnitude:ident, $value:ident: $($unsigned:ident $signed:ident),*) => {$(
        impl Display for $unsigned {
            ghost shows = { λ n. Some (specs.fmt.exactly (specs.decimal.of_natural n)) };

            fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                $module::show(f, true, *self as $magnitude, Radix::Decimal)
            }

            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                $module::show(f, true, *self as $magnitude, Radix::Decimal)
            }
        }

        impl Display for $signed {
            ghost shows = { λ n. Some (specs.fmt.exactly (specs.decimal.of_integer n)) };

            fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
                $module::show_signed(f, *self as $value, 0, Radix::Decimal)
            }

            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                $module::show_signed(f, *self as $value, 0, Radix::Decimal)
            }
        }

        impl Debug for $unsigned {
            ghost fmt_gives = { specs.debug.Gives specs.debug.natural };
            ghost shows = { specs.debug.stated specs.debug.natural };

            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                let radix = f.debug_radix();
                $module::show(f, true, *self as $magnitude, radix)
            }
        }

        impl Debug for $signed {
            ghost fmt_gives = { specs.debug.Gives specs.debug.integer };
            ghost shows = { specs.debug.stated specs.debug.integer };

            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                let radix = f.debug_radix();
                $module::show_signed(f, *self as $value, !(0 as $unsigned) as $magnitude, radix)
            }
        }
    )*};
}

decimals!(integer, u64, i64: u8 i8, u16 i16, u32 i32, u64 i64, usize isize);
decimals!(wide, u128, i128: u128 i128);

impl Display for f32 {
    ghost shows = {
        λ it. Some (specs.fmt.exactly (specs.float_digits.text specs.float_digits.binary32 (specs.bits.of_f32 it)))
    };

    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
        float::show_f32(f, *self)
    }

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        float::show_f32(f, *self)
    }
}

impl Debug for f32 {
    ghost fmt_gives = { specs.debug.Gives specs.debug.anything };
    ghost shows = { specs.debug.stated specs.debug.anything };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Float::Single(*self).show(f, Notation::Debug)
    }
}

impl Display for f64 {
    ghost shows = {
        λ it. Some (specs.fmt.exactly (specs.float_digits.text specs.float_digits.binary64 (specs.f64.to_bits it)))
    };

    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
        float::show_f64(f, *self)
    }

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        float::show_f64(f, *self)
    }
}

impl Debug for f64 {
    ghost fmt_gives = { specs.debug.Gives specs.debug.anything };
    ghost shows = { specs.debug.stated specs.debug.anything };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Float::Double(*self).show(f, Notation::Debug)
    }
}

macro_rules! with_exponent {
    ($($name:ident $float:ident $variant:ident $marker:literal),*) => {$(
        impl $name for $float {
            ghost shows = { λ _. Some λ _. ⊤ };

            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                Float::$variant(*self).show(f, Notation::Exponent($marker))
            }
        }
    )*};
}

with_exponent!(LowerExp f32 Single 'e', LowerExp f64 Double 'e', UpperExp f32 Single 'E', UpperExp f64 Double 'E');
