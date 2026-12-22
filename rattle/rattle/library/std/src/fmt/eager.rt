// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `format!` and the macros that panic build. It calls no `dyn`, so it can be total.

use crate::fmt::formatter::Options;
use crate::fmt::integer::Radix;
use crate::fmt::pieces::{ByBinary, ByDebug, ByLowerExp, ByLowerHex, ByOctal, ByPointer, ByUpperExp, ByUpperHex};
use crate::fmt::{Binary, Debug, Display, Formatter, LowerExp, LowerHex, Octal, Pointer, Result, UpperExp, UpperHex};
use crate::string::String;
use core::marker::Model;

pub use crate::fmt::Alignment;

/// A format string whose holes are filled. That happens when it is made, and not when it is written.
#[derive(Drop)]
pub struct Arguments<'a> {
    /// The text up to the end of the latest hole, and the text after it.
    shown: String,
    rest: &'a str,
    /// Those of the next hole.
    options: Options,
    /// Nothing is shown after an error.
    result: Result,
}

impl<'a> Model for Arguments<'a> {
    ghost Value = { specs.fmt.Arguments };
    ghost Arguments = {
        λ shown rest options result. record {
          text = shown ++ rest.now;
          is_ok = specs.fmt.is_ok result;
          is_plain = specs.fmt.has_no_options options.width options.precision options.debug_radix
              (options.has_plus || options.is_alternate);
        }
    };
}

/// Each of these fills a hole by one of the traits. `after` is the text up to the next hole.
impl<'a> Arguments<'a> {
    pub fn display<T: Display>(mut self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-Display.shows value.now) after.now self result }
    {
        if let Err(_) = self.result {
            return self;
        }
        self.shown.push_str(self.rest);
        let outcome = super::append(value, self.options, &mut self.shown);

        self.rest = if let Ok(()) = outcome { after } else { "" };
        self.options = Options::new();
        self.result = outcome;
        self
    }

    pub fn debug<T: Debug>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-Debug.shows.text value.now) after.now self result }
    {
        self.display(&ByDebug { value }, after)
    }

    pub fn binary<T: Binary>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-Binary.shows value.now) after.now self result }
    {
        self.display(&ByBinary { value }, after)
    }

    pub fn octal<T: Octal>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-Octal.shows value.now) after.now self result }
    {
        self.display(&ByOctal { value }, after)
    }

    pub fn lower_hex<T: LowerHex>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-LowerHex.shows value.now) after.now self result }
    {
        self.display(&ByLowerHex { value }, after)
    }

    pub fn upper_hex<T: UpperHex>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-UpperHex.shows value.now) after.now self result }
    {
        self.display(&ByUpperHex { value }, after)
    }

    pub fn lower_exp<T: LowerExp>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-LowerExp.shows value.now) after.now self result }
    {
        self.display(&ByLowerExp { value }, after)
    }

    pub fn upper_exp<T: UpperExp>(self, value: &T, after: &'a str) -> Self
        ensures { specs.fmt.Fills (T-UpperExp.shows value.now) after.now self result }
    {
        self.display(&ByUpperExp { value }, after)
    }

    pub fn pointer<T: Pointer>(self, value: &T, after: &'a str) -> Self {
        self.display(&ByPointer { value }, after)
    }
}

impl<'a> Arguments<'a> {
    /// It is public only for `eager_args!`, which calls a hole's options before it fills the hole.
    #[inline]
    pub fn new(start: &'a str) -> Self
        ensures { (result.is_ok ≡ true) × (result.is_plain ≡ true) × (result.text ≡ start.now) }
    {
        Arguments { shown: String::new(), rest: start, options: Options::new(), result: Ok(()) }
    }
}

/// Defines the methods that set the next hole's options.
macro_rules! option_methods {
    ($type:ty, [$($receiver:tt)*] -> $result:ty $(, $keeps:path)?) => {
        impl $type {
            #[inline]
            pub fn align($($receiver)* self, fill: char, alignment: Alignment) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.options.fill = fill;
                self.options.placing = self.options.placing.with_alignment(alignment);
                self
            }

            #[inline]
            pub fn flags($($receiver)* self, has_plus: bool, is_alternate: bool, has_zero: bool) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.options.has_plus = has_plus;
                self.options.is_alternate = is_alternate;
                self.options.placing = self.options.placing.with_zero(has_zero);
                self
            }

            #[inline]
            pub fn width($($receiver)* self, width: usize) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.options.width = crate::fmt::packed::Count::of(width);
                self
            }

            #[inline]
            pub fn width_from($($receiver)* self, width: &usize) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.width(*width)
            }

            #[inline]
            pub fn precision($($receiver)* self, precision: usize) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.options.precision = crate::fmt::packed::Count::of(precision);
                self
            }

            #[inline]
            pub fn precision_from($($receiver)* self, precision: &usize) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.precision(*precision)
            }

            #[inline]
            pub fn in_lower_hex($($receiver)* self) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.options.debug_radix = Some(Radix::LowerHex);
                self
            }

            #[inline]
            pub fn in_upper_hex($($receiver)* self) -> $result
                $(ensures { $keeps Self self result })?
            {
                self.options.debug_radix = Some(Radix::UpperHex);
                self
            }
        }
    };
}

pub(super) use option_methods;

option_methods!(Arguments<'_>, [mut] -> Self, specs::Fmt::KeepsOutcome);

impl<'a> Arguments<'a> {
    /// The text up to any error.
    pub(crate) fn finish(self) -> (String, Result)
        ensures { (result.0 ≡ self.text) × (specs.fmt.is_ok result.1 ≡ self.is_ok) }
    {
        let Arguments { mut shown, rest, options: _, result } = self;
        shown.push_str(rest);
        (shown, result)
    }
}

/// It panics if an impl returned an error.
pub fn format(arguments: Arguments<'_>) -> String
    ensures { result ≡ arguments.text }
    panics_only_if { arguments.is_ok ≡ false }
{
    let (text, result) = arguments.finish();
    if let Err(_) = result {
        super::impl_failed();
    }
    text
}

/// `format!("{}", value)`, with less to set up.
pub(crate) fn spell<T: Display>(value: &T) -> String
    ensures { specs.fmt.Fits (T-Display.shows value.now) result }
    total_if { specs.ending.Ends (T-Display.fmt-total_if this-call) }
    panics_only_if {
        specs.ending.Panics (T-Display.fmt-allows this-call) ⊎ (specs.fmt.is_stated (T-Display.shows value.now) ≡ false)
    }
{
    let mut text = String::new();
    if let Err(_) = super::append(value, Options::new(), &mut text) {
        super::impl_failed();
    }
    text
}

impl Display for Arguments<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.push_str(self.shown.as_str());
        f.push_str(self.rest);
        self.result
    }
}
