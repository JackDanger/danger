// Modified by Anthropic, 2026-12-14

//! Padding and indenting text.

use crate::fmt::integer::Radix;
use crate::fmt::packed::{Count, Placing};
use crate::fmt::pieces::Takes;
use crate::fmt::{Display, Result, Write};
use crate::string::String;
use core::marker::Model;
use core::str;

/// How much fill is written at once.
const RUN: usize = 16;

/// Enough that most holes' text never has to grow.
pub(super) const GATHERED_BYTES: usize = 128;

#[derive(Clone, Copy, crate::Debug, PartialEq, Eq)]
pub enum Alignment {
    Left,
    Right,
    Center,
}

/// What follows the `:` in a hole. It takes three words, with the small fields first, since each hole copies it.
#[derive(Clone, Copy)]
pub struct Options {
    pub(super) fill: char,
    pub(super) placing: Placing,
    pub(super) has_plus: bool,
    pub(super) is_alternate: bool,
    pub(super) debug_radix: Option<Radix>,
    pub(super) width: Count,
    pub(super) precision: Count,
}

impl Options {
    #[inline]
    pub(super) fn new() -> Options
        ensures {
            specs.fmt.has_no_options result.width result.precision result.debug_radix
              (result.has_plus || result.is_alternate) ≡ true
        }
    {
        Options {
            fill: ' ',
            placing: Placing::new(),
            has_plus: false,
            is_alternate: false,
            width: Count::none(),
            precision: Count::none(),
            debug_radix: None,
        }
    }
}

/// Where one hole's text goes, with that hole's options.
#[derive(Drop)]
pub struct Formatter<'a, W = String> {
    pub(super) out: &'a mut W,
    pub(super) options: Options,
    /// How many values that `{:#?}` shows are open.
    pub(super) depth: usize,
    pub(super) is_at_line_start: bool,
}

impl<'a, W> Model for Formatter<'a, W> {
    ghost Value = { specs.fmt.Formatter W };
    ghost Formatter = {
        λ out options depth _. record {
          out = out;
          is_plain = eqb depth 0
              && specs.fmt.has_no_options options.width options.precision options.debug_radix
                  (options.has_plus || options.is_alternate);
        }
    };
}

impl<'a, W> Formatter<'a, W> {
    pub(super) fn new(out: &'a mut W, options: Options) -> Self
        ensures holds { (result.out.old ≡ out.old) × (result.out.new ≡ out.new) }
        ensures plain {
            result.is_plain
              ≡ specs.fmt.has_no_options options.width options.precision options.debug_radix
                  (options.has_plus || options.is_alternate)
        }
    {
        Formatter { out, options, depth: 0, is_at_line_start: false }
    }

    pub(crate) fn plain(out: &'a mut W) -> Self {
        Formatter::new(out, Options::new())
    }

    /// Unlike a drop, this shows what the text ends as.
    pub(super) fn close(self)
        ensures { self.out.new ≡ self.out.old }
    {
        let Formatter { out: _out, .. } = self;
    }

    pub(super) fn is_plain(&self) -> bool
        ensures { result ≡ self.now.is_plain }
    {
        let (width, precision) = (self.options.width.get(), self.options.precision.get());
        let (None, None, None) = (width, precision, self.options.debug_radix) else {
            return false;
        };
        self.depth == 0 && !self.options.has_plus && !self.options.is_alternate
    }

    pub fn fill(&self) -> char {
        self.options.fill
    }

    pub fn align(&self) -> Option<Alignment> {
        self.options.placing.alignment()
    }

    pub fn sign_plus(&self) -> bool
        ensures { self.now.is_plain ≡ true → result ≡ false }
    {
        self.options.has_plus
    }

    pub fn alternate(&self) -> bool
        ensures { self.now.is_plain ≡ true → result ≡ false }
    {
        self.options.is_alternate
    }

    pub fn sign_aware_zero_pad(&self) -> bool {
        self.options.placing.has_zero()
    }

    pub fn width(&self) -> Option<usize>
        ensures { self.now.is_plain ≡ true → result ≡ None }
    {
        self.options.width.get()
    }

    pub fn precision(&self) -> Option<usize>
        ensures { self.now.is_plain ≡ true → result ≡ None }
    {
        self.options.precision.get()
    }

    pub(super) fn debug_radix(&self) -> Radix
        ensures { self.now.is_plain ≡ true → result ≡ types.fmt-integer-Radix.Decimal }
    {
        self.options.debug_radix.unwrap_or(Radix::Decimal)
    }

    pub(super) fn options(&self) -> Options
        ensures {
            self.now.is_plain ≡ true
              → specs.fmt.has_no_options result.width result.precision result.debug_radix
                  (result.has_plus || result.is_alternate) ≡ true
        }
    {
        self.options
    }

    /// Returns the old ones.
    pub(super) fn replace_options(&mut self, options: Options) -> Options
        ensures keeps { self.new.out ≡ self.old.out }
        ensures plain {
            self.old.is_plain ≡ true
              → (specs.fmt.has_no_options result.width result.precision result.debug_radix
                  (result.has_plus || result.is_alternate) ≡ true)
                × (self.new.is_plain
                    ≡ specs.fmt.has_no_options options.width options.precision options.debug_radix
                        (options.has_plus || options.is_alternate))
        }
    {
        let old = self.options;
        self.options = options;
        old
    }

    pub fn write_fmt<A: Drop>(&mut self, arguments: A) -> Result
    where
        W: Takes<A>,
        ensures passes { W-Takes.is_faithful arguments ≡ true → specs.fmt.Passes W-Write.failed self.old self.new result }
        ensures shows {
            specs.fmt.is_stated (W-Takes.shows arguments) ≡ true
              → specs.fmt.WritesSome W-Write.written W-Write.failed (specs.fmt.Fits (W-Takes.shows arguments))
                  self.old self.new result
        }
    {
        <W as Takes<A>>::write_pieces(&arguments, self)
    }

    pub(super) fn sign(&self, is_nonnegative: bool) -> &'static str {
        match (is_nonnegative, self.options.has_plus) {
            (false, _) => "-",
            (true, true) => "+",
            (true, false) => "",
        }
    }

    fn missing(&self, count: usize) -> usize
        ensures { self.now.is_plain ≡ true → result ≡ 0 }
    {
        self.width().unwrap_or(0).saturating_sub(count)
    }

    /// This comes right after a line break.
    pub(super) fn indent(&mut self)
        ensures { self.new.out ≡ self.old.out }
    {
        self.depth = self.depth.saturating_add(1);
        self.is_at_line_start = true;
    }

    pub(super) fn outdent(&mut self)
        ensures { self.new.out ≡ self.old.out }
    {
        self.depth = self.depth.saturating_sub(1);
    }
}

impl<W: Write> Formatter<'_, W> {
    // ---- These ignore the options.

    #[inline]
    pub fn write_str(&mut self, text: &str) -> Result
        ensures { specs.fmt.Writes W-Write.written W-Write.failed text.now self.old self.new result }
    {
        if self.depth == 0 {
            return self.out.write_str(text);
        }
        self.put_each(text, text.len())
    }

    pub(crate) fn call_fmt<T: Display>(&mut self, value: &T) -> Result
        ensures {
            specs.fmt.is_stated (T-Display.shows value.now) ≡ true
              → specs.fmt.WritesSome W-Write.written W-Write.failed (specs.fmt.Fits (T-Display.shows value.now))
                  self.old self.new result
        }
    {
        let (options, depth, is_at_line_start) = (self.options, self.depth, self.is_at_line_start);
        if let Some(out) = self.out.string_for_fmt() {
            let mut f = Formatter { out, options, depth, is_at_line_start };
            let outcome = T::fmt(value, &mut f);
            self.is_at_line_start = f.is_at_line_start;
            f.close();
            return outcome;
        }

        let mut gathered = String::with_capacity(GATHERED_BYTES);
        let outcome = super::append(value, options, &mut gathered);
        self.write_any(gathered.as_str())?;
        outcome
    }

    /// The writer isn't called for an empty text.
    #[inline]
    pub(super) fn write_any(&mut self, text: &str) -> Result
        ensures { specs.fmt.Writes W-Write.written W-Write.failed text.now self.old self.new result }
    {
        if text.is_empty() {
            return Ok(());
        }
        self.write_str(text)
    }

    /// `write_str`, for an impl that leaves its words open.
    #[inline]
    pub(crate) fn write_message(&mut self, text: &str) -> Result
        ensures { specs.fmt.WritesSome W-Write.written W-Write.failed specs.fmt.message self.old self.new result }
    {
        self.write_str(text)
    }

    // ---- Padding

    /// `pad`, for such an impl.
    #[inline]
    pub(crate) fn pad_message(&mut self, text: &str) -> Result
        ensures { specs.fmt.WritesSome W-Write.written W-Write.failed specs.fmt.message self.old self.new result }
    {
        self.pad(text)
    }

    /// Writes text, cut to the precision and padded to the width. Both count characters.
    pub fn pad(&mut self, text: &str) -> Result
        ensures { specs.fmt.Writes W-Write.written W-Write.failed text.now self.old self.new result }
    {
        if let (None, None) = (self.width(), self.precision()) {
            return self.write_str(text);
        }

        let kept = match self.precision() {
            Some(most) => first_characters(text, most),
            None => text,
        };
        let after = self.pad_before(kept.chars().count(), Alignment::Left)?;
        self.write_str(kept)?;
        self.repeat(self.options.fill, after)
    }

    /// Writes a number with its sign and its padding. Only `{:#}` shows the prefix.
    pub fn pad_integral(&mut self, is_nonnegative: bool, prefix: &str, digits: &str) -> Result
        ensures {
            specs.fmt.Writes W-Write.written W-Write.failed
              (cond is_nonnegative digits.now (specs.decimal.minus ∷ digits.now))
              self.old self.new result
        }
    {
        if self.is_plain() {
            return if is_nonnegative { self.write_str(digits) } else { self.write_negative(digits) };
        }

        if self.width().is_none() & !self.options.is_alternate & !self.options.has_plus & is_nonnegative {
            return self.write_str(digits);
        }

        let sign = self.sign(is_nonnegative);
        self.pad_number(sign, if self.options.is_alternate { prefix } else { "" }, digits)
    }

    fn write_negative(&mut self, digits: &str) -> Result
        ensures {
            specs.fmt.Writes W-Write.written W-Write.failed (specs.decimal.minus ∷ digits.now)
              self.old self.new result
        }
    {
        self.write_str("-")?;
        self.write_str(digits)
    }

    pub(super) fn pad_number(&mut self, sign: &str, prefix: &str, digits: &str) -> Result
        ensures {
            specs.fmt.Writes W-Write.written W-Write.failed (sign.now ++ (prefix.now ++ digits.now))
              self.old self.new result
        }
    {
        let prefix_width = if prefix.len() == 0 { 0 } else { prefix.chars().count() };
        let count = sign.len().saturating_add(prefix_width).saturating_add(digits.len());
        let (zeros, after) = if self.sign_aware_zero_pad() {
            (self.missing(count), 0)
        } else {
            (0, self.pad_before(count, Alignment::Right)?)
        };

        self.write_any(sign)?;
        self.write_any(prefix)?;
        self.repeat('0', zeros)?;
        self.write_str(digits)?;
        self.repeat(self.options.fill, after)
    }

    /// Writes the fill that goes before `count` characters, and returns how much goes after them.
    pub(super) fn pad_before(&mut self, count: usize, default: Alignment) -> core::result::Result<usize, super::Error>
        ensures passes { specs.fmt.Passes W-Write.failed self.old self.new result }
        ensures idle { self.old.is_plain ≡ true → (self.new ≡ self.old) × (result ≡ Ok 0) }
    {
        let missing = self.missing(count);
        let before = match self.align().unwrap_or(default) {
            Alignment::Left => 0,
            Alignment::Center => missing / 2,
            Alignment::Right => missing,
        };
        self.repeat(self.options.fill, before)?;
        Ok(missing.saturating_sub(before))
    }

    pub(super) fn repeat(&mut self, character: char, mut count: usize) -> Result
        ensures passes { specs.fmt.Passes W-Write.failed self.old self.new result }
        ensures idle { count ≡ 0 → (self.new ≡ self.old) × (specs.fmt.is_ok result ≡ true) }
    {
        if count == 0 {
            return Ok(());
        }
        if self.depth == 0 && character.is_ascii() && self.out.joins_pieces() {
            return write_run(self.out, character as u8, count);
        }
        let mut buffer = [0; 4];
        let piece = character.encode_utf8(&mut buffer);
        while count > 0 {
            self.write_str(piece)?;
            count -= 1;
        }
        Ok(())
    }

    // ---- Indenting

    fn put(&mut self, character: char) -> Result
        ensures { specs.fmt.Passes W-Write.failed self.old self.new result }
    {
        let mut depth = if self.is_at_line_start { self.depth } else { 0 };
        while depth > 0 {
            self.out.write_str("    ")?;
            depth -= 1;
        }
        self.is_at_line_start = character == '\n';
        self.out.write_str(character.encode_utf8(&mut [0; 4]))
    }

    /// The first `count` characters, or as many as there are.
    fn put_each(&mut self, text: &str, mut count: usize) -> Result
        ensures { specs.fmt.Passes W-Write.failed self.old self.new result }
    {
        // Most text is part of one line, or the end of one.
        if count >= text.len() && let Some((&last, before)) = text.as_bytes().split_last() && !before.contains(&b'\n') {
            let mut depth = if self.is_at_line_start { self.depth } else { 0 };
            while depth > 0 {
                self.out.write_str("    ")?;
                depth -= 1;
            }
            self.is_at_line_start = last == b'\n';
            return self.out.write_str(text);
        }

        let mut rest = text.chars();
        while count > 0 && let Some(character) = rest.next() {
            self.put(character)?;
            count -= 1;
        }
        Ok(())
    }
}

impl<W: Write> Write for Formatter<'_, W> {
    fn write_str(&mut self, text: &str) -> Result {
        Formatter::write_str(self, text)
    }

    fn string_for_fmt(&mut self) -> Option<&mut String> {
        if self.depth == 0 { self.out.string_for_fmt() } else { None }
    }

    fn joins_pieces(&self) -> bool {
        self.depth == 0 && self.out.joins_pieces()
    }
}

/// Writing to a `String` can't fail.
impl Formatter<'_> {
    #[inline]
    pub(super) fn push_str(&mut self, text: &str)
        ensures {
            specs.fmt.Writes {Error = ⊤} (λ it. Some it) (λ _. Some false) text.now self.old self.new (Ok tt)
        }
    {
        let _ = self.write_str(text);
    }

    #[inline]
    pub(super) fn push(&mut self, character: char) {
        let _ = self.put(character);
    }
}

fn write_run<W: Write>(out: &mut W, byte: u8, mut count: usize) -> Result
    requires { byte < 0x80 }
    ensures {
        specs.fmt.is_stated (W-Write.failed out.old) ≡ true
          → specs.fmt.Reports (W-Write.failed out.new) result
            × (specs.fmt.is_ok result ≡ true
              → specs.fmt.Appends W-Write.written (specs.str.repeated count [ byte ]) out.old out.new)
    }
{
    let run = [byte; RUN];
    while count > 0 {
        let len = if count < RUN { count } else { RUN };
        out.write_str(unsafe { str::from_utf8_unchecked(run.as_slice().split_at(len).0) })?;
        count -= len;
    }
    Ok(())
}

/// This many, or as many as there are.
fn first_characters(text: &str, count: usize) -> &str {
    match text.char_indices().nth(count) {
        Some((end, _)) => text.split_at(end).0,
        None => text,
    }
}
