// Modified by Anthropic, 2026-12-14

//! Formatting values as text.
//!
//! `write!` and the macros that print pass each piece on as they go. `format!` fills a `String`.

mod builders;
pub mod derived;
pub mod eager;
mod duration;
mod errors;
mod float;
mod formatter;
mod functions;
mod integer;
mod iterators;
mod numbers;
mod packed;
mod pointers;
mod quoted;
pub mod pieces;
pub mod printing;
mod text;
mod slices;
mod targets;
mod values;
mod wrappers;

pub use builders::{DebugList, DebugMap, DebugSet, DebugStruct, DebugTuple};
pub use formatter::{Alignment, Formatter};
pub use functions::{FromFn, from_fn, write};
pub use pieces::format;
pub use pointers::Pointer;
pub(crate) use eager::spell;
pub(crate) use quoted::show_inside;
pub use crate::Debug;
use core::alloc::Allocator;
use core::cell::{BorrowError, BorrowMutError, Cell, OnceCell, RefCell};
use core::char::{CaseMapping, is_escaped};
use core::cmp::{Ordering, Reverse};
use core::ops::{
    Bound, Range, RangeBounds, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive,
};
use core::simd::{LaneCount, Lanes, Mask, MaskLanes, Simd, SupportedLaneCount};
use core::sync::atomic::{self, Atomic};
use core::time::{Duration, TryFromFloatSecsError};
use crate::object::{MutDyn, RefDyn};
use crate::string::String;
use crate::vec::Vec;
use integer::{Radix, show};
use pieces::Takes;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Error;

/// What `format_args!`'s value coerces to. That forgets what it `shows`.
pub type Arguments<'a> = &'a dyn pieces::AnyArguments;

pub type Result = core::result::Result<(), Error>;

/// `{}`. An impl has to give one of the two methods, and total code needs it to give `fmt`.
#[default_in_dyn]
pub trait Display {
    /// What holds of the bytes that a plain `{}` writes, if the impl says.
    ghost shows: { Self → Option specs.fmt.Text } = { λ _. None };

    /// Writes to a `String`. A `dyn` calls this one.
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result
        ensures {
            elim (shows self.now) [
                None ↦ ⊤
              | Some text ↦ specs.fmt.WritesSome (λ it. Some it) (λ _. Some false) text f.old f.new result
            ]
        }
    {
        self.fmt_to(f)
    }

    /// The same, for any writer. By default it calls `fmt`. A total default can't pass `self` to `call_fmt`.
    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result
        ensures {
            elim (shows self.now) [
                None ↦ ⊤
              | Some text ↦ specs.fmt.WritesSome W-Write.written W-Write.failed text f.old f.new result
            ]
        }
    {
        let (options, depth, is_at_line_start) = (f.options, f.depth, f.is_at_line_start);
        if let Some(out) = f.out.string_for_fmt() {
            let mut inner = Formatter {
                out,
                options,
                depth,
                is_at_line_start,
            };
            let outcome = self.fmt(&mut inner);
            f.is_at_line_start = inner.is_at_line_start;
            inner.close();
            return outcome;
        }

        let mut gathered = String::with_capacity(formatter::GATHERED_BYTES);
        let mut inner = Formatter::new(&mut gathered, options);
        let outcome = self.fmt(&mut inner);
        inner.close();
        f.write_any(gathered.as_str())?;
        outcome
    }
}

/// `Write::write_fmt`, for a caller that can't depend on the writer's other methods.
#[inline]
pub(crate) fn write_fmt<W: Write + Takes<A>, A: Drop>(out: &mut W, arguments: A) -> Result
    ensures passes {
        W-Takes.is_faithful arguments ≡ true → specs.fmt.is_stated (W-Write.failed out.old) ≡ true
          → specs.fmt.Reports (W-Write.failed out.new) result
    }
    total_if {
        specs.ending.Ends (W-Takes.write_pieces-total_if this-call) × ((it : A) → A-Drop.drop-total_if this-call it)
    }
    panics_only_if {
        specs.ending.Panics (W-Takes.write_pieces-allows this-call) ⊎ ((it : A) × A-Drop.drop-allows this-call it panic)
    }
{
    let mut f = Formatter::new(out, formatter::Options::new());
    let outcome = <W as Takes<A>>::write_pieces(&arguments, &mut f);
    f.close();
    outcome
}

/// Panics at an error that no writer caused.
#[inline(never)]
pub(crate) fn impl_failed() -> !
    ensures { ⊥ }
    panics_only_if { ⊤ }
{
    core::panicking::abort("a formatting impl returned an error")
}

fn append<T: Display>(value: &T, options: formatter::Options, out: &mut String) -> Result
    ensures {
        specs.fmt.is_stated (T-Display.shows value.now) ≡ true
          → (specs.fmt.is_ok result ≡ true)
            × (specs.fmt.has_no_options options.width options.precision options.debug_radix
                (options.has_plus || options.is_alternate)
                ≡ true
              → (bytes : List ℕ) × specs.fmt.Fits (T-Display.shows value.now) bytes × (out.new ≡ out.old ++ bytes))
    }
    total_if { specs.ending.Ends (T-Display.fmt-total_if this-call) }
    panics_only_if { specs.ending.Panics (T-Display.fmt-allows this-call) }
{
    let mut f = Formatter::new(out, options);
    let outcome = T::fmt(value, &mut f);
    f.close();
    outcome
}

/// `{:?}`
#[default_in_dyn]
pub trait Debug {
    /// How `fmt` relates the formatter before it, its result and the formatter after.
    ghost fmt_gives: { specs.debug.Giving Self types.fmt-Error } = { λ _ _ _ _. ⊤ };
    /// What holds of the bytes that a plain `{:?}` writes, if the impl says.
    ghost shows: { specs.debug.Stated fmt_gives } = { specs.debug.unstated fmt_gives };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result
        ensures { fmt_gives self.now f.old result f.new };
}

macro_rules! notations {
    ($($name:ident)*) => {$(
        #[default_in_dyn]
        pub trait $name {
            ghost shows: { Self → Option specs.fmt.Text } = { λ _. None };

            fn fmt(&self, f: &mut Formatter<'_>) -> Result
                ensures {
                    elim (shows self.now) [
                        None ↦ ⊤
                      | Some text ↦ specs.fmt.WritesSome (λ it. Some it) (λ _. Some false) text f.old f.new result
                    ]
                };
        }
    )*};
}

// `{:b}`, `{:o}`, `{:x}`, `{:X}`, `{:e}` and `{:E}`
notations!(Binary Octal LowerHex UpperHex LowerExp UpperExp);

/// Where `write!` can send text.
#[lang = "fmt_write"]
pub trait Write {
    /// Whether a write has failed, if the impl says. Otherwise it says nothing at all.
    ghost failed: { Self → Option Bool } = { λ _. None };
    /// The text that it holds or has passed on, if the impl says.
    ghost written: { Self → Option (List ℕ) } = { λ _. None };

    fn write_str(&mut self, text: &str) -> Result
        ensures {
            elim (failed self.old) [
                None ↦ ⊤
              | Some _ ↦ specs.fmt.Reports (failed self.new) result
                    × (specs.fmt.is_ok result ≡ true → specs.fmt.Appends written text.now self.old self.new)
            ]
        };

    fn write_char(&mut self, character: char) -> Result {
        self.write_str(character.encode_utf8(&mut [0; 4]))
    }

    /// A `fmt` can write only to a `String`. A writer that appends to one lends it here, and any other is given that
    /// `fmt`'s text afterwards.
    fn string_for_fmt(&mut self) -> Option<&mut String>
        ensures {
            elim (failed self.old) [
                None ↦ ⊤
              | Some _ ↦ (specs.fmt.is_stated (failed self.new) ≡ true)
                    × specs.fmt.Lends (written self.old) result (written self.new)
            ]
        }
    {
        None
    }

    /// Whether nothing shows how its text was cut into pieces, so that padding may come in long ones.
    fn joins_pieces(&self) -> bool {
        false
    }

    /// It takes more than an `Arguments`, so that `format_args!`'s value keeps what it `shows`.
    #[inline]
    final fn write_fmt<A: Drop>(&mut self, arguments: A) -> Result
    where
        Self: Takes<A>,
        ensures shows {
            specs.fmt.is_stated (Self-Takes.shows arguments) ≡ true → specs.fmt.is_ok result ≡ true
              → specs.fmt.is_stated (Self-Write.failed self.old) ≡ true
              → specs.fmt.AppendsSome Self-Write.written (specs.fmt.Fits (Self-Takes.shows arguments)) self.old self.new
        }
        ensures passes {
            Self-Takes.is_faithful arguments ≡ true → specs.fmt.is_stated (Self-Write.failed self.old) ≡ true
              → specs.fmt.Reports (Self-Write.failed self.new) result
        }
    {
        if let Some(text) = <Self as Takes<A>>::whole_text(&arguments) {
            return self.write_str(text);
        }
        let mut f = Formatter::new(self, formatter::Options::new());
        let outcome = f.write_fmt(arguments);
        f.close();
        outcome
    }
}

// `core::object` explains these twins.

pub trait DynDisplay {
    fn fmt(this: RefDyn<'_, Self>, f: &mut Formatter<'_>) -> Result;
}

pub trait DynDebug {
    fn fmt(this: RefDyn<'_, Self>, f: &mut Formatter<'_>) -> Result;
}

pub trait DynWrite {
    fn write_str(this: MutDyn<'_, Self>, text: &str) -> Result;
    fn write_char(this: MutDyn<'_, Self>, character: char) -> Result;
}

impl Write for String {
    ghost failed = { λ _. Some false };
    ghost written = { λ it. Some it };

    #[inline]
    fn write_str(&mut self, text: &str) -> Result {
        self.push_str(text);
        Ok(())
    }

    #[inline]
    fn write_char(&mut self, character: char) -> Result {
        self.push(character);
        Ok(())
    }

    #[inline]
    fn string_for_fmt(&mut self) -> Option<&mut String> {
        Some(self)
    }

    #[inline]
    fn joins_pieces(&self) -> bool {
        true
    }
}

impl<W: Write> Write for &mut W {
    fn write_str(&mut self, text: &str) -> Result {
        W::write_str(*self, text)
    }

    fn write_char(&mut self, character: char) -> Result {
        W::write_char(*self, character)
    }

    fn string_for_fmt(&mut self) -> Option<&mut String> {
        W::string_for_fmt(*self)
    }

    fn joins_pieces(&self) -> bool {
        W::joins_pieces(&**self)
    }
}

// ---- Text and words

impl Display for &str {
    ghost shows = { λ it. Some (specs.fmt.exactly it.now) };

    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
        f.pad(*self)
    }

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad(*self)
    }
}

impl Debug for &str {
    ghost fmt_gives = { specs.debug.Gives λ (it : Self). specs.debug.text it.now };
    ghost shows = { specs.debug.stated λ (it : Self). specs.debug.text it.now };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        quoted::show(f, *self)
    }
}

impl Display for String {
    ghost shows = { λ it. Some (specs.fmt.exactly it) };

    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
        f.pad(self.as_str())
    }

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad(self.as_str())
    }
}

impl Debug for String {
    ghost fmt_gives = { specs.debug.Gives specs.debug.text };
    ghost shows = { specs.debug.stated specs.debug.text };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Debug::fmt(&self.as_str(), f)
    }
}

impl Display for char {
    ghost shows = { λ c. Some (specs.fmt.exactly (specs.utf8.encode c)) };

    fn fmt_to<W: Write>(&self, f: &mut Formatter<'_, W>) -> Result {
        f.pad(self.encode_utf8(&mut [0; 4]))
    }

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad(self.encode_utf8(&mut [0; 4]))
    }
}

impl Debug for char {
    ghost fmt_gives = { specs.debug.Gives λ (c : Self). Some (specs.debug.character c) };
    ghost shows = { specs.debug.stated λ (c : Self). Some (specs.debug.character c) };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("'")?;
        escape(f, *self, '\'')?;
        f.write_str("'")
    }
}

/// Writes a character as it would be in a literal between these quotes.
pub(crate) fn escape(f: &mut Formatter<'_>, character: char, quote: char) -> Result
    requires { quote < 0x80 }
    ensures { specs.fmt.Shows (specs.debug.escaped quote character) f.old f.new result }
{
    match character {
        '\0' => f.write_str("\\0"),
        '\t' => f.write_str("\\t"),
        '\n' => f.write_str("\\n"),
        '\r' => f.write_str("\\r"),
        _ if character == quote || character == '\\' => write_after_backslash(f, character),
        _ if character.is_ascii_control() || !character.is_ascii() && is_escaped(character) => {
            write_braced(f, character)
        }
        _ => f.write_str(character.encode_utf8(&mut [0; 4])),
    }
}

fn write_braced(f: &mut Formatter<'_>, character: char) -> Result
    ensures { specs.fmt.Writes (λ it. Some it) (λ _. Some false) (specs.debug.braced character) f.old f.new result }
{
    f.write_str("\\u{")?;
    let outer = f.replace_options(formatter::Options::new());
    show(f, true, character as u32 as u64, Radix::LowerHex)?;
    f.replace_options(outer);
    f.write_str("}")
}

#[inline]
fn write_after_backslash(f: &mut Formatter<'_>, character: char) -> Result
    ensures {
        specs.fmt.Writes (λ it. Some it) (λ _. Some false) (0x5c ∷ specs.utf8.encode character) f.old f.new result
    }
{
    f.write_str("\\")?;
    f.write_str(character.encode_utf8(&mut [0; 4]))
}

impl Display for CaseMapping {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        for character in self.clone() {
            f.push(character);
        }
        Ok(())
    }
}

impl Display for bool {
    ghost shows = {
        λ it. Some (specs.fmt.exactly (cond it [ 116, 114, 117, 101 ] [ 102, 97, 108, 115, 101 ]))
    };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad(if *self { "true" } else { "false" })
    }
}

impl Debug for bool {
    ghost fmt_gives = { specs.debug.Gives specs.debug.truth };
    ghost shows = { specs.debug.stated specs.debug.truth };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Display::fmt(self, f)
    }
}

impl Debug for () {
    ghost fmt_gives = { specs.debug.Gives specs.debug.unit };
    ghost shows = { specs.debug.stated specs.debug.unit };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad("()")
    }
}

impl Debug for Ordering {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(match self {
            Ordering::Less => "Less",
            Ordering::Equal => "Equal",
            Ordering::Greater => "Greater",
        })
    }
}

// ---- Values that hold others

impl Debug for core::any::TypeId {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("TypeId(")?;
        Debug::fmt(&self.fingerprint(), f)?;
        f.write_str(")")
    }
}

impl Debug for Duration {
    ghost fmt_gives = { specs.debug.Gives specs.debug.anything };
    ghost shows = { specs.debug.stated specs.debug.anything };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        duration::show(*self, f)
    }
}

impl Debug for TryFromFloatSecsError {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        duration::debug_error(self, f)
    }
}

impl Display for TryFromFloatSecsError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message(duration::message(self))
    }
}

macro_rules! atomics {
    ($($A:ty,)*) => {$(
        impl Debug for $A {
            #[partial]
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                Debug::fmt(&self.load(atomic::Ordering::Relaxed), f)
            }
        }
    )*};
}

atomics! {
    Atomic<u8>, Atomic<u16>, Atomic<u32>, Atomic<u64>, Atomic<usize>,
    Atomic<i8>, Atomic<i16>, Atomic<i32>, Atomic<i64>, Atomic<isize>,
    Atomic<bool>,
}

impl Debug for atomic::Ordering {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(match *self {
            atomic::Ordering::Relaxed => "Relaxed",
            atomic::Ordering::Release => "Release",
            atomic::Ordering::Acquire => "Acquire",
            atomic::Ordering::AcqRel => "AcqRel",
            atomic::Ordering::SeqCst => "SeqCst",
        })
    }
}

impl<T: Debug> Debug for Reverse<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_tuple("Reverse").field(&self.0).finish()
    }
}

/// Lets a long tuple show its later fields beside the others.
trait DebugFields {
    fn fmt_fields(&self, f: &mut Formatter<'_>, is_start: bool) -> Result;
}

macro_rules! shown_by_field {
    ([$($mark:tt)*] [$($field:tt $ty:ident)*] $end:ident $($last:tt $rest:ident)?) => {
        $($mark)*
        impl<$($ty: Debug,)* $($rest: DebugFields)?> DebugFields for ($($ty,)* $($rest)?) {
            fn fmt_fields(&self, f: &mut Formatter<'_>, is_start: bool) -> Result {
                f.debug_fields(is_start)$(.field(&self.$field))*.$end()?;
                $(self.$last.fmt_fields(f, false)?;)?
                Ok(())
            }
        }

        $($mark)*
        impl<$($ty: Debug,)* $($rest: DebugFields)?> Debug for ($($ty,)* $($rest)?) {
            fn fmt(&self, f: &mut Formatter<'_>) -> Result {
                self.fmt_fields(f, true)
            }
        }
    };

    // A long tuple's last field holds the later ones, so these move all the others into the brackets.
    ($mark:tt [$($done:tt)*] unfinished $field:tt $ty:ident $($later:tt)+) => {
        shown_by_field!($mark [$($done)* $field $ty] unfinished $($later)+);
    };
    ([] $($all:tt)*) => { shown_by_field!([] [$($all)*] finish); };
    ($mark:tt $($all:tt)*) => { shown_by_field!($mark [] unfinished $($all)*); };
}

core::impl_for_each_tuple!(shown_by_field);

impl<T: Debug> Debug for Option<T> {
    ghost fmt_gives = { specs.debug.Gives (specs.debug.option T-Debug.shows.text) };
    ghost shows = { specs.debug.stated (specs.debug.option T-Debug.shows.text) };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Some(value) => f.debug_tuple("Some").field(value).finish(),
            None => f.write_str("None"),
        }
    }
}

impl<T: Debug, E: Debug> Debug for core::result::Result<T, E> {
    ghost fmt_gives = { specs.debug.Gives (specs.debug.result T-Debug.shows.text E-Debug.shows.text) };
    ghost shows = { specs.debug.stated (specs.debug.result T-Debug.shows.text E-Debug.shows.text) };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Ok(value) => f.debug_tuple("Ok").field(value).finish(),
            Err(error) => f.debug_tuple("Err").field(error).finish(),
        }
    }
}

impl<T: Debug> Debug for Range<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        T::fmt(&self.start, f)?;
        f.push_str("..");
        T::fmt(&self.end, f)
    }
}

impl<T: Debug> Debug for RangeInclusive<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        T::fmt(self.start(), f)?;
        f.write_str("..=")?;
        T::fmt(self.end(), f)?;
        match self.end_bound() {
            Bound::Included(_) => Ok(()),
            _ => f.write_str(" (exhausted)"),
        }
    }
}

impl<T: Debug> Debug for RangeFrom<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        T::fmt(&self.start, f)?;
        f.write_str("..")
    }
}

impl<T: Debug> Debug for RangeTo<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("..")?;
        T::fmt(&self.end, f)
    }
}

impl<T: Debug> Debug for RangeToInclusive<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("..=")?;
        T::fmt(&self.end, f)
    }
}

impl Debug for RangeFull {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("..")
    }
}

impl<T: Debug> Debug for Bound<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self {
            Bound::Included(value) => f.debug_tuple("Included").field(value).finish(),
            Bound::Excluded(value) => f.debug_tuple("Excluded").field(value).finish(),
            Bound::Unbounded => f.write_str("Unbounded"),
        }
    }
}

impl<T: Debug> Debug for &[T] {
    ghost fmt_gives = { specs.debug.Gives λ (it : Self). specs.debug.list T-Debug.shows.text it.now };
    ghost shows = { specs.debug.stated λ (it : Self). specs.debug.list T-Debug.shows.text it.now };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        list(f, *self)
    }
}

impl<T: Debug> Debug for &mut [T] {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        list(f, &**self)
    }
}

impl<T: Debug, const N: usize> Debug for [T; N] {
    ghost fmt_gives = { specs.debug.Gives (specs.debug.list T-Debug.shows.text) };
    ghost shows = { specs.debug.stated (specs.debug.list T-Debug.shows.text) };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        list(f, self)
    }
}

impl<T: Lanes<N> + Debug, const N: usize> Debug for Simd<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        list(f, &self.to_array())
    }
}

impl<T: MaskLanes<N>, const N: usize> Debug for Mask<T, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let (mut list, mut index) = (f.debug_list(), 0usize);
        while index < N {
            list.entry(&self.test(index));
            index = index.wrapping_add(1);
        }
        list.finish()
    }
}

impl<T: Debug, A: Allocator> Debug for Vec<T, A> {
    ghost fmt_gives = { specs.debug.Gives (specs.debug.list T-Debug.shows.text) };
    ghost shows = { specs.debug.stated (specs.debug.list T-Debug.shows.text) };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        list(f, self)
    }
}

fn list<T: Debug>(f: &mut Formatter<'_>, elements: &[T]) -> Result
    ensures {
        elim (specs.debug.list T-Debug.shows.text elements.now) [
            None ↦ ⊤
          | Some text ↦ specs.fmt.Shows text f.old f.new result
        ]
    }
{
    let (mut list, len, mut index) = (f.debug_list(), elements.len(), 0);
    while index < len {
        list.entry(&elements[index]);
        index += 1;
    }
    list.finish()
}

// ---- Cells

/// What is shown in place of a value that can't be read.
#[derive(Drop)]
pub(crate) struct Absent(pub(crate) &'static str);

impl Debug for Absent {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str(self.0)
    }
}

impl<T: Copy + Debug> Debug for Cell<T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.debug_struct("Cell").field("value", &self.get()).finish()
    }
}

impl<T: Debug> Debug for RefCell<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self.try_borrow() {
            Ok(value) => f.debug_struct("RefCell").field("value", &*value).finish(),
            Err(_) => f
                .debug_struct("RefCell")
                .field("value", &Absent("<borrowed>"))
                .finish(),
        }
    }
}

impl<T: Debug> Debug for OnceCell<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        match self.get() {
            Some(value) => f.debug_tuple("OnceCell").field(value).finish(),
            None => f
                .debug_tuple("OnceCell")
                .field(&Absent("<uninit>"))
                .finish(),
        }
    }
}

impl Debug for BorrowError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("BorrowError")
    }
}

impl Display for BorrowError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message("RefCell already mutably borrowed")
    }
}

impl Debug for BorrowMutError {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.write_str("BorrowMutError")
    }
}

impl Display for BorrowMutError {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        f.pad_message("RefCell already borrowed")
    }
}
