// Modified by Anthropic, 2026-12-14

use core::alloc::AllocError;
use core::marker::Model;
use core::str;
use crate::boxed::Box;
use crate::fmt::{self, Debug, Display, Formatter, Write};
use crate::io::error_kind::kind_of;
use crate::io::{Errno, ErrorKind};
use crate::string::String;
use crate::third_party::llvm_libc::error_texts::{UNKNOWN_ERROR, error_text};
use crate::vec::Vec;
use crate::write;

const INTERRUPTED: i32 = 4;

pub type Result<T> = core::result::Result<T, Error>;

/// Why reading or writing failed. A contract sees Linux's number for it, or 0 if it has none.
/// One whose kind is `NotFound` or `Interrupted` has that error's number, 2 or 4.
#[derive(Drop)]
pub struct Error(Cause<'static>);

/// The lifetime is always `'static`. If that were written here, another crate's proof would need an
/// instance argument to read an `Error`.
#[derive(Drop)]
enum Cause<'a> {
    Code(i32),
    Kind(ErrorKind),
    Message(&'a Message),
    Custom(Box<Custom>),
}

/// One of the library's own errors. `message!` makes a constant of it.
pub(crate) struct Message {
    pub(crate) kind: ErrorKind,
    pub(crate) text: &'static str,
}

macro_rules! message {
    ($kind:ident, $text:literal) => {{
        const IT: &$crate::io::Message = &$crate::io::Message { kind: $crate::io::ErrorKind::$kind, text: $text };
        IT
    }};
}

pub(crate) use message;

/// Another error, as `Display` and `Debug` showed it. Dropping a `dyn` in its place wouldn't be total.
#[derive(Drop)]
struct Custom {
    kind: ErrorKind,
    texts: Vec<u8>,
    displayed_len: usize,
}

/// Both texts of a message of about 60 bytes fit.
const TEXTS_CAPACITY: usize = 128;

impl Custom {
    /// `Display`'s text and `Debug`'s.
    fn texts(&self) -> (&[u8], &[u8]) {
        self.texts
            .as_slice()
            .split_at(self.displayed_len.min(self.texts.len()))
    }
}

impl Model for Error {
    ghost Value = { ℕ };
    ghost Error = {
        λ cause. elim cause as (λ _. ℕ) [
          | types.io-error-Cause.Code code ↦ specs.io.error_number (Some code)
          | types.io-error-Cause.Kind kind ↦ specs.errors.kind_number kind
          | types.io-error-Cause.Message message ↦ specs.errors.kind_number message.now.kind
          | types.io-error-Cause.Custom custom ↦ specs.errors.kind_number custom.kind
        ]
    };
}

pub(crate) fn described(answer: core::result::Result<usize, Errno>) -> Result<usize>
    ensures { result ≡ specs.io.described answer λ errno. errno.field-0 }
{
    match answer {
        Ok(count) => Ok(count),
        Err(errno) => Err(Error::from_errno(errno)),
    }
}

impl Error {
    /// This keeps only the text of the error or message. It panics if showing that fails.
    pub fn new<E: Display + Debug + Drop>(kind: ErrorKind, error: E) -> Error
        ensures { result ≡ specs.errors.kind_number kind }
        panics_only_if {
            bounds-panic
            ⊎ (specs.fmt.is_stated (E-Display.shows error) ≡ false)
            ⊎ (specs.fmt.is_stated (E-Debug.shows.text error) ≡ false)
        }
    {
        let mut texts = String::with_capacity(TEXTS_CAPACITY);
        let displayed = write!(texts, "{error}");
        let displayed_len = texts.len();
        if displayed.is_err() || write!(texts, "{error:?}").is_err() {
            fmt::impl_failed();
        }
        Error(Cause::Custom(Box::new(Custom {
            kind,
            texts: texts.into_bytes(),
            displayed_len,
        })))
    }

    pub fn other<E: Display + Debug + Drop>(error: E) -> Error
        ensures { result ≡ 0 }
        panics_only_if {
            bounds-panic
            ⊎ (specs.fmt.is_stated (E-Display.shows error) ≡ false)
            ⊎ (specs.fmt.is_stated (E-Debug.shows.text error) ≡ false)
        }
    {
        Error::new(ErrorKind::Other, error)
    }

    pub fn from_raw_os_error(code: i32) -> Error
        ensures { result ≡ specs.io.error_number (Some code) }
    {
        Error(Cause::Code(code))
    }

    pub(crate) fn from_errno(errno: Errno) -> Error
        ensures { result ≡ errno.field-0 }
    {
        Error::from_raw_os_error(errno.0 as i32)
    }

    pub(crate) fn with_message(message: &'static Message) -> Error
        ensures { result ≡ specs.errors.kind_number message.now.kind }
    {
        Error(Cause::Message(message))
    }

    /// `Ok` means that the call is worth making again.
    pub(crate) fn unless_interrupted(self) -> Result<()>
        ensures { ((self ≡ 4) × (result ≡ Ok tt)) ⊎ (¬ (self ≡ 4) × (result ≡ Err self)) }
    {
        let is_interrupted = match &self.0 {
            Cause::Code(code) => *code == INTERRUPTED,
            Cause::Kind(kind) => matches!(kind, ErrorKind::Interrupted),
            Cause::Message(message) => matches!(message.kind, ErrorKind::Interrupted),
            Cause::Custom(custom) => matches!(custom.kind, ErrorKind::Interrupted),
        };
        if is_interrupted { Ok(()) } else { Err(self) }
    }

    pub fn kind(&self) -> ErrorKind
        ensures { specs.errors.IsKindOf self.now result }
    {
        match &self.0 {
            Cause::Code(code) => kind_of(*code),
            Cause::Kind(kind) => *kind,
            Cause::Message(message) => message.kind,
            Cause::Custom(custom) => custom.kind,
        }
    }

    pub fn raw_os_error(&self) -> Option<i32>
        ensures {
            (specs.io.error_number result ≡ self.now)
            ⊎ ((result ≡ None) × ((self.now ≡ 2) ⊎ (self.now ≡ 4)))
        }
    {
        match &self.0 {
            Cause::Code(code) => Some(*code),
            _ => None,
        }
    }
}

impl From<ErrorKind> for Error {
    ghost from_gives = { λ kind error. error ≡ specs.errors.kind_number kind };

    fn from(kind: ErrorKind) -> Error {
        Error(Cause::Kind(kind))
    }
}

impl From<AllocError> for Error {
    fn from(_error: AllocError) -> Error {
        Error::from(ErrorKind::OutOfMemory)
    }
}

impl From<Errno> for Error {
    ghost from_gives = { λ errno error. error ≡ errno.field-0 };

    fn from(errno: Errno) -> Error {
        Error::from_errno(errno)
    }
}

impl Display for Error {
    ghost shows = { λ _. Some specs.fmt.message };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Cause::Code(code) => match error_text(*code) {
                Some(text) => write!(f, "{text} (os error {code})"),
                None => write!(f, "{UNKNOWN_ERROR} {code} (os error {code})"),
            },
            Cause::Kind(kind) => Display::fmt(kind, f),
            Cause::Message(message) => f.pad_message(message.text),
            Cause::Custom(custom) => f.pad_message(text_of(custom.texts().0)),
        }
    }
}

impl Debug for Error {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match &self.0 {
            Cause::Code(code) => {
                let (kind, text) = (kind_of(*code), error_text(*code));
                let message = SystemMessage { code: *code, text };
                f.debug_struct("Os").field("code", code).field("kind", &kind).field("message", &message).finish()
            }
            Cause::Kind(kind) => f.debug_tuple("Kind").field(kind).finish(),
            Cause::Message(message) => {
                f.debug_struct("Error").field("kind", &message.kind).field("message", &message.text).finish()
            }
            Cause::Custom(custom) => {
                let error = Verbatim(text_of(custom.texts().1));
                f.debug_struct("Custom").field("kind", &custom.kind).field("error", &error).finish()
            }
        }
    }
}

fn text_of(bytes: &[u8]) -> &str {
    str::from_utf8(bytes).unwrap_or("")
}

#[derive(Clone, Copy)]
struct Verbatim<'a>(&'a str);

impl Debug for Verbatim<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

/// What Linux's number for an error means, shown as a string.
#[derive(Clone, Copy)]
struct SystemMessage<'a> {
    code: i32,
    text: Option<&'a str>,
}

impl Debug for SystemMessage<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.text {
            Some(text) => Debug::fmt(&text, f),
            None => write!(f, "\"{UNKNOWN_ERROR} {}\"", self.code),
        }
    }
}
