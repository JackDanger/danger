// Modified by Anthropic, 2026-12-14

//! The trait of errors, and `Box<dyn Error>`, which `?` makes from an error of any type.

pub(crate) mod unproved;

use core::alloc::AllocError;
use core::alloc::LayoutError;
use core::any::Outline;
use core::array::TryFromSliceError;
use core::convert::Infallible;
use core::char::{CharTryFromError, DecodeUtf16Error, ParseCharError, TryFromCharError};
use core::cell::{BorrowError, BorrowMutError};
use core::num::{ParseFloatError, ParseIntError, TryFromIntError};
use core::slice::GetDisjointMutError;
use core::str::{ParseBoolError, Utf8Error};
use core::time::TryFromFloatSecsError;
use crate::borrow::CowStr;
use crate::boxed::Box;
use crate::fmt::{self, Debug, Display, DynDebug, DynDisplay, Formatter};
use crate::io;
use crate::object::RefDyn;
use crate::string::{FromUtf8Error, FromUtf16Error, String};
use crate::sync::{Arc, ArcDyn};
use private::Private;

pub trait Error: Debug + Display {
    /// The error that led to this one.
    #[partial]
    fn source(&self) -> Option<&(dyn Error + Drop + 'static)> {
        None
    }

    /// Only older code writes or calls these two.
    #[partial]
    fn cause(&self) -> Option<&(dyn Error + Drop)> {
        self.source()
    }

    #[partial]
    fn description(&self) -> &str {
        "description() is deprecated; use Display"
    }

    /// For the downcasts.
    #[inline]
    fn error_outline(&self, _: Private) -> Outline {
        Outline::of::<Self>()
    }
}

mod private {
    /// No other crate can name this, so none can write an `error_outline` that lies.
    #[derive(Clone, Copy)]
    pub struct Private;
}

pub trait DynError {
    fn source<'a>(this: RefDyn<'a, Self>) -> Option<&'a (dyn Error + Drop + 'static)>
    where
        Self: 'a;

    fn cause<'a>(this: RefDyn<'a, Self>) -> Option<&'a (dyn Error + Drop)>
    where
        Self: 'a;

    fn description<'a>(this: RefDyn<'a, Self>) -> &'a str
    where
        Self: 'a;
}

impl<D: DynDebug + DynDisplay + DynError> Error for RefDyn<'_, D> {
    #[partial]
    fn source(&self) -> Option<&(dyn Error + Drop + 'static)> {
        D::source(*self)
    }

    #[partial]
    fn cause(&self) -> Option<&(dyn Error + Drop)> {
        D::cause(*self)
    }

    #[partial]
    fn description(&self) -> &str {
        D::description(*self)
    }

    /// A reference to an error isn't that error, so this doesn't ask the object.
    #[inline]
    fn error_outline(&self, _: Private) -> Outline {
        Outline::of::<Self>()
    }
}

impl Error for fmt::Error {}

impl Error for io::Error {}

impl Error for AllocError {}

impl Error for CharTryFromError {}

impl Error for DecodeUtf16Error {}

impl Error for BorrowError {}

impl Error for BorrowMutError {}

impl Error for FromUtf8Error {}

impl Error for FromUtf16Error {}

impl Error for GetDisjointMutError {}

impl Error for ParseBoolError {}

impl Error for ParseCharError {}

impl Error for LayoutError {}

impl Error for ParseFloatError {}

impl Error for ParseIntError {}

impl Error for Infallible {}

impl Error for TryFromCharError {}

impl Error for TryFromFloatSecsError {}

impl Error for TryFromIntError {}

impl Error for TryFromSliceError {}

impl Error for Utf8Error {}

impl<E: Error> Error for Box<E> {
    fn source(&self) -> Option<&(dyn Error + Drop + 'static)> {
        E::source(&**self)
    }

    fn cause(&self) -> Option<&(dyn Error + Drop)> {
        E::cause(&**self)
    }
}

impl<E: Error> Error for &E {
    fn source(&self) -> Option<&(dyn Error + Drop + 'static)> {
        E::source(*self)
    }

    fn cause(&self) -> Option<&(dyn Error + Drop)> {
        E::cause(*self)
    }
}

impl<E: Error> Error for Arc<E> {
    fn source(&self) -> Option<&(dyn Error + Drop + 'static)> {
        E::source(&**self)
    }

    fn cause(&self) -> Option<&(dyn Error + Drop)> {
        E::cause(&**self)
    }
}

impl<D: DynDebug + DynDisplay + DynError> Error for ArcDyn<D> {
    #[partial]
    fn source(&self) -> Option<&(dyn Error + Drop + 'static)> {
        D::source(self.as_ref())
    }

    #[partial]
    fn cause(&self) -> Option<&(dyn Error + Drop)> {
        D::cause(self.as_ref())
    }

    #[partial]
    fn description(&self) -> &str {
        D::description(self.as_ref())
    }

    #[inline]
    fn error_outline(&self, _: Private) -> Outline {
        Outline::of::<Self>()
    }
}

/// This serves each error that has no impl of its own.
#[lang = "box_from_error"]
impl<E: Error + Drop + 'static> From<E> for Box<dyn Error + Drop> {
    fn from(error: E) -> Self {
        Box::new(error)
    }
}

impl<E: Error + Drop + Send + Sync + 'static> From<E> for Box<dyn Error + Drop + Send + Sync> {
    fn from(error: E) -> Self {
        Box::new(error)
    }
}

macro_rules! from_text {
    ($boxed:ty) => {
        impl From<String> for $boxed {
            fn from(text: String) -> Self {
                Box::new(Message(text))
            }
        }

        impl From<&str> for $boxed {
            fn from(text: &str) -> Self {
                Box::new(Message(String::from(text)))
            }
        }

        impl From<CowStr<'_>> for $boxed {
            fn from(text: CowStr<'_>) -> Self {
                Box::new(Message(text.into_owned()))
            }
        }
    };
}

from_text!(Box<dyn Error + Drop>);
from_text!(Box<dyn Error + Drop + Send + Sync>);

#[derive(Drop)]
struct Message(String);

impl Error for Message {}

impl Debug for Message {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.0, f)
    }
}

impl Display for Message {
    ghost shows = { λ it. Some (specs.fmt.exactly it.field-0) };

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(&self.0, f)
    }
}
