// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `alloc`'s boxes, with impls for this crate's types and traits.

pub use ::alloc::boxed::*;

use crate::fmt::{self, Debug, Display, Formatter};
use crate::string::String;

/// It is in the prelude, since `alloc` has no `String`.
pub trait IntoString {
    ghost text: { Self → List ℕ };

    fn into_string(self) -> String
        ensures { result ≡ text self };
}

impl String {
    pub fn into_boxed_str(self) -> BoxStr
        ensures { result ≡ self }
    {
        BoxStr::from(self)
    }
}

impl IntoString for BoxStr {
    ghost text = { λ it. it };

    fn into_string(self) -> String {
        String::from_valid(self.into_boxed_bytes().into_vec())
    }
}

impl Debug for BoxStr {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.as_ref(), f)
    }
}

impl Display for BoxStr {
    ghost shows = { λ it. Some (specs.fmt.exactly it) };

    fn fmt_to<W: fmt::Write>(&self, f: &mut Formatter<'_, W>) -> fmt::Result {
        f.pad(BoxStr::as_ref(self))
    }

    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.pad(BoxStr::as_ref(self))
    }
}

impl From<String> for BoxStr {
    ghost from_gives = { λ text boxed. boxed ≡ text };

    fn from(text: String) -> BoxStr {
        unsafe { BoxStr::from_utf8_unchecked(text.into_valid().into_boxed_slice()) }
    }
}

impl From<BoxStr> for String {
    ghost from_gives = { λ boxed text. text ≡ boxed };

    fn from(boxed: BoxStr) -> String {
        boxed.into_string()
    }
}

impl<T: Debug> Debug for BoxSlice<T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.as_ref(), f)
    }
}
