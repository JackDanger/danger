// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Viewing a value as the system's text.

use crate::borrow::Cow;
use crate::ffi::{CowOsStr, OsString, RefOsStr};
use crate::path::{Component, PathBuf, RefPath};
use crate::string::String;

#[default_in_dyn]
pub trait AsOsStr {
    ghost as_ref_gives: { Self → List ℕ → Type 0 } = { λ _ _. ⊤ };

    fn as_ref(&self) -> RefOsStr<'_>
        ensures { as_ref_gives self.now result.bytes.now };
}

impl AsOsStr for &str {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it.now };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        RefOsStr::new(*self)
    }
}

impl AsOsStr for String {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        RefOsStr::new(self.as_str())
    }
}

impl AsOsStr for RefOsStr<'_> {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it.bytes.now };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        *self
    }
}

impl AsOsStr for OsString {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        self.as_os_str()
    }
}

impl AsOsStr for CowOsStr<'_> {
    ghost as_ref_gives = { λ it bytes. bytes ≡ elim it [ types.Borrowed text ↦ text.bytes.now | types.Owned text ↦ text ] };

    fn as_ref(&self) -> RefOsStr<'_> {
        match self {
            Cow::Borrowed(text) => *text,
            Cow::Owned(text) => text.as_os_str(),
        }
    }
}

impl AsOsStr for RefPath<'_> {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it.bytes.now };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        self.as_os_str()
    }
}

impl AsOsStr for PathBuf {
    ghost as_ref_gives = { λ it bytes. bytes ≡ it.bytes };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        self.as_path().as_os_str()
    }
}

impl AsOsStr for Component<'_> {
    ghost as_ref_gives = {
        λ it bytes. bytes ≡ elim it [
          | types.Prefix prefix ↦ prefix.field-0.bytes.now
          | types.RootDir ↦ [ 47 ]
          | types.CurDir ↦ [ 46 ]
          | types.ParentDir ↦ [ 46, 46 ]
          | types.Normal name ↦ name.bytes.now
        ]
    };

    #[inline]
    fn as_ref(&self) -> RefOsStr<'_> {
        self.as_os_str()
    }
}

impl<S: AsOsStr> AsOsStr for &S {
    ghost as_ref_gives = { λ it. S-AsOsStr.as_ref_gives it.now };

    fn as_ref(&self) -> RefOsStr<'_> {
        S::as_ref(*self)
    }
}

impl<S: AsOsStr> AsOsStr for &mut S {
    ghost as_ref_gives = { λ it. S-AsOsStr.as_ref_gives it.old };

    fn as_ref(&self) -> RefOsStr<'_> {
        S::as_ref(&**self)
    }
}
