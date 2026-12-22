// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Equality between two forms of text. `==` needs these only for the elements of lists.

use super::LoosePartialEq;
use crate::borrow::{Cow, CowStr, IntoOwned};
use crate::ffi::{CString, CowOsStr, OsString, RefCStr, RefOsStr};
use crate::path::{CowPath, PathBuf, RefPath};
use crate::string::String;

trait Text {
    fn bytes(&self) -> &[u8];
}

macro_rules! text {
    ($form:ty, |$it:ident| $bytes:expr) => {
        impl Text for $form {
            fn bytes(&self) -> &[u8] {
                let $it = self;
                $bytes
            }
        }
    };
}

text!(&str, |it| it.as_bytes());
text!(String, |it| it.as_bytes());
text!(RefOsStr<'_>, |it| it.as_bytes());
text!(OsString, |it| it.as_os_str().as_bytes());
text!(RefPath<'_>, |it| it.as_os_str().as_bytes());
text!(PathBuf, |it| it.as_path().as_os_str().as_bytes());
text!(RefCStr<'_>, |it| it.to_bytes());
text!(CString, |it| it.as_bytes());

impl<T: Text> Text for &T {
    fn bytes(&self) -> &[u8] {
        T::bytes(*self)
    }
}

impl<R: IntoOwned<Owned = O> + Text, O: Text> Text for Cow<R, O> {
    fn bytes(&self) -> &[u8] {
        match self {
            Cow::Borrowed(text) => text.bytes(),
            Cow::Owned(text) => text.bytes(),
        }
    }
}

fn as_bytes(left: &[u8], right: &[u8]) -> bool {
    left == right
}

fn as_paths(left: &[u8], right: &[u8]) -> bool {
    RefPath::of(left) == RefPath::of(right)
}

macro_rules! equal_one_way {
    ($how:ident, $left:ty, $right:ty) => {
        impl<'a> LoosePartialEq<$right> for $left {
            fn eq(&self, other: &$right) -> bool {
                $how(Text::bytes(self), Text::bytes(other))
            }
        }
    };
}

macro_rules! equal {
    ($how:ident, $form:ty, [$($other:ty),*]) => {
        $(
            equal_one_way!($how, $form, $other);
            equal_one_way!($how, $other, $form);
        )*
    };
}

equal!(as_bytes, &str, [String, &'a String, CowStr<'a>]);
equal!(as_bytes, String, [CowStr<'a>]);

equal!(as_bytes, &str, [RefOsStr<'a>, OsString, &'a OsString]);
equal!(as_bytes, RefOsStr<'_>, [OsString, &'a OsString, CowOsStr<'a>]);
equal!(as_bytes, CowOsStr<'_>, [OsString, CowStr<'a>]);

// If either is a path, both are compared by their components.
equal!(as_paths, RefPath<'_>, [PathBuf, &'a PathBuf, CowPath<'a>, &'a str, &'a String]);
equal!(as_paths, RefPath<'_>, [RefOsStr<'a>, OsString, &'a OsString, CowOsStr<'a>]);
equal!(as_paths, PathBuf, [CowPath<'a>, String, RefOsStr<'a>, OsString, CowOsStr<'a>]);
equal!(as_paths, &PathBuf, [&'a str, RefOsStr<'a>]);
equal!(as_paths, CowPath<'_>, [CowStr<'a>, RefOsStr<'a>, OsString, CowOsStr<'a>]);

equal!(as_bytes, RefCStr<'_>, [&'a CString]);
equal_one_way!(as_bytes, CString, RefCStr<'a>);
