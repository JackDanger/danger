// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Box<Path>`

use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::marker::Model;
use core::ops::DerefUnsized;
use core::option::ToTarget;
use crate::borrow::Borrow;
use crate::boxed::BoxSlice;
use crate::fmt::{self, Debug, Formatter};
use crate::path::key::{are_equal, hash, order};
use crate::path::{AsPath, CowPath, PathBuf, RefPath};
use crate::vec::Vec;

/// A `PathBuf` that can't change. A contract sees the list of its bytes.
#[derive(Drop)]
pub struct BoxPath {
    bytes: BoxSlice<u8>,
}

impl Model for BoxPath {
    ghost Value = { List ℕ };

    ghost BoxPath = { λ bytes. bytes };
}

impl PathBuf {
    pub fn into_boxed_path(self) -> BoxPath
        ensures { result ≡ self.bytes }
    {
        BoxPath {
            bytes: self.bytes.into_boxed_slice(),
        }
    }
}

impl BoxPath {
    pub fn into_path_buf(self) -> PathBuf
        ensures { result.bytes ≡ self }
    {
        PathBuf {
            bytes: self.bytes.into_vec(),
        }
    }

    #[inline]
    pub(super) fn bytes(&self) -> &[u8]
        ensures { result.now ≡ self.now }
    {
        self.bytes.as_ref()
    }
}

impl Clone for BoxPath {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    fn clone(&self) -> BoxPath {
        BoxPath::from(RefPath::of(self.bytes()))
    }
}

impl Debug for BoxPath {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&RefPath::of(self.bytes()), f)
    }
}

impl AsPath for BoxPath {
    ghost text = { λ path. path };

    #[inline]
    fn to_path(&self) -> Vec<u8> {
        RefPath::of(self.bytes()).to_path()
    }

    #[inline]
    fn as_ref(&self) -> RefPath<'_> {
        RefPath::of(self.bytes())
    }
}

impl<'a> DerefUnsized<'a> for BoxPath {
    type Ref = RefPath<'a>;

    #[inline]
    fn deref(&'a self) -> RefPath<'a> {
        RefPath::of(self.bytes())
    }
}

impl<'a> ToTarget for &'a BoxPath {
    type Target = RefPath<'a>;

    ghost to_target_gives = { λ it target. target.bytes.now ≡ it.now };

    #[inline]
    fn to_target(it: &'a BoxPath) -> RefPath<'a> {
        RefPath::of(it.bytes())
    }
}

impl<'q> Borrow<RefPath<'q>> for BoxPath {
    ghost borrowed = { λ it. record { bytes = record { now = it } } };

    #[inline]
    fn borrow<'a>(&'a self) -> RefPath<'a>
    where
        RefPath<'q>: 'a,
    {
        RefPath {
            bytes: self.bytes(),
        }
    }
}

// ---- Conversions

impl From<RefPath<'_>> for BoxPath {
    ghost from_gives = { λ path boxed. boxed ≡ path.bytes.now };

    fn from(path: RefPath<'_>) -> BoxPath {
        BoxPath {
            bytes: path.to_path().into_boxed_slice(),
        }
    }
}

impl From<PathBuf> for BoxPath {
    ghost from_gives = { λ path boxed. boxed ≡ path.bytes };

    fn from(path: PathBuf) -> BoxPath {
        path.into_boxed_path()
    }
}

impl<'a> From<CowPath<'a>> for BoxPath {
    ghost from_gives = { λ cow boxed. boxed ≡ specs.path_contents cow };

    fn from(path: CowPath<'a>) -> BoxPath {
        PathBuf::from(path).into_boxed_path()
    }
}

impl From<BoxPath> for PathBuf {
    ghost from_gives = { λ boxed path. path.bytes ≡ boxed };

    fn from(boxed: BoxPath) -> PathBuf {
        boxed.into_path_buf()
    }
}

// ---- It is compared and found as a `PathBuf` is.

impl PartialEq for BoxPath {
    ghost eq = { λ x y. specs.cmp.is_eq (specs.path.order x y) };

    fn eq(&self, other: &Self) -> bool {
        are_equal(self.bytes(), other.bytes())
    }
}

impl Eq for BoxPath {}

impl PartialOrd for BoxPath {
    ghost partial_cmp = { λ x y. Some (specs.path.order x y) };

    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(order(self.bytes(), other.bytes()))
    }
}

impl Ord for BoxPath {
    ghost cmp = { λ x y. specs.path.order x y };

    fn cmp(&self, other: &Self) -> Ordering {
        order(self.bytes(), other.bytes())
    }
}

impl Hash for BoxPath {
    ghost hash = { λ x. specs.path.hash x };

    fn hash<H: Hasher>(&self, state: &mut H) {
        hash(self.bytes(), state);
    }
}
