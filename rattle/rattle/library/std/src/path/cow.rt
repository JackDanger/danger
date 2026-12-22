// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Cow<Path>`

use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::ops::DerefUnsized;
use crate::borrow::{Borrow, Cow};
use crate::path::key::{are_equal, hash, order};
use crate::path::{AsPath, CowPath, PathBuf, RefPath};

fn bytes<'a>(path: &'a CowPath<'_>) -> &'a [u8]
    ensures { result.now ≡ specs.path_contents path.now }
{
    match path {
        Cow::Borrowed(path) => path.bytes,
        Cow::Owned(path) => path.bytes.as_slice(),
    }
}

impl<'a, 'b: 'a> DerefUnsized<'a> for CowPath<'b> {
    type Ref = RefPath<'a>;

    fn deref(&'a self) -> RefPath<'a> {
        RefPath::of(bytes(self))
    }
}

impl<'q> Borrow<RefPath<'q>> for CowPath<'_> {
    ghost borrowed = { λ it. record { bytes = record { now = specs.path_contents it } } };

    #[inline]
    fn borrow<'a>(&'a self) -> RefPath<'a>
    where
        RefPath<'q>: 'a,
    {
        RefPath { bytes: bytes(self) }
    }
}

// ---- Conversions

impl<'a> From<RefPath<'a>> for CowPath<'a> {
    ghost from_gives = { λ path cow. cow ≡ types.Borrowed path };

    fn from(path: RefPath<'a>) -> Self {
        Cow::Borrowed(path)
    }
}

impl<'a> From<&'a PathBuf> for CowPath<'a> {
    ghost from_gives = {
        λ path cow. elim cow [ types.Borrowed it ↦ it.bytes.now ≡ path.now.bytes | types.Owned _ ↦ ⊥ ]
    };

    fn from(path: &'a PathBuf) -> Self {
        Cow::Borrowed(RefPath::of(path.bytes.as_slice()))
    }
}

impl From<PathBuf> for CowPath<'_> {
    ghost from_gives = { λ path cow. cow ≡ types.Owned path };

    fn from(path: PathBuf) -> Self {
        Cow::Owned(path)
    }
}

impl<'a> From<CowPath<'a>> for PathBuf {
    ghost from_gives = { λ cow path. path.bytes ≡ specs.path_contents cow };

    fn from(path: CowPath<'a>) -> PathBuf {
        match path {
            Cow::Borrowed(path) => PathBuf {
                bytes: path.to_path(),
            },
            Cow::Owned(path) => path,
        }
    }
}

// ---- It is compared as a `PathBuf` is.

impl PartialEq for CowPath<'_> {
    ghost eq = { λ x y. specs.cmp.is_eq (specs.path.order (specs.path_contents x) (specs.path_contents y)) };

    fn eq(&self, other: &Self) -> bool {
        are_equal(bytes(self), bytes(other))
    }
}

impl Eq for CowPath<'_> {}

impl PartialOrd for CowPath<'_> {
    ghost partial_cmp = { λ x y. Some (specs.path.order (specs.path_contents x) (specs.path_contents y)) };

    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(order(bytes(self), bytes(other)))
    }
}

impl Ord for CowPath<'_> {
    ghost cmp = { λ x y. specs.path.order (specs.path_contents x) (specs.path_contents y) };

    fn cmp(&self, other: &Self) -> Ordering {
        order(bytes(self), bytes(other))
    }
}

impl Hash for CowPath<'_> {
    ghost hash = { λ x. specs.path.hash (specs.path_contents x) };

    fn hash<H: Hasher>(&self, state: &mut H) {
        hash(bytes(self), state);
    }
}
