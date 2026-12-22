// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Rc<Path>` and `Arc<Path>`. Each is a counted pointer to a box, and a contract sees the list of its bytes.

use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
use core::marker::Model;
use core::ops::DerefUnsized;
use crate::borrow::Borrow;
use crate::fmt::{self, Debug, Formatter};
use crate::path::key::{are_equal, hash, order};
use crate::path::{AsPath, BoxPath, PathBuf, RefPath};
use crate::rc::Rc;
use crate::sync::Arc;
use crate::vec::Vec;

macro_rules! shared_path {
    ($Path:ident $Pointer:ident) => {
        #[derive(Drop)]
        pub struct $Path($Pointer<BoxPath>);

        impl $Path {
            #[inline]
            fn bytes(&self) -> &[u8]
                ensures { result.now ≡ self.now }
            {
                self.0.as_ref().bytes()
            }

            pub fn strong_count(this: &Self) -> usize {
                $Pointer::strong_count(&this.0)
            }

            pub fn ptr_eq(this: &Self, other: &Self) -> bool {
                $Pointer::ptr_eq(&this.0, &other.0)
            }
        }

        impl Clone for $Path {
            ghost is_clone = { specs.clone.Equal };
            ghost exact = { specs.clone.always };

            fn clone(&self) -> Self {
                $Path(self.0.clone())
            }
        }

        impl Debug for $Path {
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                Debug::fmt(&RefPath::of(self.bytes()), f)
            }
        }

        impl AsPath for $Path {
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

        impl<'a> DerefUnsized<'a> for $Path {
            type Ref = RefPath<'a>;

            #[inline]
            fn deref(&'a self) -> RefPath<'a> {
                RefPath::of(self.bytes())
            }
        }

        impl<'q> Borrow<RefPath<'q>> for $Path {
            ghost borrowed = { λ it. record { bytes = record { now = it } } };

            #[inline]
            fn borrow<'a>(&'a self) -> RefPath<'a>
            where
                RefPath<'q>: 'a,
            {
                RefPath { bytes: self.bytes() }
            }
        }

        impl From<RefPath<'_>> for $Path {
            ghost from_gives = { λ path shared. shared ≡ path.bytes.now };

            fn from(path: RefPath<'_>) -> Self {
                $Path($Pointer::new(BoxPath::from(path)))
            }
        }

        impl From<PathBuf> for $Path {
            ghost from_gives = { λ path shared. shared ≡ path.bytes };

            fn from(path: PathBuf) -> Self {
                $Path($Pointer::new(path.into_boxed_path()))
            }
        }

        impl From<BoxPath> for $Path {
            ghost from_gives = { λ boxed shared. shared ≡ boxed };

            fn from(boxed: BoxPath) -> Self {
                $Path($Pointer::new(boxed))
            }
        }

        // ---- It is compared and found as a `PathBuf` is.

        impl PartialEq for $Path {
            ghost eq = { λ x y. specs.cmp.is_eq (specs.path.order x y) };

            fn eq(&self, other: &Self) -> bool {
                are_equal(self.bytes(), other.bytes())
            }
        }

        impl Eq for $Path {}

        impl PartialOrd for $Path {
            ghost partial_cmp = { λ x y. Some (specs.path.order x y) };

            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(order(self.bytes(), other.bytes()))
            }
        }

        impl Ord for $Path {
            ghost cmp = { λ x y. specs.path.order x y };

            fn cmp(&self, other: &Self) -> Ordering {
                order(self.bytes(), other.bytes())
            }
        }

        impl Hash for $Path {
            ghost hash = { λ x. specs.path.hash x };

            fn hash<H: Hasher>(&self, state: &mut H) {
                hash(self.bytes(), state);
            }
        }
    };
}

shared_path!(ArcPath Arc);
shared_path!(RcPath Rc);

impl Model for ArcPath {
    ghost Value = { List ℕ };

    ghost ArcPath = { λ bytes. bytes };
}

impl Model for RcPath {
    ghost Value = { List ℕ };

    ghost RcPath = { λ bytes. bytes };
}
