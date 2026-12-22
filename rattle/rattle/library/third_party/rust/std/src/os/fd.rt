// Modified by Anthropic, 2026-12-14

//! Descriptors. No proof says that one is open, or that it has one owner.

mod files;
mod owned;

pub use owned::OwnedFd;
pub(crate) use owned::checked;

use core::marker::PhantomData;
use crate::fmt::{self, Debug, Formatter};
use crate::fs::File;
use crate::io::{self, Stderr, StderrLock, Stdin, StdinLock, Stdout, StdoutLock};

pub type RawFd = i32;

pub trait AsRawFd {
    fn as_raw_fd(&self) -> RawFd;
}

pub trait IntoRawFd {
    /// The descriptor stays open.
    fn into_raw_fd(self) -> RawFd;
}

pub trait FromRawFd {
    /// The result closes the descriptor when it is dropped, so nothing else should. It panics on -1.
    unsafe fn from_raw_fd(descriptor: RawFd) -> Self;
}

pub trait AsFd {
    fn as_fd(&self) -> BorrowedFd<'_>;
}

/// A descriptor that its owner keeps open for `'a`.
#[derive(Clone, Copy)]
pub struct BorrowedFd<'a> {
    descriptor: RawFd,
    owner: PhantomData<&'a ()>,
}

impl<'a> BorrowedFd<'a> {
    pub(crate) const fn new(descriptor: RawFd) -> BorrowedFd<'a> {
        BorrowedFd { descriptor, owner: PhantomData }
    }

    /// It panics on -1.
    #[partial]
    pub const unsafe fn borrow_raw(descriptor: RawFd) -> BorrowedFd<'a> {
        core::assert!(descriptor != -1);
        BorrowedFd::new(descriptor)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone_to_owned(&self) -> io::Result<OwnedFd> {
        OwnedFd::copy_of(self.descriptor.cast_unsigned())
    }
}

impl<T: AsFd> AsFd for &T {
    fn as_fd(&self) -> BorrowedFd<'_> {
        T::as_fd(*self)
    }
}

impl AsFd for BorrowedFd<'_> {
    fn as_fd(&self) -> BorrowedFd<'_> {
        BorrowedFd::new(self.descriptor)
    }
}

impl AsRawFd for BorrowedFd<'_> {
    fn as_raw_fd(&self) -> RawFd {
        self.descriptor
    }
}

impl Debug for BorrowedFd<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("BorrowedFd").field("fd", &self.descriptor).finish()
    }
}

impl AsRawFd for RawFd {
    fn as_raw_fd(&self) -> RawFd {
        *self
    }
}

impl AsRawFd for File {
    fn as_raw_fd(&self) -> RawFd {
        self.descriptor().cast_signed()
    }
}

impl AsFd for File {
    fn as_fd(&self) -> BorrowedFd<'_> {
        BorrowedFd::new(self.as_raw_fd())
    }
}

/// The conversions to and from a descriptor, for a tuple struct of an `OwnedFd`, or of an `$Inner` of one.
macro_rules! descriptor_impls {
    ($T:ident $(, $Inner:ident)?) => {
        impl AsFd for $T {
            fn as_fd(&self) -> BorrowedFd<'_> {
                let $T($($Inner)?(descriptor)) = self;
                descriptor.as_fd()
            }
        }

        impl AsRawFd for $T {
            fn as_raw_fd(&self) -> RawFd {
                let $T($($Inner)?(descriptor)) = self;
                descriptor.as_raw_fd()
            }
        }

        impl IntoRawFd for $T {
            fn into_raw_fd(self) -> RawFd {
                OwnedFd::from(self).into_raw_fd()
            }
        }

        impl FromRawFd for $T {
            #[partial]
            unsafe fn from_raw_fd(descriptor: RawFd) -> $T {
                $T::from(unsafe { OwnedFd::from_raw_fd(descriptor) })
            }
        }

        impl From<OwnedFd> for $T {
            fn from(descriptor: OwnedFd) -> $T {
                $T($($Inner)?(descriptor))
            }
        }

        impl From<$T> for OwnedFd {
            fn from(owner: $T) -> OwnedFd {
                let $T($($Inner)?(descriptor)) = owner;
                descriptor
            }
        }
    };
}

pub(crate) use descriptor_impls;

macro_rules! standard_streams {
    ($($Stream:ty = $descriptor:literal),*) => {$(
        impl AsRawFd for $Stream {
            fn as_raw_fd(&self) -> RawFd {
                $descriptor
            }
        }

        impl AsFd for $Stream {
            fn as_fd(&self) -> BorrowedFd<'_> {
                BorrowedFd::new($descriptor)
            }
        }
    )*};
}

standard_streams!(Stdin = 0, StdinLock<'_> = 0, Stdout = 1, StdoutLock<'_> = 1, Stderr = 2, StderrLock<'_> = 2);
