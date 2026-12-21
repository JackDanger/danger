// Modified by Anthropic, 2026-12-14

use core::mem::ManuallyDrop;
use crate::fmt::{self, Debug, Formatter};
use crate::io::{self, Error};
use crate::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, RawFd};
use crate::os::linux;

const F_DUPFD_CLOEXEC: u32 = 1030;

/// A copy doesn't take the place of a standard stream that is closed.
const FIRST_COPY: u32 = 3;

/// A system call's answer, as a count or an error.
pub(crate) fn checked(answer: isize) -> io::Result<usize>
    ensures { specs.io.IsAnswer answer → result ≡ specs.io.decode Ok Err answer }
{
    if answer >= -4095 && answer < 0 {
        return Err(Error::from_raw_os_error(-answer as i32));
    }
    Ok(answer.cast_unsigned())
}

/// A descriptor that is closed when it is dropped, which only unconfined code can do.
pub struct OwnedFd {
    pub(crate) descriptor: u32,
}

impl OwnedFd {
    /// Takes the answer of a call that gives a descriptor.
    pub(crate) fn from_answer(answer: isize) -> io::Result<OwnedFd> {
        Ok(OwnedFd { descriptor: (checked(answer)? & 0xffff_ffff) as u32 })
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(super) fn copy_of(descriptor: u32) -> io::Result<OwnedFd> {
        OwnedFd::from_answer(linux::fcntl_dupfd_cloexec(descriptor, F_DUPFD_CLOEXEC, FIRST_COPY))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> io::Result<OwnedFd> {
        OwnedFd::copy_of(self.descriptor)
    }
}

impl Drop for OwnedFd {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self) {
        unsafe { linux::close(self.descriptor) };
    }
}

impl AsFd for OwnedFd {
    fn as_fd(&self) -> BorrowedFd<'_> {
        BorrowedFd::new(self.as_raw_fd())
    }
}

impl AsRawFd for OwnedFd {
    fn as_raw_fd(&self) -> RawFd {
        self.descriptor.cast_signed()
    }
}

impl IntoRawFd for OwnedFd {
    fn into_raw_fd(self) -> RawFd {
        ManuallyDrop::new(self).descriptor.cast_signed()
    }
}

impl FromRawFd for OwnedFd {
    #[partial]
    unsafe fn from_raw_fd(descriptor: RawFd) -> OwnedFd {
        core::assert!(descriptor != -1);
        OwnedFd { descriptor: descriptor.cast_unsigned() }
    }
}

impl Debug for OwnedFd {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("OwnedFd").field("fd", &self.as_raw_fd()).finish()
    }
}
