// Modified by Anthropic, 2026-12-14

//! A file's kind and its permissions, which are both in its mode.

use crate::fmt::{self, Debug, Formatter};
use crate::fs::AsPath;
use crate::fs::status::{DIRECTORY, REGULAR};
use crate::fs::system::{to_string, to_unit};
use crate::io;
use crate::os::linux;

const FIFO: u32 = 1;
const CHARACTER_DEVICE: u32 = 2;
const BLOCK_DEVICE: u32 = 6;
const SYMBOLIC_LINK: u32 = 10;
const SOCKET: u32 = 12;

/// The owner's, the group's and everyone else's.
const MAY_WRITE: u32 = 0o222;

/// Bits 12 to 15 of a mode.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FileType(pub(super) u32);

impl FileType {
    pub fn is_dir(&self) -> bool {
        self.0 == DIRECTORY
    }

    pub fn is_file(&self) -> bool {
        self.0 == REGULAR
    }

    pub fn is_symlink(&self) -> bool {
        self.0 == SYMBOLIC_LINK
    }
}

pub trait FileTypeExt {
    fn is_block_device(&self) -> bool;
    fn is_char_device(&self) -> bool;
    fn is_fifo(&self) -> bool;
    fn is_socket(&self) -> bool;
}

impl FileTypeExt for FileType {
    fn is_block_device(&self) -> bool {
        self.0 == BLOCK_DEVICE
    }

    fn is_char_device(&self) -> bool {
        self.0 == CHARACTER_DEVICE
    }

    fn is_fifo(&self) -> bool {
        self.0 == FIFO
    }

    fn is_socket(&self) -> bool {
        self.0 == SOCKET
    }
}

impl Debug for FileType {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("FileType")
            .field("is_file", &self.is_file())
            .field("is_dir", &self.is_dir())
            .field("is_symlink", &self.is_symlink())
            .finish_non_exhaustive()
    }
}

/// Changing one changes no file until it is passed to `set_permissions`.
#[derive(Clone, Debug, Drop, PartialEq, Eq)]
pub struct Permissions {
    pub(super) mode: u32,
}

impl Permissions {
    /// Whether nobody at all has the permission to write.
    pub fn readonly(&self) -> bool {
        self.mode & MAY_WRITE == 0
    }

    /// With `false`, everybody may write.
    pub fn set_readonly(&mut self, readonly: bool) {
        self.mode = if readonly { self.mode & !MAY_WRITE } else { self.mode | MAY_WRITE };
    }
}

pub trait PermissionsExt {
    fn from_mode(mode: u32) -> Self;
    fn mode(&self) -> u32;
    fn set_mode(&mut self, mode: u32);
}

impl PermissionsExt for Permissions {
    fn from_mode(mode: u32) -> Permissions {
        Permissions { mode }
    }

    fn mode(&self) -> u32 {
        self.mode
    }

    fn set_mode(&mut self, mode: u32) {
        self.mode = mode;
    }
}

#[partial]
#[never_panics]
#[unconfined]
pub fn set_permissions<P: AsPath + Drop>(path: P, permissions: Permissions) -> io::Result<()> {
    let path = to_string(path)?;
    to_unit(linux::chmod(path.as_slice(), permissions.mode))
}
