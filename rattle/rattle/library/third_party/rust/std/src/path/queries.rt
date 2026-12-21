// Modified by Anthropic, 2026-12-14

//! What asks the file system about a path. The methods that give a `bool` take any error as a no.

use crate::env;
use crate::fs::{self, AsPath, Metadata, ReadDir};
use crate::io::{self, Error, message};
use crate::path::{PathBuf, RefPath};

/// The path from the root, with its `..` and links unresolved. The file needn't exist.
#[partial]
#[never_panics]
#[unconfined]
pub fn absolute<P: AsPath + Drop>(path: P) -> io::Result<PathBuf> {
    let path = path.as_ref();
    if path.bytes().is_empty() {
        return Err(Error::with_message(message!(InvalidInput, "cannot make an empty path absolute")));
    }

    let whole = if path.is_absolute() { path.to_path_buf() } else { env::current_dir()?.as_path().join(path) };

    // POSIX lets exactly two separators at the start mean something else.
    let is_doubled = path.bytes().starts_with("//".as_bytes()) && !path.bytes().starts_with("///".as_bytes());
    let mut tidy = PathBuf::from(if is_doubled { "//" } else { "/" });
    let mut parts = whole.as_path().components();
    parts.next();
    while let Some(part) = parts.next() {
        tidy.push(part);
    }
    if path.bytes().ends_with("/".as_bytes()) {
        tidy.push("");
    }
    Ok(tidy)
}

impl RefPath<'_> {
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn exists(self) -> bool {
        fs::metadata(self).is_ok()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_exists(self) -> io::Result<bool> {
        fs::exists(self)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn is_file(self) -> bool {
        matches!(fs::metadata(self), Ok(found) if found.is_file())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn is_dir(self) -> bool {
        matches!(fs::metadata(self), Ok(found) if found.is_dir())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn is_symlink(self) -> bool {
        matches!(fs::symlink_metadata(self), Ok(found) if found.is_symlink())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn metadata(self) -> io::Result<Metadata> {
        fs::metadata(self)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn symlink_metadata(self) -> io::Result<Metadata> {
        fs::symlink_metadata(self)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn read_dir(self) -> io::Result<ReadDir> {
        fs::read_dir(self)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn read_link(self) -> io::Result<PathBuf> {
        fs::read_link(self)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn canonicalize(self) -> io::Result<PathBuf> {
        fs::canonicalize(self)
    }
}
