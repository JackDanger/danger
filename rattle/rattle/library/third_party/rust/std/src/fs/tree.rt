// Modified by Anthropic, 2026-12-14

//! Making and removing directories.

use crate::ffi::OsString;
use crate::fmt::Debug;
use crate::fs::directory::O_DIRECTORY;
use crate::fs::file::{AT_FDCWD, READING};
use crate::fs::remove::AT_REMOVEDIR;
use crate::fs::system::{to_string, to_unit};
use crate::fs::{AsPath, ReadDir, remove_file, symlink_metadata};
use crate::io::{self, ErrorKind};
use crate::os::fd::checked;
use crate::os::linux;
use crate::path::RefPath;
use crate::vec::Vec;

const O_NOFOLLOW: u32 = 0o400000;

const NOT_A_DIRECTORY: i32 = 20;
const IS_A_LINK: i32 = 40;

#[partial]
#[never_panics]
#[unconfined]
pub fn create_dir<P: AsPath + Drop>(path: P) -> io::Result<()> {
    DirBuilder::new().create(path)
}

#[partial]
#[never_panics]
#[unconfined]
pub fn create_dir_all<P: AsPath + Drop>(path: P) -> io::Result<()> {
    DirBuilder::new().recursive(true).create(path)
}

#[derive(Debug, Drop)]
pub struct DirBuilder {
    mode: u32,
    recursive: bool,
}

impl DirBuilder {
    pub fn new() -> DirBuilder {
        DirBuilder { mode: 0o777, recursive: false }
    }

    /// Whether to make missing parents too, and to accept a directory that exists.
    pub fn recursive(&mut self, recursive: bool) -> &mut DirBuilder {
        self.recursive = recursive;
        self
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn create<P: AsPath + Drop>(&self, path: P) -> io::Result<()> {
        if self.recursive { self.create_all(path.as_ref()) } else { self.create_one(path.as_ref()) }
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn create_all(&self, path: RefPath<'_>) -> io::Result<()> {
        let mut missing = Vec::new();
        for ancestor in path.ancestors() {
            if ancestor.as_os_str().is_empty() {
                break;
            }
            match self.create_one(ancestor) {
                Ok(()) => break,
                Err(error) if error.kind() == ErrorKind::NotFound => missing.push(ancestor),
                Err(error) => return Err(error),
            }
        }
        while let Some(next) = missing.pop() {
            self.create_one(next)?;
        }
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn create_one(&self, path: RefPath<'_>) -> io::Result<()> {
        let string = to_string(path)?;
        let outcome = to_unit(linux::mkdir(string.as_slice(), self.mode));
        if outcome.is_err() && self.recursive && path.is_dir() { Ok(()) } else { outcome }
    }
}

pub trait DirBuilderExt {
    /// The permissions of each new directory, before the umask.
    fn mode(&mut self, mode: u32) -> &mut Self;
}

impl DirBuilderExt for DirBuilder {
    fn mode(&mut self, mode: u32) -> &mut DirBuilder {
        self.mode = mode;
        self
    }
}

/// It has to be empty.
#[partial]
#[never_panics]
#[unconfined]
pub fn remove_dir<P: AsPath + Drop>(path: P) -> io::Result<()> {
    let path = to_string(path)?;
    to_unit(linux::rmdir(path.as_slice()))
}

/// It follows no symbolic link below the path, even one that is made meanwhile, since it names each
/// file by its open parent.
#[partial]
#[never_panics]
#[unconfined]
pub fn remove_dir_all<P: AsPath + Drop>(path: P) -> io::Result<()> {
    let path = path.as_ref();
    if symlink_metadata(path)?.is_symlink() {
        return remove_file(path);
    }

    let mut open = Vec::new();
    open.push(Emptied::open(AT_FDCWD, &path.as_os_str().to_os_string())?);
    while let Some(mut directory) = open.pop() {
        let Some(entry) = directory.entries.next() else {
            remove_in(directory.parent, &directory.name, AT_REMOVEDIR)?;
            continue;
        };
        let (parent, name) = (directory.descriptor, entry?.file_name());
        open.push(directory);

        match Emptied::open(parent, &name) {
            Ok(child) => open.push(child),
            Err(error) if matches!(error.raw_os_error(), Some(NOT_A_DIRECTORY | IS_A_LINK)) => remove_in(parent, &name, 0)?,
            Err(error) if error.kind() == ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

/// A directory that is being emptied. Its entries keep its descriptor open.
struct Emptied {
    parent: u32,
    name: OsString,
    descriptor: u32,
    entries: ReadDir,
}

impl Emptied {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn open(parent: u32, name: &OsString) -> io::Result<Emptied> {
        let string = to_string(name)?;
        let opened = checked(linux::openat(parent, string.as_slice(), READING + O_DIRECTORY + O_NOFOLLOW, 0))?;
        let descriptor = (opened & 0xffff_ffff) as u32;
        Ok(Emptied { parent, name: name.clone(), descriptor, entries: ReadDir::new(descriptor, name.as_ref()) })
    }
}

/// A derived drop would have to end.
impl Drop for Emptied {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

/// Someone else may have removed it already.
#[partial]
#[never_panics]
#[unconfined]
fn remove_in(parent: u32, name: &OsString, flags: u32) -> io::Result<()> {
    let string = to_string(name)?;
    match to_unit(linux::unlinkat(parent, string.as_slice(), flags)) {
        Err(error) if error.kind() != ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
}
