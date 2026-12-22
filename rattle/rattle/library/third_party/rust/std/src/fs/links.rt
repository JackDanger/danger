//===----------------------------------------------------------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! Hard and symbolic links.

use crate::env;
use crate::fs::extended::{self, AT_SYMLINK_NOFOLLOW};
use crate::fs::file::AT_FDCWD;
use crate::fs::status::STATUS_BYTES;
use crate::fs::system::{PATH_BYTES, USUAL_PATH_BYTES, start_of, to_string, to_unit};
use crate::fs::{AsPath, Metadata, metadata};
use crate::ffi::{OsString, RefOsStr};
use crate::io::{self, Error, ErrorKind};
use crate::os::fd::checked;
use crate::os::linux;
use crate::path::{PathBuf, RefPath};
use crate::vec::Vec;

/// Linux's own limit for one path.
const MAX_LINKS: u32 = 40;
const TOO_MANY_LINKS: i32 = 40;

#[partial]
#[never_panics]
#[unconfined]
pub fn hard_link<P: AsPath + Drop, Q: AsPath + Drop>(original: P, link: Q) -> io::Result<()> {
    let (original, link) = (to_string(original)?, to_string(link)?);
    to_unit(linux::linkat(AT_FDCWD, original.as_slice(), AT_FDCWD, link.as_slice(), 0))
}

#[partial]
#[never_panics]
#[unconfined]
pub fn symlink<P: AsPath + Drop, Q: AsPath + Drop>(original: P, link: Q) -> io::Result<()> {
    let (original, link) = (to_string(original)?, to_string(link)?);
    to_unit(linux::symlink(original.as_slice(), link.as_slice()))
}

#[partial]
#[never_panics]
#[unconfined]
pub fn read_link<P: AsPath + Drop>(path: P) -> io::Result<PathBuf> {
    let (path, mut usual) = (to_string(path)?, [0; USUAL_PATH_BYTES as usize]);
    let count = checked(linux::readlink(path.as_slice(), &mut usual, USUAL_PATH_BYTES))?;
    if count < usual.len() {
        return Ok(PathBuf::from(RefOsStr::from_bytes(usual.split_at(count).0)));
    }

    // Linux cuts a target that doesn't fit.
    let mut longest = [0; PATH_BYTES as usize];
    let count = checked(linux::readlink(path.as_slice(), &mut longest, PATH_BYTES))?;
    Ok(PathBuf::from(RefOsStr::from_bytes(start_of(&longest, count))))
}

/// Like `metadata`, but it describes a symbolic link itself.
#[partial]
#[never_panics]
#[unconfined]
pub fn symlink_metadata<P: AsPath + Drop>(path: P) -> io::Result<Metadata> {
    let path = to_string(path)?;
    if let Some(answer) = extended::status(AT_FDCWD, path.as_slice(), AT_SYMLINK_NOFOLLOW) {
        return extended::described(answer);
    }
    let mut status = [0; STATUS_BYTES];
    to_unit(linux::lstat(path.as_slice(), &mut status))?;
    Ok(Metadata::of(&status))
}

/// A broken symbolic link doesn't exist.
#[partial]
#[never_panics]
#[unconfined]
pub fn exists<P: AsPath + Drop>(path: P) -> io::Result<bool> {
    match metadata(path.as_ref()) {
        Ok(_) => Ok(true),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error),
    }
}

/// An absolute path to the same file, with no `..` or symbolic link.
#[partial]
#[never_panics]
#[unconfined]
pub fn canonicalize<P: AsPath + Drop>(path: P) -> io::Result<PathBuf> {
    // Components don't show that `file/` or `file/..` is an error.
    let path = path.as_ref();
    metadata(path)?;

    let mut resolved = if path.is_absolute() { PathBuf::new() } else { env::current_dir()? };
    let (mut pending, mut links) = (Vec::new(), 0);
    push_reversed(&mut pending, path);

    while let Some(name) = pending.pop() {
        if name.as_os_str().as_bytes() == "..".as_bytes() {
            resolved.pop();
            continue;
        }
        resolved.push(name);
        if symlink_metadata(&resolved)?.is_symlink() {
            if links >= MAX_LINKS {
                return Err(Error::from_raw_os_error(TOO_MANY_LINKS));
            }
            links += 1;
            push_reversed(&mut pending, read_link(&resolved)?.as_path());
            resolved.pop();
        }
    }
    Ok(resolved)
}

#[partial]
#[never_panics]
fn push_reversed(pending: &mut Vec<OsString>, path: RefPath<'_>) {
    for name in path.iter().rev() {
        if name.as_bytes() != ".".as_bytes() {
            pending.push(name.to_os_string());
        }
    }
}
