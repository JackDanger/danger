// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing a cache file whole or not at all: [`write_atomic`].

/// Write `bytes` to `path` whole or not at all: a temporary beside it that this call alone made
/// ([`write_temporary_beside`]), renamed into place, so a concurrent reader never sees a torn file
/// and no two writers ever write one temporary. A write or rename that fails (a full disk, a
/// directory that cannot be written) takes its temporary away again; one left by a process that
/// died mid-write is swept when a later `antt check DIR` starts.
pub(crate) fn write_atomic(path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
    #[cfg(antt_second_reading)]
    if crate::second_reading::the_cache_is_shut() {
        return Ok(());
    }
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let tmp = write_temporary_beside(path, bytes, now)?;
    let renamed = std::fs::rename(&tmp, path);
    if renamed.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    renamed
}

/// How many names [`write_temporary_beside`] tries before it gives the write up.
pub(crate) const TEMPORARY_NAMES_TRIED: u32 = 16;

/// Make a NEW file beside `path` holding `bytes` and return its name,
/// `<path>.tmp.<process id>.<number in hex>`: the number is `first` (the
/// caller's clock, in nanoseconds) or, while that name is taken, the next,
/// [`TEMPORARY_NAMES_TRIED`] tries in all. `create_new` makes the operating system refuse a name
/// that exists, so no two writers ever write one temporary, even with equal process ids (two
/// threads of one process; two containers over one cache directory). `sweep_stale_temporaries`
/// in crates/antt's `sweep` module parses this shape: change the two together. A write that
/// fails removes the file.
pub(crate) fn write_temporary_beside(
    path: &std::path::Path,
    bytes: &[u8],
    first: u128,
) -> std::io::Result<std::path::PathBuf> {
    use std::io::Write;
    let mut number = first;
    let mut tried = 0;
    loop {
        let mut tmp = path.as_os_str().to_os_string();
        tmp.push(format!(".tmp.{}.{number:x}", std::process::id()));
        let tmp = std::path::PathBuf::from(tmp);
        tried += 1;
        let made = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp);
        match made {
            Ok(mut file) => {
                let written = file.write_all(bytes);
                drop(file);
                return match written {
                    Ok(()) => Ok(tmp),
                    Err(e) => {
                        let _ = std::fs::remove_file(&tmp);
                        Err(e)
                    }
                };
            }
            Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => return Err(e),
            Err(_) if tried < TEMPORARY_NAMES_TRIED => number = number.wrapping_add(1),
            Err(_) => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::AlreadyExists,
                    format!(
                        "{tried} temporary file names in a row beside {} are taken, the last of them {}: delete the files named *.oantt.tmp.* in {}",
                        path.display(),
                        tmp.display(),
                        path.parent().unwrap_or(path).display()
                    ),
                ));
            }
        }
    }
}
