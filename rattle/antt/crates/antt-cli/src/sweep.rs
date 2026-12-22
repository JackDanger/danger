// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt check DIR` first removes the temporary files that interrupted checks left in the cache.

use std::path::Path;
use std::time::Duration;

/// [`sweep_stale_temporaries`] removes a temporary file an interrupted check left in the cache
/// (`<file>.tmp.<pid>.<number>` beside the artifact or record pack `<file>` that it was to become) if its
/// process is gone AND it is at least this old (the age guards a writer whose pid this process
/// cannot see — one in another pid namespace sharing the cache directory — for longer than any
/// write takes).
const STALE_TEMPORARY: Duration = Duration::from_secs(600);

/// Remove the temporaries interrupted checks left in the cache: files named
/// `<name>.oantt.tmp.<pid>.<number>` (the number in hex) or `judged.tmp.<pid>.<number>` (also `judged-with-holes` and `built-in`), directly inside one of the cache's folders
/// ([`antt_elab::session::Cache::folders`]), whose process no longer exists in THIS process's own
/// process table and which are at least [`STALE_TEMPORARY`] old. antt_elab's `atomic_write` module
/// makes these names: change the two together. Returns how many went.
pub(crate) fn sweep_stale_temporaries(cache_dir: &Path) -> usize {
    let mut removed = 0;
    let cache = antt_elab::session::Cache {
        dir: cache_dir.to_path_buf(),
        threads: 0,
    };
    for folder in cache.folders() {
        let Ok(files) = std::fs::read_dir(folder) else {
            continue;
        };
        for f in files.flatten() {
            let name = f.file_name();
            let Some(name) = name.to_str() else { continue };
            let Some((stem, rest)) = name.rsplit_once(".tmp.") else {
                continue;
            };
            let Some((pid, number)) = rest.split_once('.') else {
                continue;
            };
            // (a cached file's temporary: the directory may hold what other programs left)
            if !(stem.ends_with(".oantt")
                || ["judged", "judged-with-holes", "built-in"].contains(&stem))
                || pid.is_empty()
                || !pid.bytes().all(|b| b.is_ascii_digit())
                || number.is_empty()
                || !number.bytes().all(|b| b.is_ascii_hexdigit())
            {
                continue;
            }
            let Ok(pid) = pid.parse::<u32>() else {
                continue;
            };
            let old_enough = f
                .metadata()
                .ok()
                .filter(std::fs::Metadata::is_file)
                .and_then(|m| m.modified().ok())
                .and_then(|m| m.elapsed().ok())
                .is_some_and(|age| age >= STALE_TEMPORARY);
            if old_enough
                && !antt_process_sys::pid_alive(pid)
                && std::fs::remove_file(f.path()).is_ok()
            {
                removed += 1;
            }
        }
    }
    removed
}
