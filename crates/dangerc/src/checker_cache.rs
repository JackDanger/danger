//! Reuse an executable only when its bytes match a successful build.
//! Times, paths and equal sizes alone never establish equality.
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};

fn equal(left: &Path, right: &Path) -> std::io::Result<bool> {
    let mut left = File::open(left)?;
    let mut right = File::open(right)?;
    let a = left.metadata()?;
    let b = right.metadata()?;
    if !a.is_file() || !b.is_file() || a.len() != b.len() {
        return Ok(false);
    }
    let (mut a, mut b) = ([0; 16384], [0; 16384]);
    loop {
        let n = left.read(&mut a)?;
        if n == 0 {
            return Ok(right.read(&mut b)? == 0);
        }
        right.read_exact(&mut b[..n])?;
        if a[..n] != b[..n] {
            return Ok(false);
        }
    }
}

pub(crate) fn identical(left: &Path, right: &Path) -> bool {
    left.is_file() && right.is_file() && equal(left, right).unwrap_or(false)
}

/// Some Cargo versions replace the executable on every build, even when
/// fresh. On macOS the first launch of each new file is expensive. Pin
/// the actual Cargo output with a hard link under the checker's lock.
/// Missing hard links, a read-only cache or a different filesystem just
/// use the freshly built binary. Never skip Cargo's dependency checks.
#[cfg(target_os = "macos")]
pub(crate) fn executable(dir: &Path, built: PathBuf) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let cached = dir.join("checker");
    if cached
        .symlink_metadata()
        .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        && identical(&cached, &built)
    {
        return cached;
    }
    let _ = std::fs::remove_file(&cached);
    if std::fs::hard_link(&built, &cached).is_ok() {
        cached
    } else {
        built
    }
}

#[cfg(not(target_os = "macos"))]
pub(crate) fn executable(_: &Path, built: PathBuf) -> PathBuf {
    built
}
