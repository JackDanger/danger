//! Archive downloading, tar entry validation, atomic extraction, and temporary staging directories.

use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::sha256::sha256_file;
use super::{executable, normalize_sha256, Manifest};

static TEMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

pub(crate) fn download_file(url: &str, dest: &Path) -> Result<(), String> {
    let curl = Command::new("curl")
        .args(["-fsSL", "--proto", "=https,http", "-o"])
        .arg(dest)
        .arg(url)
        .output();
    match curl {
        Ok(out) if out.status.success() => return Ok(()),
        Ok(out) => {
            let err = String::from_utf8_lossy(&out.stderr);
            return Err(format!(
                "curl failed for {url}: {}",
                err.trim().lines().next().unwrap_or("download failed")
            ));
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("cannot run curl for {url}: {e}")),
    }
    let wget = Command::new("wget")
        .args(["-q", "-O"])
        .arg(dest)
        .arg(url)
        .output()
        .map_err(|e| {
            format!("cannot download {url}: neither curl nor wget is available ({e})")
        })?;
    if !wget.status.success() {
        let err = String::from_utf8_lossy(&wget.stderr);
        return Err(format!(
            "wget failed for {url}: {}",
            err.trim().lines().next().unwrap_or("download failed")
        ));
    }
    Ok(())
}

pub(crate) fn validate_tar_entries(archive: &Path) -> Result<(), String> {
    let out = Command::new("tar")
        .args(["-tzf"])
        .arg(archive)
        .output()
        .map_err(|e| format!("cannot run tar to inspect {}: {e}", archive.display()))?;
    if !out.status.success() {
        return Err(format!(
            "cannot read archive {}: {}",
            archive.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let listing = String::from_utf8_lossy(&out.stdout);
    for entry in listing.lines() {
        if entry.is_empty() {
            continue;
        }
        let path = Path::new(entry);
        if path.is_absolute()
            || path.components().any(|c| {
                matches!(
                    c,
                    Component::ParentDir | Component::RootDir | Component::Prefix(_)
                )
            })
        {
            return Err(format!(
                "refusing to extract unsafe archive path `{entry}` from {}",
                archive.display()
            ));
        }
    }
    Ok(())
}

/// The extracted root of a staged archive: the directory that holds the
/// expected entry at its top, whether the archive wraps one directory or not.
pub(crate) fn find_extracted_root(stage: &Path, expected: &str) -> Result<PathBuf, String> {
    if stage.join(expected).is_file() {
        return Ok(stage.to_path_buf());
    }
    let mut dirs = Vec::new();
    for entry in fs::read_dir(stage)
        .map_err(|e| format!("cannot inspect extracted archive {}: {e}", stage.display()))?
    {
        let entry = entry.map_err(|e| format!("cannot read staging entry: {e}"))?;
        let path = entry.path();
        if path.is_dir() {
            dirs.push(path);
        }
    }
    if dirs.len() == 1 && dirs[0].join(expected).is_file() {
        return Ok(dirs.remove(0));
    }
    Err(format!("archive does not contain {expected} at its root"))
}

pub(crate) fn install_from_archive(
    archive: &Path,
    dest: &Path,
    expected_target: &str,
    expected_sha256: Option<&str>,
    force: bool,
) -> Result<Manifest, String> {
    if !archive.is_file() {
        return Err(format!("archive not found: {}", archive.display()));
    }
    if let Some(expected) = expected_sha256 {
        let actual = sha256_file(archive)?;
        let expected_norm = normalize_sha256(expected, "expected SHA-256")?;
        if actual != expected_norm {
            return Err(format!(
                "SHA-256 mismatch for {}:\n  expected: {expected_norm}\n  actual:   {actual}",
                archive.display()
            ));
        }
    }
    if dest.exists() && !force {
        let non_empty = fs::read_dir(dest)
            .map(|mut it| it.next().is_some())
            .unwrap_or(true);
        if non_empty {
            return Err(format!(
                "toolchain already installed at {}. Pass --force to replace it.",
                dest.display()
            ));
        }
    }

    validate_tar_entries(archive)?;

    let parent = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)
        .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;

    let stage = TempDir::new(parent, ".danger-toolchain-stage")?;
    let status = Command::new("tar")
        .arg("-xzf")
        .arg(archive)
        .arg("-C")
        .arg(&stage.path)
        .output()
        .map_err(|e| format!("cannot run tar to extract {}: {e}", archive.display()))?;
    if !status.status.success() {
        return Err(format!(
            "tar failed extracting {}: {}",
            archive.display(),
            String::from_utf8_lossy(&status.stderr).trim()
        ));
    }

    let root = find_extracted_root(&stage.path, "bin/rattle")?;
    let rattle_bin = root.join("bin/rattle");
    if !executable(&rattle_bin) {
        return Err(format!(
            "extracted archive has non-executable {}",
            rattle_bin.display()
        ));
    }
    if !root.join("rattle/library/core/src/lib.rt").is_file() && !root.join("mir").is_dir() {
        return Err(
            "extracted archive is missing rattle/library/core/src/lib.rt (and has no prebuilt mir/)"
                .into(),
        );
    }

    let manifest = Manifest::read_from(&root)?;
    if !expected_target.is_empty() && manifest.target != expected_target {
        return Err(format!(
            "toolchain target mismatch: archive is for `{}`, expected `{expected_target}`.\n  \
             Pass --target {} if you intend to install it.",
            manifest.target, manifest.target
        ));
    }
    let actual_rattle_sha = sha256_file(&rattle_bin)?;
    if actual_rattle_sha != manifest.rattle_sha256 {
        return Err(format!(
            "bin/rattle SHA-256 mismatch against manifest.txt:\n  expected: {}\n  actual:   {actual_rattle_sha}",
            manifest.rattle_sha256
        ));
    }
    if let Some(ref expected_mir_llvm) = manifest.mir_llvm_sha256 {
        let mir_llvm_bin = root.join("mir-llvm/target/release/mir-llvm");
        if !executable(&mir_llvm_bin) {
            return Err("manifest.txt lists mir-llvm, but mir-llvm/target/release/mir-llvm is missing or not executable".into());
        }
        let actual_mir_llvm = sha256_file(&mir_llvm_bin)?;
        if &actual_mir_llvm != expected_mir_llvm {
            return Err(format!(
                "mir-llvm SHA-256 mismatch against manifest.txt:\n  expected: {expected_mir_llvm}\n  actual:   {actual_mir_llvm}"
            ));
        }
    }

    // Atomically swap into destination, keeping a backup to roll back if rename fails.
    let backup = if dest.exists() {
        let backup_path = unique_sibling(parent, ".danger-toolchain-backup");
        fs::rename(dest, &backup_path).map_err(|e| {
            format!(
                "cannot replace existing toolchain at {}: {e}",
                dest.display()
            )
        })?;
        Some(backup_path)
    } else {
        None
    };

    if let Err(e) = fs::rename(&root, dest) {
        if let Some(ref backup_path) = backup {
            let _ = fs::rename(backup_path, dest);
        }
        return Err(format!("cannot move toolchain into {}: {e}", dest.display()));
    }

    if let Some(backup_path) = backup {
        let _ = fs::remove_dir_all(&backup_path);
    }

    Ok(manifest)
}

fn unique_sibling(parent: &Path, prefix: &str) -> PathBuf {
    let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    parent.join(format!("{prefix}.{}.{n}", std::process::id()))
}

pub(crate) struct TempDir {
    pub(crate) path: PathBuf,
}

impl TempDir {
    pub(crate) fn new(parent: &Path, prefix: &str) -> Result<Self, String> {
        for _ in 0..32 {
            let path = unique_sibling(parent, prefix);
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "cannot create temporary directory {}: {e}",
                        path.display()
                    ))
                }
            }
        }
        Err(format!(
            "cannot allocate temporary directory under {}",
            parent.display()
        ))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}
