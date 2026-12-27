//! Finds the compiler that `rustc` stands for.
//!
//! Under rustup, `rustc` is a small program that finds the real one each time, and takes longer to do
//! it than some models take to compile. What it answers is kept beside the builds, under a name made
//! of all that it decides by.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::cli::toolchain::sha256_bytes;

/// The real compiler if rustup chose it, or else `rustc`. `cache` holds the answer.
pub(crate) fn real(cache: &Path) -> PathBuf {
    rustups(cache).unwrap_or_else(|| PathBuf::from("rustc"))
}

fn rustups(cache: &Path) -> Option<PathBuf> {
    let exe = std::env::consts::EXE_SUFFIX;
    let path = std::env::var_os("PATH")?;
    let bin = std::env::split_paths(&path).find(|dir| dir.join(format!("rustc{exe}")).is_file())?;
    // Any other `rustc` may be a script that adds options of its own.
    if !bin.join(format!("rustup{exe}")).is_file() {
        return None;
    }
    let home = std::env::var_os("RUSTUP_HOME").map(PathBuf::from).or_else(|| Some(std::env::home_dir()?.join(".rustup")))?;
    let toolchains = home.join("toolchains");
    let kept = cache.join(format!("compiler-{}", &sha256_bytes(&decides(&bin, &home)?)[..16]));
    let ours = |found: &PathBuf| found.starts_with(&toolchains) && found.is_file();
    if let Some(found) = std::fs::read_to_string(&kept).ok().map(PathBuf::from).filter(ours) {
        return Some(found);
    }
    let output = Command::new("rustc").args(["--print", "sysroot"]).output().ok().filter(|o| o.status.success())?;
    let root = PathBuf::from(String::from_utf8(output.stdout).ok()?.trim());
    let found = Some(root.join("bin").join(format!("rustc{exe}"))).filter(ours)?;
    // Written whole or not at all, since another command may read it now.
    let own = cache.join(format!("compiler-own-{}", std::process::id()));
    let _ = std::fs::create_dir_all(cache);
    if std::fs::write(&own, found.to_str()?).is_ok() {
        let _ = std::fs::rename(&own, &kept);
    }
    Some(found)
}

/// Everything that rustup chooses a toolchain by.
fn decides(bin: &Path, home: &Path) -> Option<Vec<u8>> {
    let here = std::env::current_dir().ok()?;
    let mut all = Vec::new();
    let mut add = |bytes: &[u8]| {
        all.extend((bytes.len() as u64).to_le_bytes());
        all.extend(bytes);
    };
    let words: [OsString; 4] = [bin.into(), home.into(), here.clone().into(), std::env::var_os("RUSTUP_TOOLCHAIN").unwrap_or_default()];
    for word in &words {
        add(word.as_encoded_bytes());
    }
    let settings = [home.join("settings.toml"), PathBuf::from("/etc/rustup/settings.toml")];
    let files = here.ancestors().flat_map(|dir| [dir.join("rust-toolchain"), dir.join("rust-toolchain.toml")]);
    for file in settings.into_iter().chain(files) {
        add(&std::fs::read(file).unwrap_or_default());
    }
    Some(all)
}
