//! Branch protection for a `--lib` archive on aarch64 Linux.
//!
//! A host that links with `-z force-bti` or `-z bti-report=error` needs every object of the archive
//! to carry `GNU_PROPERTY_AARCH64_FEATURE_1_BTI` and `_PAC`. The program is compiled with
//! `-Zbranch-protection=bti,pac-ret`, and so is the standard library it links: the stock one is
//! built without, so a nightly `cargo -Zbuild-std` builds one once into the shared cache, and the
//! program is compiled against that sysroot. The same build gives the standard library for musl
//! (`--libc musl`), for a host that links musl instead of glibc.

use std::path::{Path, PathBuf};
use std::process::Command;

/// What every object is compiled with.
pub const FLAGS: &str = "-Zbranch-protection=bti,pac-ret";


/// Whether a `--lib` build for `target` is protected: on aarch64 Linux, unless
/// `DANGER_BRANCH_PROTECTION=off`.
pub fn wanted(target: crate::backend::Target) -> bool {
    cfg!(target_os = "linux")
        && std::env::consts::ARCH == "aarch64"
        && target == crate::backend::Target::Aarch64
        && std::env::var("DANGER_BRANCH_PROTECTION").map_or(true, |v| v != "off")
}

/// The Linux target triple of this machine's architecture, for `libc` (`gnu` or `musl`).
pub fn triple(libc: &str) -> String {
    format!("{}-unknown-linux-{libc}", std::env::consts::ARCH)
}

/// The compiler that takes `-Z` options, and a sysroot whose standard library is built for `triple`
/// with `flags`.
pub struct Toolchain {
    pub rustc: PathBuf,
    pub sysroot: PathBuf,
    pub triple: String,
    pub flags: Vec<String>,
}

impl Toolchain {
    /// The rustc options that compile the program against [`Toolchain::sysroot`].
    pub fn options(&self) -> Vec<String> {
        let mut options = self.flags.clone();
        options.extend(["--sysroot".to_string(), self.sysroot.display().to_string(), "--target".to_string(), self.triple.clone()]);
        options
    }
}

/// Finds the nightly compiler and builds, once per compiler, target and flags, the standard library.
pub fn toolchain(cache: &Path, triple: &str, protected: bool, verbose: bool) -> Result<Toolchain, String> {
    let rustc = nightly()?;
    let flags: Vec<String> = if protected { vec![FLAGS.to_string()] } else { Vec::new() };
    let version = Command::new(&rustc).arg("-vV").output().map_err(|e| format!("cannot run {}: {e}", rustc.display()))?;
    let key = crate::cli::toolchain::sha256_bytes(&[version.stdout.as_slice(), flags.join(" ").as_bytes(), triple.as_bytes()].concat());
    let root = cache.join(format!("std-{triple}-{}", &key[..16]));
    let sysroot = root.join("sysroot");
    if sysroot.join("done").is_file() {
        return Ok(Toolchain { rustc, sysroot, triple: triple.to_string(), flags });
    }
    // One build at a time: a second waits for the first and takes its sysroot.
    std::fs::create_dir_all(&root).map_err(|e| format!("cannot create {}: {e}", root.display()))?;
    let lock = std::fs::File::create(root.join("lock")).map_err(|e| format!("cannot create {}: {e}", root.display()))?;
    lock.lock().map_err(|e| format!("cannot lock {}: {e}", root.display()))?;
    if sysroot.join("done").is_file() {
        return Ok(Toolchain { rustc, sysroot, triple: triple.to_string(), flags });
    }
    let cargo = rustc.with_file_name(format!("cargo{}", std::env::consts::EXE_SUFFIX));
    let project = root.join("project");
    std::fs::create_dir_all(project.join("src")).map_err(|e| format!("cannot create {}: {e}", project.display()))?;
    std::fs::write(project.join("Cargo.toml"), "[package]\nname = \"protected_std\"\nversion = \"0.0.0\"\nedition = \"2021\"\n[lib]\npath = \"src/lib.rs\"\n[workspace]\n")
        .and_then(|_| std::fs::write(project.join("src/lib.rs"), ""))
        .map_err(|e| format!("cannot write {}: {e}", project.display()))?;
    if verbose {
        eprintln!("danger: building the standard library for {triple} {}, once for {}", flags.join(" "), rustc.display());
    }
    let work = root.join("target");
    // Offline first: std's own dependencies (cfg-if, compiler_builtins, ..) come from cargo's
    // registry, which a build host without a network has only if it was filled before.
    let build = |offline: bool| {
        let mut command = Command::new(&cargo);
        command.current_dir(&project).args(["build", "--release", "-q", "-Zbuild-std=std,panic_unwind,panic_abort", "--target", triple, "--target-dir"]).arg(&work);
        if offline {
            command.arg("--offline");
        }
        command
            .env("RUSTC", &rustc)
            .env("RUSTFLAGS", flags.join(" "))
            .env_remove("CARGO_ENCODED_RUSTFLAGS")
            .env_remove("RUSTC_WRAPPER")
            .env_remove("CARGO_BUILD_TARGET_DIR")
            .output()
            .map_err(|e| format!("cannot run {}: {e}", cargo.display()))
    };
    let mut built = build(true)?;
    if !built.status.success() {
        built = build(false)?;
    }
    if !built.status.success() {
        let why = String::from_utf8_lossy(&built.stderr).trim().to_string();
        let library = rustc.parent().and_then(Path::parent).map(|home| home.join("lib/rustlib/src/rust/library/Cargo.toml"));
        let fetch = library.map(|l| format!("`{} fetch --manifest-path {}`", cargo.display(), l.display())).unwrap_or_else(|| "`cargo +nightly fetch --manifest-path $(rustc +nightly --print sysroot)/lib/rustlib/src/rust/library/Cargo.toml`".into());
        let registry = if why.contains("no matching package") || why.contains("offline") || why.contains("network") || why.contains("index") {
            format!(
                "\n  The standard library's own crates are not in cargo's registry here, and it cannot fetch them. Fill it once where there is a network with {fetch}, or copy {} from a machine that built it, with the same nightly.",
                sysroot.display()
            )
        } else {
            String::new()
        };
        return Err(format!(
            "cannot build the standard library for {triple}: {why}{registry}\n  Install it with `rustup toolchain install nightly --component rust-src`, or set DANGER_BRANCH_PROTECTION=off to link a glibc archive without BTI and PAC."
        ));
    }
    // Each crate's rlib and rmeta, from wherever this cargo puts them, into one sysroot.
    let staged = root.join(format!("sysroot.{}", std::process::id()));
    let lib = staged.join("lib/rustlib").join(triple).join("lib");
    std::fs::create_dir_all(&lib).map_err(|e| format!("cannot create {}: {e}", lib.display()))?;
    let mut found = 0;
    for file in walk(&work.join(triple).join("release")) {
        let name = file.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with("lib") && (name.ends_with(".rlib") || name.ends_with(".rmeta")) && !name.starts_with("libprotected_std") {
            std::fs::copy(&file, lib.join(name)).map_err(|e| format!("cannot copy {}: {e}", file.display()))?;
            found += (name.starts_with("libstd-") && name.ends_with(".rlib")) as usize;
        }
    }
    if found != 1 {
        return Err(format!("the build of the standard library left {found} copies of std in {}", work.display()));
    }
    std::fs::write(staged.join("done"), "").map_err(|e| format!("cannot write {}: {e}", staged.display()))?;
    if std::fs::rename(&staged, &sysroot).is_err() {
        // Another build finished first; its sysroot is the same.
        let _ = std::fs::remove_dir_all(&staged);
    }
    let _ = std::fs::remove_dir_all(&work);
    if !sysroot.join("done").is_file() {
        return Err(format!("cannot install the protected standard library in {}", sysroot.display()));
    }
    Ok(Toolchain { rustc, sysroot, triple: triple.to_string(), flags })
}

/// `DANGER_NIGHTLY_RUSTC`, or rustup's nightly.
fn nightly() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os("DANGER_NIGHTLY_RUSTC").filter(|p| !p.is_empty()) {
        return Ok(PathBuf::from(path));
    }
    let output = Command::new("rustup").args(["which", "--toolchain", "nightly", "rustc"]).output();
    match output {
        Ok(o) if o.status.success() => Ok(PathBuf::from(String::from_utf8_lossy(&o.stdout).trim())),
        _ => Err("a --lib archive for aarch64 carries BTI and PAC, and one for musl its own standard library, which needs a nightly rustc: install it with `rustup toolchain install nightly --component rust-src`, point DANGER_NIGHTLY_RUSTC at one, or set DANGER_BRANCH_PROTECTION=off for glibc".to_string()),
    }
}

fn walk(dir: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(dir) = todo.pop() {
        for entry in std::fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                todo.push(path);
            } else {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

/// The members of an archive or object that lack the BTI or the PAC property note, from `readelf -n`.
pub fn unprotected(archive: &Path) -> Result<Vec<String>, String> {
    let output = Command::new("readelf").arg("-n").arg(archive).output().map_err(|e| format!("cannot run readelf: {e}"))?;
    if !output.status.success() {
        return Err(format!("readelf -n {}: {}", archive.display(), String::from_utf8_lossy(&output.stderr).trim()));
    }
    Ok(members_without_notes(&String::from_utf8_lossy(&output.stdout)))
}

/// Reads `readelf -n` output: each `File:` begins a member, which needs a feature line with both.
pub fn members_without_notes(text: &str) -> Vec<String> {
    let mut members: Vec<(String, bool)> = Vec::new();
    for line in text.lines() {
        if let Some(name) = line.strip_prefix("File: ") {
            members.push((name.trim().to_string(), false));
        } else if let Some(feature) = line.trim().strip_prefix("Properties: AArch64 feature: ") {
            let has = |f: &str| feature.split(',').any(|x| x.trim() == f);
            if let Some(last) = members.last_mut() {
                last.1 |= has("BTI") && has("PAC");
            }
        }
    }
    members.into_iter().filter(|(_, ok)| !ok).map(|(name, _)| name).collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_member_needs_both_notes() {
        let text = "File: lib.a(a.o)\n\nDisplaying notes found in: .note.gnu.property\n  Owner Data size Description\n  GNU 0x10 NT_GNU_PROPERTY_TYPE_0\n      Properties: AArch64 feature: BTI, PAC\n\
                    File: lib.a(b.o)\n      Properties: AArch64 feature: BTI\nFile: lib.a(c.o)\n";
        assert_eq!(super::members_without_notes(text), ["lib.a(b.o)", "lib.a(c.o)"]);
    }
}
