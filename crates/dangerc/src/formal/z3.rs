//! The solver `--prove` runs. Every proof assumes one exact Z3, so the
//! checker refuses a run whose solver is anything else.
//!
//! The pinned version comes from [`Z3_REQUIRED_VERSION`]. `--prove` resolves
//! the solver before any query, in this order:
//! 1. `DANGER_Z3` — an explicit path, which must report the pinned version.
//! 2. A managed copy under the danger cache dir, fetched from Danger's own
//!    release artifacts.
//! 3. The `z3` on `PATH` — accepted only when it reports the pinned version.
//! 4. Otherwise the pinned archive is downloaded on demand from the release
//!    page of this Danger version, verified against its `.sha256` sidecar,
//!    and installed under the cache dir.
//!
//! When nothing ships the pinned release for this platform and the fetch
//! fails, the refusal names how to build one from source (the Z3Prover
//! tarball and a two-line cmake/make) and point `DANGER_Z3` at it.
//!
//! A run without a matching solver never ends in a panic and never falls
//! back to a different Z3. With `DANGER_Z3` unset it says that it has none and
//! uses Danger's built-in solver; with it set, refusing leaves the proof undone
//! with the pin, every found version and `DANGER_Z3` named.
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;

static USE_BUILTIN: AtomicBool = AtomicBool::new(false);

use crate::cli::toolchain;

/// The one version of Z3 that a proof trusts, as `z3 --version` reports it.
pub(crate) const Z3_REQUIRED_VERSION: &str = "5.5.0";

/// The solver path this process settled on, and whether it resolved at all.
pub(crate) fn prepare() -> Result<PathBuf, String> {
    static PREPARED: OnceLock<Result<PathBuf, String>> = OnceLock::new();
    super::control::remember_answers();
    PREPARED
        .get_or_init(|| match resolve() {
            Ok(path) => {
                danger_rt::engines::smt_induction::set_z3_path(path.clone());
                Ok(path)
            }
            Err(why) => Err(why),
        })
        .clone()
}

/// The program that [`command`] runs, if it is known.
pub(crate) fn program() -> Option<PathBuf> {
    danger_rt::engines::smt_induction::z3_path().cloned().or_else(on_path)
}

/// Whether Danger's pure-`.dg` built-in Z3 solver is active:
/// - `DANGER_Z3=builtin` forces the built-in solver.
/// - `DANGER_Z3=external` or `DANGER_Z3=/path/to/z3` forces an external solver.
/// - When `DANGER_Z3` is unset and the pinned `z3` is neither installed nor can be fetched, `resolve()`
///   activates the built-in solver.
pub(crate) fn is_builtin() -> bool {
    if let Some(v) = std::env::var_os("DANGER_Z3") {
        if v == "builtin" {
            return true;
        }
        if !v.is_empty() {
            return false;
        }
    }
    USE_BUILTIN.load(Ordering::Relaxed)
}

/// The command that spawns the solver at the version the run proved with.
/// Outside `--prove` machinery, which never resolved one, this stays the
/// plain `z3` from `PATH` that engines have always run.
pub(crate) fn command() -> Command {
    if is_builtin() {
        let exe = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("danger"));
        let mut cmd = Command::new(exe);
        cmd.arg("z3");
        return cmd;
    }
    match danger_rt::engines::smt_induction::z3_path().cloned() {
        Some(path) => Command::new(path),
        None => Command::new("z3"),
    }
}

/// Resolves the pinned external Z3 binary (for downstream tools like `mir-llvm --verify-codegen`
/// that spawn an external `z3` executable directly).
pub(crate) fn prepare_external() -> Result<PathBuf, String> {
    find(override_path(), managed_copy, on_path, fetch)
}

fn resolve() -> Result<PathBuf, String> {
    if std::env::var_os("DANGER_Z3").is_some_and(|v| v == "builtin") {
        USE_BUILTIN.store(true, Ordering::Relaxed);
        return std::env::current_exe()
            .map_err(|e| format!("cannot locate current danger binary for DANGER_Z3=builtin: {e}"));
    }
    if std::env::var_os("DANGER_Z3").is_some_and(|v| !v.is_empty()) {
        return find(override_path(), managed_copy, on_path, fetch);
    }
    let (path, builtin) = or_builtin(find(None, managed_copy, on_path, fetch))?;
    USE_BUILTIN.store(builtin, Ordering::Relaxed);
    Ok(path)
}

/// What `find` came to, or the built-in solver where there is no pinned Z3 and none can be fetched, and whether it is
/// that one. A proof then trusts a different solver, which takes much longer on a large model, so the run says so.
fn or_builtin(found: Result<PathBuf, String>) -> Result<(PathBuf, bool), String> {
    found.map(|z3| (z3, false)).or_else(|_| {
        eprintln!(
            "danger: no Z3 {Z3_REQUIRED_VERSION} here, and none could be fetched: using the built-in solver, which may not \
             finish large models. DANGER_Z3=external says why there is none."
        );
        let exe = std::env::current_exe().map_err(|e| format!("cannot locate the danger binary, which holds the built-in solver: {e}"))?;
        Ok((exe, true))
    })
}

/// The precedence that every solver question walks, spelled out so tests can
/// hold the download aside: the explicit `DANGER_Z3` path first, then the
/// managed copy, then a matching system `z3`, then the pinned release
/// artifact.
fn find(
    over: Option<PathBuf>,
    managed: impl FnOnce() -> Option<PathBuf>,
    system: impl FnOnce() -> Option<PathBuf>,
    download: impl FnOnce() -> Result<PathBuf, String>,
) -> Result<PathBuf, String> {
    if let Some(path) = over {
        return match examine(&path) {
            Ok(found) if says_pin(&found) => Ok(path),
            Ok(found) => Err(format!(
                "--prove pins Z3 {Z3_REQUIRED_VERSION}: DANGER_Z3 points at {}, which reports {found}. \
                 Point DANGER_Z3 at a z3 {Z3_REQUIRED_VERSION} binary, or unset it.",
                path.display()
            )),
            Err(why) => Err(format!(
                "--prove pins Z3 {Z3_REQUIRED_VERSION}: DANGER_Z3 points at {}, and {why}. \
                 Point DANGER_Z3 at a z3 {Z3_REQUIRED_VERSION} binary, or unset it.",
                path.display()
            )),
        };
    }
    let mut finds: Vec<String> = Vec::new();
    if let Some(path) = managed() {
        match examine(&path) {
            Ok(found) if says_pin(&found) => return Ok(path),
            Ok(found) => {
                finds.push(format!("the cached z3 at {} reports {found}", path.display()));
                let _ = std::fs::remove_file(&path);
            }
            Err(why) => {
                finds.push(format!("the cached z3 at {}: {why}", path.display()));
                let _ = std::fs::remove_file(&path);
            }
        }
    }
    if let Some(path) = system() {
        match examine(&path) {
            Ok(found) if says_pin(&found) => return Ok(path),
            Ok(found) => finds.push(format!("the z3 on PATH, {}, reports {found}", path.display())),
            Err(why) => finds.push(format!("the z3 on PATH, {}: {why}", path.display())),
        }
    } else {
        finds.push("PATH holds no z3".into());
    }
    download().map_err(|why| {
        format!(
            "--prove needs z3 on PATH. Danger pins Z3 {Z3_REQUIRED_VERSION}: {}. The pinned archive \
             could not be fetched instead: {why}. Install z3 {Z3_REQUIRED_VERSION}, or build it from \
             source: fetch https://github.com/Z3Prover/z3/archive/refs/tags/z3-{Z3_REQUIRED_VERSION}.tar.gz, \
             unpack it, and run `cmake ../z3 -DCMAKE_BUILD_TYPE=Release && make -j4` with ../z3 the \
             unpacked source, then point DANGER_Z3 at a z3 {Z3_REQUIRED_VERSION} binary, and rerun.",
            finds.join("; ")
        )
    })
}

/// The highest-precedence solver a run accepts: an explicit path in the
/// environment, which must itself report the pinned version.
fn override_path() -> Option<PathBuf> {
    std::env::var_os("DANGER_Z3")
        .filter(|v| !v.is_empty() && v != "external" && v != "builtin")
        .map(PathBuf::from)
}

/// The managed copy under the danger cache dir, where [`fetch`] unpacks the
/// pinned archive, kept per pinned version and host target.
fn managed_copy() -> Option<PathBuf> {
    let exe = format!("z3{}", std::env::consts::EXE_SUFFIX);
    Some(
        crate::home::cache_dir()?
            .join("z3")
            .join(Z3_REQUIRED_VERSION)
            .join(toolchain::host_target())
            .join("bin")
            .join(exe),
    )
}

/// The first `z3` on `PATH`, so a mismatch names the binary that was found.
fn on_path() -> Option<PathBuf> {
    let exe = std::ffi::OsString::from(format!("z3{}", std::env::consts::EXE_SUFFIX));
    let dirs = std::env::var_os("PATH")?;
    std::env::split_paths(&dirs)
        .map(|dir| dir.join(&exe))
        .find(|path| toolchain::executable(path))
}

/// Whether the `z3 --version` a solver prints names exactly one release.
fn version_of(text: &str) -> Option<String> {
    let mut word = String::new();
    for c in text.chars().chain(std::iter::once(' ')) {
        if c.is_ascii_digit() || c == '.' {
            word.push(c);
        } else {
            if let Some(found) = triple(&word) {
                return Some(found);
            }
            word.clear();
        }
    }
    None
}

fn triple(word: &str) -> Option<String> {
    let parts: Vec<&str> = word.split('.').collect();
    let head = parts.get(..3)?;
    head.iter().all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
        .then(|| head.join("."))
}

fn says_pin(found: &str) -> bool {
    found == Z3_REQUIRED_VERSION
}

/// Run `--version` on a solver and report the version it says, or what went
/// wrong, so a refusal can name the found version.
fn examine(path: &Path) -> Result<String, String> {
    let output = crate::quick::started(|| Command::new(path).arg("--version").stdin(Stdio::null()).output())
        .map_err(|e| format!("it does not start: {e}"))?;
    if !output.status.success() {
        return Err(format!("exits {} on --version", output.status));
    }
    version_of(&String::from_utf8_lossy(&output.stdout))
        .ok_or_else(|| "--version does not name a version".to_owned())
}

/// Download the pinned archive from this Danger release, verify it, and
/// install it as the managed copy. Every failure still names what it tried.
fn fetch() -> Result<PathBuf, String> {
    let cache = crate::home::cache_dir()
        .ok_or("neither XDG_CACHE_HOME nor HOME is set, so there is nowhere to cache one")?;
    let release = toolchain::current_release_version()?;
    let target = toolchain::host_target();
    let (archive_url, sha_url) = toolchain::release_archive_urls("z3", &release, target)
        .map_err(|e| format!("the pinned z3 archive cannot be named: {e}"))?;
    let name = archive_url.rsplit('/').next().unwrap_or("danger-z3.tar.gz").to_owned();
    let pinned = cache.join("z3").join(Z3_REQUIRED_VERSION);
    std::fs::create_dir_all(&pinned).map_err(|e| format!("cannot create {}: {e}", pinned.display()))?;
    let staging = toolchain::TempDir::new(&pinned, ".danger-z3-stage")?;
    let extract = staging.path.join("extract");
    std::fs::create_dir(&extract).map_err(|e| format!("cannot create {}: {e}", extract.display()))?;

    let archive = staging.path.join(&name);
    toolchain::download_file(&archive_url, &archive).map_err(|e| {
        format!("no pinned z3 archive for {target} could be fetched from {archive_url}: {e}")
    })?;
    let sidecar = staging.path.join(format!("{name}.sha256"));
    toolchain::download_file(&sha_url, &sidecar).map_err(|e| {
        format!(
            "the checksum beside {archive_url} could not be fetched: {e}. \
             Refusing to install an unverified pinned z3 archive."
        )
    })?;
    let expected = toolchain::parse_sha256_file(
        &std::fs::read_to_string(&sidecar).map_err(|e| format!("cannot read {}: {e}", sidecar.display()))?,
        Some(&name),
    )?;
    let actual = toolchain::sha256_file(&archive)?;
    if expected != actual {
        return Err(format!(
            "SHA-256 mismatch for {archive_url}: expected {expected}, got {actual}"
        ));
    }
    toolchain::validate_tar_entries(&archive)?;
    unpack(&archive, &extract)?;

    let root = toolchain::find_extracted_root(&extract, "bin/z3")?;
    let binary = root.join("bin").join(format!("z3{}", std::env::consts::EXE_SUFFIX));
    make_executable(&binary)?;
    match examine(&binary) {
        Ok(found) if says_pin(&found) => install(&root, &pinned, target),
        Ok(found) => Err(format!(
            "release {release} packages a z3 that reports {found}, not {Z3_REQUIRED_VERSION}: \
             refusing to use it as the pinned solver"
        )),
        Err(why) => Err(format!(
            "the z3 in release {release} does not answer --version: {why}"
        )),
    }
}

fn unpack(archive: &Path, into: &Path) -> Result<(), String> {
    let out = Command::new("tar")
        .arg("-xzf")
        .arg(archive)
        .arg("-C")
        .arg(into)
        .output()
        .map_err(|e| format!("cannot run tar to unpack the pinned z3 archive: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "tar cannot unpack the pinned z3 archive: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

fn install(root: &Path, pinned: &Path, target: &str) -> Result<PathBuf, String> {
    let final_dir = pinned.join(target);
    let exe = final_dir.join("bin").join(format!("z3{}", std::env::consts::EXE_SUFFIX));
    if toolchain::executable(&exe) {
        return Ok(exe);
    }
    match std::fs::rename(root, &final_dir) {
        Ok(()) => Ok(exe),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => toolchain::executable(&exe)
            .then_some(exe)
            .ok_or_else(|| format!("another download left {} without a usable bin/z3", final_dir.display())),
        Err(e) => Err(format!("cannot move the pinned z3 into {}: {e}", final_dir.display())),
    }
}

fn make_executable(binary: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let meta = std::fs::metadata(binary)
            .map_err(|e| format!("cannot read {}: {e}", binary.display()))?;
        let bits = meta.permissions().mode();
        if bits & 0o111 == 0 {
            std::fs::set_permissions(binary, std::fs::Permissions::from_mode(bits | 0o111))
                .map_err(|e| format!("cannot make {} executable: {e}", binary.display()))?;
        }
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    /// A fake `z3` that answers `--version` with one specific release.
    fn solver(dir: &Path, text: &str) -> PathBuf {
        let path = dir.join("z3");
        std::fs::create_dir_all(dir).unwrap();
        std::fs::write(&path, format!("#!/bin/sh\necho '{text}'\n")).unwrap();
        std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
        path
    }

    fn pinned(dir: &Path) -> PathBuf {
        solver(dir, &format!("Z3 version {Z3_REQUIRED_VERSION} - 64 bit"))
    }

    #[test]
    fn a_version_line_names_the_release_it_reports() {
        for text in [
            format!("Z3 version {Z3_REQUIRED_VERSION} - 64 bit"),
            Z3_REQUIRED_VERSION.into(),
            // A pip-packaged engine reports a fourth build number.
            format!("{Z3_REQUIRED_VERSION}.0"),
        ] {
            assert_eq!(version_of(&text).as_deref(), Some(Z3_REQUIRED_VERSION), "{text}");
        }
        assert_eq!(version_of("Z3 version 4.13.3").as_deref(), Some("4.13.3"));
        assert_eq!(version_of("unsat\n"), None);
        assert_eq!(version_of(""), None);
        assert_eq!(version_of("sat"), None);
    }

    #[test]
    fn the_explicit_override_beats_every_other_source() {
        let dir = std::env::temp_dir().join(format!("danger-z3-env-{}", std::process::id()));
        let wanted = pinned(&dir.join("env"));
        let kept = pinned(&dir.join("cache"));
        let landing = solver(&dir.join("fetch"), &format!("Z3 version {Z3_REQUIRED_VERSION}"));
        let fetched = std::cell::Cell::new(false);
        let found = find(
            Some(wanted.clone()),
            || Some(kept.clone()),
            || panic!("the system z3 must not be asked while DANGER_Z3 has one"),
            || {
                fetched.set(true);
                Ok(landing.clone())
            },
        )
        .unwrap();
        assert_eq!(found, wanted);
        assert!(!fetched.get());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_managed_copy_beats_the_system_z3_and_the_download() {
        let dir = std::env::temp_dir().join(format!("danger-z3-cache-{}", std::process::id()));
        let managed = pinned(&dir.join("cache"));
        let found = find(
            None,
            || Some(managed.clone()),
            || panic!("the system z3 must not be asked while the cache holds one"),
            || panic!("nothing must be fetched while the cache holds one"),
        )
        .unwrap();
        assert_eq!(found, managed);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_matching_system_z3_beats_the_download() {
        let dir = std::env::temp_dir().join(format!("danger-z3-path-{}", std::process::id()));
        let system = pinned(&dir.join("bin"));
        let found = find(
            None,
            || None,
            || Some(system.clone()),
            || panic!("nothing must be fetched while a system z3 matches the pin"),
        )
        .unwrap();
        assert_eq!(found, system);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn an_unmatching_system_z3_never_masks_the_refusal_or_the_download() {
        let dir = std::env::temp_dir().join(format!("danger-z3-wrong-{}", std::process::id()));
        let system = solver(&dir.join("bin"), "Z3 version 4.12.1 - 64 bit");
        let err =
            find(None, || None, || Some(system.clone()), || Err("no network".into())).unwrap_err();
        assert!(err.contains("--prove needs z3 on PATH"), "{err}");
        assert!(err.contains(Z3_REQUIRED_VERSION) && err.contains("4.12.1"), "{err}");
        assert!(err.contains("DANGER_Z3"), "{err}");
        assert!(err.contains("build it from source") && err.contains("cmake"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn with_nothing_installed_the_download_stands_in() {
        let dir = std::env::temp_dir().join(format!("danger-z3-fetch-{}", std::process::id()));
        let landing = pinned(&dir.join("fetched"));
        let found = find(None, || None, || None, || Ok(landing.clone())).unwrap();
        assert_eq!(found, landing);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_failed_download_refuses_instead_of_falling_back() {
        let err =
            find(None, || None, || None, || Err("cannot run curl: offline".into())).unwrap_err();
        assert!(err.contains("--prove needs z3 on PATH"), "{err}");
        assert!(err.contains(Z3_REQUIRED_VERSION), "{err}");
        assert!(err.contains("DANGER_Z3"), "{err}");
        assert!(err.contains("cannot run curl"), "{err}");
        // The recipe a platform without a pinned artifact needs on its own.
        assert!(
            err.contains("https://github.com/Z3Prover/z3/archive/refs/tags/") && err.contains("cmake"),
            "{err}"
        );
    }

    #[test]
    fn the_built_in_solver_only_stands_in_where_no_z3_can_be_had() {
        let z3 = PathBuf::from("/a/fetched/z3");
        assert_eq!(or_builtin(find(None, || None, || None, || Ok(z3.clone()))).unwrap(), (z3, false));
        assert_eq!(or_builtin(find(None, || None, || None, || Err("offline".into()))).unwrap(), (std::env::current_exe().unwrap(), true));
    }

    #[test]
    fn an_explicit_override_at_another_version_is_refused_by_name() {
        let dir = std::env::temp_dir().join(format!("danger-z3-refused-{}", std::process::id()));
        let other = solver(&dir.join("env"), "Z3 version 4.8.12");
        let err = find(
            Some(other.clone()),
            || panic!("unreached"),
            || panic!("unreached"),
            || panic!("unreached"),
        )
        .unwrap_err();
        assert!(err.contains("--prove pins Z3") && err.contains("4.8.12"), "{err}");
        assert!(err.contains("DANGER_Z3"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
