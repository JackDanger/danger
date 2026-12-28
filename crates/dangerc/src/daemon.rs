//! Persistent local incremental build daemon and cached prebuilt standard library
//! for `--backend rattle` (and direct local execution for `--backend rattle-o3`).
//!
//! Eliminates `tar`/`gzip`/`base64`/`bash` staging overhead and keeps Rattle's
//! in-memory `build --incremental` compiler server warm across CLI invocations
//! so edits compile and link in milliseconds (sub-10ms on x86-64 Linux,
//! ~10-15ms on Apple Silicon macOS).

use crate::backend::{Backend, LocalToolchain, Target};
use crate::cli::toolchain::sha256_bytes;
use crate::home::Home;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const STDLIB_CRATES: [(&str, &[&str]); 7] = [
    ("core", &[]),
    ("os", &["core"]),
    ("global", &["core"]),
    ("access", &["core", "os"]),
    ("alloc", &["core", "global"]),
    ("heap", &["core", "access", "os"]),
    ("std", &["core", "access", "alloc", "global", "heap", "os"]),
];

const STDLIB_LIST: &str = "core,os,access,heap,global,alloc,std";
const DEFAULT_IDLE_SECS: u64 = 1800;

/// Include Unix change time and file identity. Replacing a compiler or
/// restoring the original mtime on an edited manifest must invalidate the plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FileStamp {
    pub(crate) mtime_sec: i64,
    pub(crate) mtime_nsec: u32,
    pub(crate) size: u64,
    identity: (u64, u64, i64, i64),
}

impl FileStamp {
    pub(crate) fn from_meta(meta: &fs::Metadata) -> Option<Self> {
        if meta.is_file() { Self::of_any(meta) } else { None }
    }

    /// A folder's changes with the names in it.
    pub(crate) fn of_folder(meta: &fs::Metadata) -> Option<Self> {
        if meta.is_dir() { Self::of_any(meta) } else { None }
    }

    pub(crate) fn is_older_than(self, time: SystemTime) -> bool {
        time.duration_since(UNIX_EPOCH).is_ok_and(|time| (self.mtime_sec, self.mtime_nsec) < (time.as_secs() as i64, time.subsec_nanos()))
    }

    fn of_any(meta: &fs::Metadata) -> Option<Self> {
        let mtime = meta.modified().ok()?;
        let (mtime_sec, mtime_nsec) = match mtime.duration_since(UNIX_EPOCH) {
            Ok(d) => (d.as_secs() as i64, d.subsec_nanos()),
            Err(e) => (-(e.duration().as_secs() as i64), e.duration().subsec_nanos()),
        };
        #[cfg(unix)]
        let identity = {
            use std::os::unix::fs::MetadataExt;
            (meta.dev(), meta.ino(), meta.ctime(), meta.ctime_nsec())
        };
        #[cfg(not(unix))]
        let identity = (0, 0, 0, 0);
        Some(Self { mtime_sec, mtime_nsec, size: meta.len(), identity })
    }

    pub(crate) fn of(path: &Path) -> Option<Self> {
        let meta = fs::metadata(path).ok()?;
        Self::from_meta(&meta)
    }

    pub(crate) fn encode(self) -> String {
        let (dev, ino, sec, ns) = self.identity;
        format!("{}:{}:{}:{dev}:{ino}:{sec}:{ns}", self.mtime_sec, self.mtime_nsec, self.size)
    }

    pub(crate) fn decode(s: &str) -> Option<Self> {
        let mut parts = s.split(':');
        let mtime_sec = parts.next()?.parse().ok()?;
        let mtime_nsec = parts.next()?.parse().ok()?;
        let size = parts.next()?.parse().ok()?;
        let identity = (parts.next()?.parse().ok()?, parts.next()?.parse().ok()?,
                        parts.next()?.parse().ok()?, parts.next()?.parse().ok()?);
        if parts.next().is_some() {
            return None;
        }
        Some(Self {
            mtime_sec,
            mtime_nsec,
            size,
            identity,
        })
    }
}

/// Cached stamp of the running `danger` binary so `fast-plan` and `unit-cache`
/// entries automatically invalidate when `danger` is rebuilt or upgraded.
pub(crate) fn current_exe_stamp() -> &'static str {
    static STAMP: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    STAMP.get_or_init(|| {
        std::env::current_exe()
            .ok()
            .and_then(|p| FileStamp::of(&p))
            .map(FileStamp::encode)
            .unwrap_or_else(|| "-".to_string())
    })
}

/// Whether the persistent background daemon is enabled for this invocation.
pub(crate) fn enabled() -> bool {
    if !cfg!(unix) {
        return false;
    }
    !matches!(
        std::env::var("DANGER_NO_DAEMON").as_deref(),
        Ok("1" | "true" | "yes" | "on")
    )
}

/// Target flag string for `rattle` on a local host.
pub(crate) fn rattle_target_flag(target: Target) -> Option<&'static str> {
    match target {
        Target::Aarch64 => {
            if cfg!(target_os = "macos") {
                Some("arm64-macos")
            } else {
                Some("aarch64-linux")
            }
        }
        Target::X86_64 => None,
        Target::Riscv64 => Some("riscv64-linux"),
    }
}

/// Compute a fast fingerprint for `(rattle binary, library sources, target, release)`.
pub(crate) fn stdlib_key(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
) -> Result<String, String> {
    let rattle_stamp = FileStamp::of(&tc.rattle)
        .ok_or_else(|| format!("cannot stat Rattle compiler {}", tc.rattle.display()))?;
    let mut material = format!(
        "stdlib-built-v2\nrattle:{}:{}\nsources:{}\ntarget:{}\nrelease:{}\n",
        tc.rattle.display(),
        rattle_stamp.encode(),
        tc.sources.display(),
        rattle_target_flag(target).unwrap_or("x86_64-linux"),
        release,
    );
    // An installation manifest does not make the compiler's library trees
    // immutable. A nested module can change without touching either root.
    if let Some(root) = tc.sources.parent() {
        for name in ["manifest.txt", "manifest.json"] {
            if let Some(stamp) = FileStamp::of(&root.join(name)) {
                material.push_str(&format!("{name}:{}\n", stamp.encode()));
            }
        }
    }
    let lib_dir = tc.sources.join("library");
    let mut files = Vec::with_capacity(512);
    let mut work_dirs = Vec::with_capacity(64);
    for (crate_name, _) in STDLIB_CRATES {
        let src_dir = lib_dir.join(crate_name).join("src");
        let entries = fs::read_dir(&src_dir)
            .map_err(|e| format!("cannot read {}: {e}", src_dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot read {}: {e}", src_dir.display()))?;
            let ft = entry
                .file_type()
                .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
            let path = entry.path();
            if ft.is_dir() {
                work_dirs.push(path);
            } else if ft.is_file() || ft.is_symlink() {
                if let Some(item) = stamp_source_entry(&lib_dir, &entry, &path, ft.is_symlink())? {
                    files.push(item);
                }
            }
        }
    }
    if !work_dirs.is_empty() {
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .clamp(1, 8)
            .min(work_dirs.len());
        if workers <= 1 {
            for dir in &work_dirs {
                collect_source_stamps(&lib_dir, dir, &mut files)?;
            }
        } else {
            let next = std::sync::atomic::AtomicUsize::new(0);
            let chunks = std::thread::scope(|scope| -> Result<Vec<Vec<(String, FileStamp)>>, String> {
                let mut handles = Vec::with_capacity(workers);
                for _ in 0..workers {
                    let lib_dir = &lib_dir;
                    let work_dirs = &work_dirs;
                    let next = &next;
                    handles.push(scope.spawn(move || {
                        let mut local = Vec::new();
                        loop {
                            let idx = next.fetch_add(1, Ordering::Relaxed);
                            if idx >= work_dirs.len() {
                                break;
                            }
                            collect_source_stamps(lib_dir, &work_dirs[idx], &mut local)?;
                        }
                        Ok::<_, String>(local)
                    }));
                }
                let mut out = Vec::with_capacity(workers);
                for handle in handles {
                    out.push(
                        handle
                            .join()
                            .map_err(|_| "stdlib fingerprint worker panicked".to_string())??,
                    );
                }
                Ok(out)
            })?;
            for chunk in chunks {
                files.extend(chunk);
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    // Feed fixed-width stamps to the digest. Formatting every field for
    // every library module dominates a warm build in a debug CLI.
    let mut bytes = material.into_bytes();
    bytes.reserve(files.len() * 96);
    for (rel, st) in files {
        bytes.extend_from_slice(rel.as_bytes());
        bytes.push(0);
        let (dev, ino, sec, ns) = st.identity;
        bytes.extend_from_slice(&dev.to_le_bytes());
        bytes.extend_from_slice(&ino.to_le_bytes());
        bytes.extend_from_slice(&sec.to_le_bytes());
        bytes.extend_from_slice(&ns.to_le_bytes());
        bytes.extend_from_slice(&st.mtime_sec.to_le_bytes());
        bytes.extend_from_slice(&st.mtime_nsec.to_le_bytes());
        bytes.extend_from_slice(&st.size.to_le_bytes());
    }
    Ok(sha256_bytes(&bytes)[..16].to_string())
}

fn stamp_source_entry(
    base: &Path,
    entry: &fs::DirEntry,
    path: &Path,
    is_symlink: bool,
) -> Result<Option<(String, FileStamp)>, String> {
    if !matches!(path.extension().and_then(|e| e.to_str()), Some("rt" | "rs")) {
        return Ok(None);
    }
    let stamp = if is_symlink {
        FileStamp::of(path)
    } else {
        entry.metadata().ok().and_then(|m| FileStamp::from_meta(&m))
    }
    .ok_or_else(|| format!("cannot read library source {}", path.display()))?;
    let rel = path
        .strip_prefix(base)
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned();
    Ok(Some((rel, stamp)))
}

fn collect_source_stamps(
    base: &Path,
    dir: &Path,
    out: &mut Vec<(String, FileStamp)>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let ft = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let path = entry.path();
        if ft.is_dir() {
            collect_source_stamps(base, &path, out)?;
        } else if ft.is_file() || ft.is_symlink() {
            if let Some(item) = stamp_source_entry(base, &entry, &path, ft.is_symlink())? {
                out.push(item);
            }
        }
    }
    Ok(())
}

/// Content-based SHA-256 of `(target, release, bin/rattle bytes, all stdlib .rt/.rs bytes)`
/// used to validate prebuilt `stdlib-built/` shipped inside a release toolchain archive.
pub(crate) fn stdlib_content_sha256(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
) -> Result<String, String> {
    let rattle_sha = crate::cli::toolchain::sha256_file(&tc.rattle)?;
    let lib_dir = tc.sources.join("library");
    let mut paths = Vec::new();
    for (crate_name, _) in STDLIB_CRATES {
        collect_source_paths(&lib_dir, &lib_dir.join(crate_name).join("src"), &mut paths)?;
    }
    paths.sort_by(|a, b| a.0.cmp(&b.0));
    let mut manifest = format!(
        "stdlib-content-v1\ntarget={}\nrelease={release}\nrattle={rattle_sha}\n",
        rattle_target_flag(target).unwrap_or("x86_64-linux"),
    );
    for (rel, full) in paths {
        let file_sha = crate::cli::toolchain::sha256_file(&full)?;
        manifest.push_str(&format!("{rel}={file_sha}\n"));
    }
    Ok(sha256_bytes(manifest.as_bytes()))
}

fn collect_source_paths(
    base: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let ft = entry
            .file_type()
            .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let path = entry.path();
        if ft.is_dir() {
            collect_source_paths(base, &path, out)?;
        } else if (ft.is_file() || ft.is_symlink())
            && matches!(path.extension().and_then(|e| e.to_str()), Some("rt" | "rs"))
        {
            let rel = path
                .strip_prefix(base)
                .unwrap_or(&path)
                .to_string_lossy()
                .into_owned();
            out.push((rel, path));
        }
    }
    Ok(())
}

/// If a toolchain installation bundles prebuilt `stdlib-built/<profile>/`,
/// check whether it matches the current compiler and library sources.
fn bundled_stdlib_dir(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    key: &str,
    is_arm64: bool,
) -> Option<PathBuf> {
    let tc_root = tc.sources.parent()?;
    let profile = if release { "release" } else { "debug" };
    let dir = tc_root.join("stdlib-built").join(profile);
    if !stdlib_complete(&dir, is_arm64) {
        return None;
    }
    // Fast path: `.key` was already stamped for this exact (rattle, sources) FileStamp set.
    if let Ok(saved) = fs::read_to_string(dir.join(".key")) {
        if saved.trim() == key {
            return Some(dir);
        }
    }
    // First-use verification against the archive's `.content-sha256` digest:
    // immune to mtime/ino changes from tar extraction while rejecting any
    // subsequent edit to `bin/rattle` or any nested `library/*/src/*.rt` file.
    let expected = fs::read_to_string(dir.join(".content-sha256")).ok()?;
    let expected = expected.trim();
    if expected.len() != 64 {
        return None;
    }
    let actual = stdlib_content_sha256(tc, target, release).ok()?;
    if actual != expected {
        return None;
    }
    // Best-effort stamp `.key` so subsequent runs take 0 ms.
    let _ = fs::write(dir.join(".key"), format!("{key}\n"));
    Some(dir)
}

/// Stamps `.key` on a bundled `stdlib-built/debug` right after `danger toolchain install`.
pub(crate) fn seal_bundled_stdlib(tc_root: &Path, target: Target) -> bool {
    let tc = LocalToolchain {
        rattle: tc_root.join("bin/rattle"),
        sources: tc_root.join("rattle"),
        mir_cache: tc_root.join("stdlib-built"),
    };
    let is_arm64 = target == Target::Aarch64;
    let Ok(key) = stdlib_key(&tc, target, false) else {
        return false;
    };
    bundled_stdlib_dir(&tc, target, false, &key, is_arm64).is_some()
}

/// Ensures prebuilt `BuiltFiles` for the 7 Rattle standard library crates exist in
/// `<mir_cache>/stdlib-built/<key>/` (or a verified bundled `stdlib-built/` inside
/// an installed toolchain) and returns the CLI crate specs
/// (`core=<dir>/core.rti`, ...) plus the stdlib key.
pub(crate) fn ensure_stdlib_built(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
) -> Result<(String, Vec<String>), String> {
    let key = stdlib_key(tc, target, release)?;
    let dir = tc.mir_cache.join("stdlib-built").join(&key);
    let is_arm64 = target == Target::Aarch64;
    if stdlib_complete(&dir, is_arm64) {
        return Ok((key, stdlib_specs(&dir)));
    }
    if let Some(bundled) = bundled_stdlib_dir(tc, target, release, &key, is_arm64) {
        return Ok((key, stdlib_specs(&bundled)));
    }
    let parent = dir.parent().ok_or("missing stdlib cache parent")?;
    fs::create_dir_all(parent)
        .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;

    let lock_path = parent.join(format!(".{key}.lock"));
    let lock_file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&lock_path)
        .map_err(|e| format!("cannot open {}: {e}", lock_path.display()))?;
    lock_file
        .lock()
        .map_err(|e| format!("cannot lock {}: {e}", lock_path.display()))?;

    // Re-check after acquiring lock in case a sibling process just built it.
    if stdlib_complete(&dir, is_arm64) {
        return Ok((key, stdlib_specs(&dir)));
    }

    let tmp = parent.join(format!(".tmp-{key}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)
        .map_err(|e| format!("cannot create {}: {e}", tmp.display()))?;

    let build_result = build_stdlib_into(tc, target, release, is_arm64, &tmp);
    if let Err(err) = build_result {
        let _ = fs::remove_dir_all(&tmp);
        return Err(err);
    }
    if !stdlib_outputs(&tmp, is_arm64) || stdlib_key(tc, target, release)? != key {
        let _ = fs::remove_dir_all(&tmp);
        return Err("Rattle standard library outputs are incomplete or the toolchain changed during the build".into());
    }
    fs::write(tmp.join(".complete"), b"ok\n")
        .map_err(|e| format!("cannot finalize stdlib cache: {e}"))?;
    // With the key lock held, an existing directory here is incomplete.
    // Publish the new set instead of discarding the repair.
    if dir.exists() {
        fs::remove_dir_all(&dir).map_err(|e| format!("cannot replace {}: {e}", dir.display()))?;
    }
    fs::rename(&tmp, &dir).map_err(|e| format!("cannot publish stdlib cache {}: {e}", dir.display()))?;
    Ok((key, stdlib_specs(&dir)))
}

fn stdlib_outputs(dir: &Path, is_arm64: bool) -> bool {
    let extensions: &[&str] = if is_arm64 {
        &["rti", "rtc", "rtb"]
    } else {
        &["rti", "rtc", "rtb", "rtg", "rts", "rto"]
    };
    STDLIB_CRATES.iter().all(|(name, _)| {
        extensions.iter().all(|ext| dir.join(format!("{name}.{ext}")).is_file())
    })
}

fn stdlib_complete(dir: &Path, is_arm64: bool) -> bool {
    dir.join(".complete").is_file() && stdlib_outputs(dir, is_arm64)
}

fn stdlib_specs(dir: &Path) -> Vec<String> {
    STDLIB_CRATES
        .iter()
        .map(|(name, _)| format!("{name}={}", dir.join(format!("{name}.rti")).display()))
        .collect()
}

fn build_stdlib_into(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    is_arm64: bool,
    out: &Path,
) -> Result<(), String> {
    let target_flag = rattle_target_flag(target);
    // Topological waves so independent crates (`os`+`global`, `access`+`alloc`) build in parallel!
    let waves: &[&[(&str, &[&str])]] = &[
        &[("core", &[])],
        &[("os", &["core"]), ("global", &["core"])],
        &[("access", &["core", "os"]), ("alloc", &["core", "global"])],
        &[("heap", &["core", "access", "os"])],
        &[("std", &["core", "access", "alloc", "global", "heap", "os"])],
    ];
    for wave in waves {
        if wave.len() == 1 {
            let (name, deps) = wave[0];
            build_one_stdlib_crate(tc, target_flag, release, is_arm64, out, name, deps)?;
        } else {
            std::thread::scope(|scope| {
                let handles: Vec<_> = wave
                    .iter()
                    .map(|&(name, deps)| {
                        scope.spawn(move || {
                            build_one_stdlib_crate(
                                tc,
                                target_flag,
                                release,
                                is_arm64,
                                out,
                                name,
                                deps,
                            )
                        })
                    })
                    .collect();
                for handle in handles {
                    handle
                        .join()
                        .map_err(|_| "stdlib cache worker panicked".to_string())??;
                }
                Ok::<(), String>(())
            })?;
        }
    }
    Ok(())
}

fn build_one_stdlib_crate(
    tc: &LocalToolchain,
    target_flag: Option<&str>,
    release: bool,
    is_arm64: bool,
    out: &Path,
    name: &str,
    deps: &[&str],
) -> Result<(), String> {
    let root = tc.sources.join("library").join(name).join("src/lib.rt");
    let mut common: Vec<OsString> = vec![
        "--library-crates".into(),
        STDLIB_LIST.into(),
        "--crate-name".into(),
        name.into(),
    ];
    if let Some(tf) = target_flag {
        common.push("--target".into());
        common.push(tf.into());
    }
    if release {
        common.push("--no-debug-assertions".into());
        common.push(name.into());
    }
    for dep in deps {
        common.push("--interface".into());
        common.push(out.join(format!("{dep}.rti")).into_os_string());
        common.push("--codegen-interface".into());
        common.push(out.join(format!("{dep}.rtc")).into_os_string());
    }

    let rti = out.join(format!("{name}.rti"));
    let rtc = out.join(format!("{name}.rtc"));
    let rtb = out.join(format!("{name}.rtb"));

    // 1. interface + codegen-interface
    let mut cmd = Command::new(&tc.rattle);
    cmd.arg("interface")
        .args(&common)
        .arg("--output")
        .arg(&rti)
        .arg("--codegen-output")
        .arg(&rtc)
        .arg(&root);
    run_checked(&mut cmd, &format!("stdlib interface {name}"))?;

    // 2. bodies (and .rtg export on x86-64)
    let mut cmd = Command::new(&tc.rattle);
    cmd.arg("bodies").args(&common).arg("--output").arg(&rtb);
    if !is_arm64 {
        cmd.arg("--export-output")
            .arg(out.join(format!("{name}.rtg")));
    }
    cmd.arg(&root);
    run_checked(&mut cmd, &format!("stdlib bodies {name}"))?;

    // 3. On x86-64, also produce .rts (and symlink .rto -> .rts) so `rattle build`
    //    can consume prebuilt objects directly without recompiling stdlib.
    if !is_arm64 {
        let rts = out.join(format!("{name}.rts"));
        let rto = out.join(format!("{name}.rto"));
        let mut cmd = Command::new(&tc.rattle);
        cmd.arg("object")
            .arg("--library-crates")
            .arg(STDLIB_LIST)
            .arg("--crate-name")
            .arg(name);
        if release {
            cmd.arg("--no-debug-assertions").arg(name);
        }
        cmd.arg("--output").arg(&rts).arg(&rtb);
        for dep in deps {
            cmd.arg(out.join(format!("{dep}.rtg")));
        }
        run_checked(&mut cmd, &format!("stdlib object {name}"))?;
        #[cfg(unix)]
        {
            let _ = fs::remove_file(&rto);
            std::os::unix::fs::symlink(format!("{name}.rts"), &rto)
                .map_err(|e| format!("cannot link {}: {e}", rto.display()))?;
        }
        #[cfg(not(unix))]
        {
            fs::copy(&rts, &rto).map_err(|e| format!("cannot copy {}: {e}", rto.display()))?;
        }
    }
    Ok(())
}

fn run_checked(cmd: &mut Command, label: &str) -> Result<(), String> {
    let out = cmd
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cannot run {label}: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{label} failed ({}):\n{}", out.status, stderr.trim()));
    }
    Ok(())
}

/// Build arguments for `rattle build --unproved ...` given prebuilt stdlib specs,
/// user crate specs, and options.
pub(crate) struct DirectRattleSpec {
    pub(crate) rattle: PathBuf,
    pub(crate) backend: Backend,
    pub(crate) target: Target,
    pub(crate) crate_name: String,
    pub(crate) output: PathBuf,
    pub(crate) stdlib_specs: Vec<String>,
    pub(crate) user_specs: Vec<String>,
    pub(crate) extra_options: Vec<String>,
    pub(crate) work_dir: Option<PathBuf>,
}

impl DirectRattleSpec {
    pub(crate) fn rattle_args(&self, incremental: bool) -> Vec<String> {
        self.rattle_args_mode(if incremental { Some("--incremental") } else { None })
    }

    pub(crate) fn rattle_watch_args(&self) -> Vec<String> {
        self.rattle_args_mode(Some("--watch"))
    }

    fn rattle_args_mode(&self, mode: Option<&str>) -> Vec<String> {
        let mut args = vec!["build".to_string(), "--unproved".to_string()];
        if let Some(flag) = mode {
            args.push(flag.to_string());
        } else if self.backend == Backend::RattleO3 {
            args.push("-O3".to_string());
        }
        if let Some(tf) = rattle_target_flag(self.target) {
            args.push("--target".to_string());
            args.push(tf.to_string());
        }
        args.push("--crate-name".to_string());
        args.push(self.crate_name.clone());
        args.push("--output".to_string());
        args.push(self.output.to_string_lossy().into_owned());
        args.push("--library-crates".to_string());
        args.push(STDLIB_LIST.to_string());
        args.push("--max-macro-steps".to_string());
        args.push("67108864".to_string());
        args.extend(self.extra_options.iter().cloned());
        args.extend(self.stdlib_specs.iter().cloned());
        args.extend(self.user_specs.iter().cloned());
        args
    }

    pub(crate) fn config_hash(&self, stdlib_key: &str) -> String {
        let rattle_stamp = FileStamp::of(&self.rattle)
            .map(FileStamp::encode)
            .unwrap_or_default();
        let mut material = format!(
            "daemon-cfg-v2\nrattle:{}:{rattle_stamp}\nstdlib:{stdlib_key}\n",
            self.rattle.display()
        );
        // A relative --output belongs to the requesting directory, not the
        // directory from which a previous daemon happened to be started.
        if let Some(wd) = self.work_dir.clone().or_else(|| std::env::current_dir().ok()) {
            material.push_str(&format!("cwd:{}\n", wd.display()));
        }
        for arg in self.rattle_args(true) {
            material.push_str(&arg);
            material.push('\n');
        }
        sha256_bytes(material.as_bytes())[..24].to_string()
    }
}

/// Filter out the benign unproved note from Rattle stderr while keeping all
/// real diagnostics intact.
pub(crate) fn filter_rattle_stderr(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    for line in bytes.split_inclusive(|&b| b == b'\n') {
        if line.starts_with(b"note: this build checks no proof") {
            continue;
        }
        out.extend_from_slice(line);
    }
    out
}

pub(crate) type StderrRewriter<'a> = &'a dyn Fn(&mut Vec<u8>);
pub(crate) type OwnedStderrRewriter = Box<dyn Fn(&mut Vec<u8>) + Send>;

/// Execute `rattle build --unproved` directly without the persistent daemon
/// (used for `--backend rattle-o3` or `DANGER_NO_DAEMON=1`). Still reuses the
/// prebuilt stdlib cache and skips `tar`/`gzip`/`base64`/`bash`.
pub(crate) fn run_direct_once(
    spec: &DirectRattleSpec,
    rewrite_stderr: Option<StderrRewriter<'_>>,
) -> Result<(), String> {
    if let Some(parent) = spec.output.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }
    let previous = FileStamp::of(&spec.output);
    let mut cmd = Command::new(&spec.rattle);
    cmd.args(spec.rattle_args(false)).stdin(Stdio::null());
    if let Some(wd) = &spec.work_dir {
        cmd.current_dir(wd);
    }
    let output = cmd
        .output()
        .map_err(|e| format!("cannot run Rattle compiler {}: {e}", spec.rattle.display()))?;
    let mut err = filter_rattle_stderr(&output.stderr);
    if let Some(rewriter) = rewrite_stderr {
        rewriter(&mut err);
    }
    if !err.is_empty() {
        let _ = io::stderr().write_all(&err);
    }
    if !output.status.success() {
        return Err(format!(
            "{} build of {} failed ({}). See the diagnostic above.",
            spec.backend.name(),
            spec.crate_name,
            output.status
        ));
    }
    require_output(&spec.output, previous)
}

/// Run `rattle build --unproved --watch` in the foreground, keeping the compiler
/// session resident in memory and rebuilding on every source file save.
pub(crate) fn run_watch(
    spec: &DirectRattleSpec,
    final_output: Option<&Path>,
    is_lib: bool,
    rewrite_stderr: Option<OwnedStderrRewriter>,
) -> Result<(), String> {
    if let Some(parent) = spec.output.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }
    let mut cmd = Command::new(&spec.rattle);
    cmd.args(spec.rattle_watch_args())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(wd) = &spec.work_dir {
        cmd.current_dir(wd);
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("cannot run Rattle compiler {}: {e}", spec.rattle.display()))?;
    let child_stdout = child
        .stdout
        .take()
        .ok_or("cannot capture Rattle watch stdout")?;
    let child_stderr = child
        .stderr
        .take()
        .ok_or("cannot capture Rattle watch stderr")?;

    let stderr_thread = std::thread::spawn(move || {
        let mut reader = BufReader::new(child_stderr);
        let mut line = Vec::new();
        let stderr = io::stderr();
        loop {
            line.clear();
            match reader.read_until(b'\n', &mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    if line.starts_with(b"note: this build checks no proof") {
                        continue;
                    }
                    if let Some(rewriter) = rewrite_stderr.as_deref() {
                        rewriter(&mut line);
                    }
                    let mut lock = stderr.lock();
                    let _ = lock.write_all(&line);
                    let _ = lock.flush();
                }
            }
        }
    });

    let display_out = final_output.unwrap_or(&spec.output);
    let mut reader = BufReader::new(child_stdout);
    let mut line = String::new();
    let mut round: u64 = 0;
    let started = Instant::now();
    loop {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                round += 1;
                let status = line.trim();
                if status == "ok" {
                    if !is_lib {
                        if let Some(dest) = final_output {
                            copy_or_link_executable(&spec.output, dest)?;
                        }
                    }
                    if round == 1 {
                        let ms = started.elapsed().as_secs_f64() * 1000.0;
                        if is_lib {
                            eprintln!("danger: watch #{round} ok ({ms:.1} ms) — watching for changes (Ctrl-C to stop)");
                        } else {
                            println!("{}", display_out.display());
                            let _ = io::stdout().flush();
                            eprintln!(
                                "danger: watch #{round} ok ({ms:.1} ms) -> {} (watching for changes, Ctrl-C to stop)",
                                display_out.display()
                            );
                        }
                    } else if is_lib {
                        eprintln!("danger: watch #{round} ok");
                    } else {
                        println!("{}", display_out.display());
                        let _ = io::stdout().flush();
                        eprintln!("danger: watch #{round} ok -> {}", display_out.display());
                    }
                } else if status == "failed" {
                    eprintln!("danger: watch #{round} failed (waiting for next edit)");
                }
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stderr_thread.join();
                return Err(format!("cannot read Rattle watch output: {e}"));
            }
        }
    }
    let _ = child.wait();
    let _ = stderr_thread.join();
    Ok(())
}

// A direct compiler invocation and a new daemon must produce an artifact.
// An already running incremental session may legitimately keep it unchanged.
fn require_output(path: &Path, previous: Option<FileStamp>) -> Result<(), String> {
    let current = FileStamp::of(path).filter(|st| st.size > 0);
    if current.is_none() || current == previous {
        return Err(format!("Rattle reported success without producing {}", path.display()));
    }
    Ok(())
}

/// Atomically copy a built executable to a requested `--output` path.
/// Never hard-links `src`: incrementing `src`'s link count invalidates Rattle's
/// `Stamp` (`nlink` check) and disables in-place binary patching on x86-64.
pub(crate) fn copy_or_link_executable(src: &Path, dst: &Path) -> Result<(), String> {
    let source = src.canonicalize().map_err(|e| format!("cannot open built executable {}: {e}", src.display()))?;
    if src == dst || dst.canonicalize().is_ok_and(|dest| dest == source) {
        return Ok(());
    }
    if let Some(parent) = dst.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }
    let tmp = dst.with_extension(format!("partial.{}", std::process::id()));
    let _ = fs::remove_file(&tmp);
    fs::copy(src, &tmp).map_err(|e| format!("cannot copy {}: {e}", dst.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755));
    }
    if let Err(e) = fs::rename(&tmp, dst) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("cannot replace {}: {e}", dst.display()));
    }
    Ok(())
}

#[cfg(unix)]
fn daemons_dir() -> Result<PathBuf, String> {
    let dir = Home::find()?.work.join("daemons");
    fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    Ok(dir)
}

/// Run an incremental build through the persistent local `rattle build --incremental`
/// daemon for `daemon_key` (spawning it transparently on first call or config change).
#[cfg(unix)]
pub(crate) fn run_via_daemon(
    daemon_key: &str,
    label: &str,
    stdlib_key: &str,
    spec: &DirectRattleSpec,
    rewrite_stderr: Option<StderrRewriter<'_>>,
) -> Result<(), String> {
    use std::os::unix::net::UnixStream;

    if !enabled() || spec.backend != Backend::Rattle {
        return run_direct_once(spec, rewrite_stderr);
    }
    if let Some(parent) = spec.output.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }

    let dir = daemons_dir()?;
    let sock = dir.join(format!("{daemon_key}.sock"));
    if std::os::unix::net::SocketAddr::from_pathname(&sock).is_err() {
        // A socket path over the platform limit cannot be bound. Avoid
        // waiting for the daemon startup timeout on every invocation.
        return run_direct_once(spec, rewrite_stderr);
    }
    let meta = dir.join(format!("{daemon_key}.meta"));
    let err_path = dir.join(format!("{daemon_key}.err"));
    let config_hash = spec.config_hash(stdlib_key);

    for attempt in 0..2 {
        match UnixStream::connect(&sock) {
            Ok(stream) => {
                match talk_to_daemon(stream, &config_hash, rewrite_stderr) {
                    Ok(DaemonReply::Ok) => return require_output(&spec.output, None),
                    Ok(DaemonReply::BuildFailed) => {
                        return Err(format!(
                            "{} build of {} failed. See the diagnostic above.",
                            spec.backend.name(),
                            spec.crate_name
                        ));
                    }
                    Ok(DaemonReply::MismatchOrDead) | Err(_) => {
                        if attempt == 1 {
                            break;
                        }
                        // Wait briefly for the old daemon to unlink its socket, then remove stale.
                        let deadline = Instant::now() + Duration::from_millis(500);
                        while sock.exists() && Instant::now() < deadline {
                            std::thread::sleep(Duration::from_millis(5));
                        }
                        let _ = fs::remove_file(&sock);
                    }
                }
            }
            Err(_) => {
                let _ = fs::remove_file(&sock);
            }
        }

        // Spawn a fresh persistent daemon and connect as soon as it binds the socket.
        let previous = FileStamp::of(&spec.output);
        spawn_daemon(&sock, &meta, &err_path, &config_hash, label, spec)?;
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut connected = None;
        while Instant::now() < deadline {
            if let Ok(stream) = UnixStream::connect(&sock) {
                connected = Some(stream);
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let Some(stream) = connected else {
            return run_direct_once(spec, rewrite_stderr);
        };
        match talk_to_daemon(stream, &config_hash, rewrite_stderr)? {
            DaemonReply::Ok => return require_output(&spec.output, previous),
            DaemonReply::BuildFailed => {
                return Err(format!(
                    "{} build of {} failed. See the diagnostic above.",
                    spec.backend.name(),
                    spec.crate_name
                ));
            }
            DaemonReply::MismatchOrDead => {
                if attempt == 1 {
                    return run_direct_once(spec, rewrite_stderr);
                }
            }
        }
    }

    run_direct_once(spec, rewrite_stderr)
}

#[cfg(not(unix))]
pub(crate) fn run_via_daemon(
    _daemon_key: &str,
    _label: &str,
    _stdlib_key: &str,
    spec: &DirectRattleSpec,
    rewrite_stderr: Option<StderrRewriter<'_>>,
) -> Result<(), String> {
    run_direct_once(spec, rewrite_stderr)
}

#[cfg(unix)]
enum DaemonReply {
    Ok,
    BuildFailed,
    MismatchOrDead,
}

#[cfg(unix)]
fn talk_to_daemon(
    mut stream: std::os::unix::net::UnixStream,
    config_hash: &str,
    rewrite_stderr: Option<StderrRewriter<'_>>,
) -> Result<DaemonReply, String> {
    stream
        .write_all(format!("BUILD {config_hash}\n").as_bytes())
        .map_err(|e| format!("cannot talk to incremental daemon: {e}"))?;
    let _ = stream.flush();

    let mut reader = BufReader::new(stream);
    let mut header = String::new();
    let n = reader
        .read_line(&mut header)
        .map_err(|e| format!("cannot read incremental daemon reply: {e}"))?;
    if n == 0 || !header.ends_with('\n') {
        return Ok(DaemonReply::MismatchOrDead);
    }
    let line = header.trim();
    if line == "MISMATCH" || line == "DEAD" {
        return Ok(DaemonReply::MismatchOrDead);
    }
    let (ok, len_str) = if let Some(rest) = line.strip_prefix("OK ") {
        (true, rest)
    } else if let Some(rest) = line.strip_prefix("ERR ") {
        (false, rest)
    } else {
        return Ok(DaemonReply::MismatchOrDead);
    };
    let Ok(len) = len_str.parse::<usize>() else {
        return Ok(DaemonReply::MismatchOrDead);
    };
    if len > 0 {
        let mut buf = vec![0u8; len];
        reader
            .read_exact(&mut buf)
            .map_err(|e| format!("cannot read diagnostics from incremental daemon: {e}"))?;
        let mut filtered = filter_rattle_stderr(&buf);
        if let Some(rewriter) = rewrite_stderr {
            rewriter(&mut filtered);
        }
        if !filtered.is_empty() {
            let _ = io::stderr().write_all(&filtered);
        }
    }
    Ok(if ok {
        DaemonReply::Ok
    } else {
        DaemonReply::BuildFailed
    })
}

#[cfg(unix)]
fn spawn_daemon(
    sock: &Path,
    meta: &Path,
    err_path: &Path,
    config_hash: &str,
    label: &str,
    spec: &DirectRattleSpec,
) -> Result<(), String> {
    use std::os::unix::process::CommandExt;

    let exe = std::env::current_exe()
        .map_err(|e| format!("cannot find current danger executable: {e}"))?;
    let idle_secs: u64 = std::env::var("DANGER_DAEMON_IDLE_SECS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(DEFAULT_IDLE_SECS);
    let mut cmd = Command::new(exe);
    cmd.arg("__rattle-daemon")
        .arg("--sock")
        .arg(sock)
        .arg("--meta")
        .arg(meta)
        .arg("--err")
        .arg(err_path)
        .arg("--config")
        .arg(config_hash)
        .arg("--label")
        .arg(label)
        .arg("--output")
        .arg(&spec.output)
        .arg("--idle-secs")
        .arg(idle_secs.to_string());
    if let Some(wd) = &spec.work_dir {
        cmd.arg("--cwd").arg(wd);
    }
    cmd.arg("--")
        .arg(&spec.rattle)
        .args(spec.rattle_args(true))
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .process_group(0);
    cmd.spawn()
        .map_err(|e| format!("cannot spawn incremental build daemon: {e}"))?;
    Ok(())
}

/// Top-level CLI dispatch for `danger __rattle-daemon` (internal) and
/// `danger daemon [status|stop]` (user-facing daemon control).
pub(crate) fn dispatch(raw: &[OsString]) -> Result<Option<ExitCode>, String> {
    let Some(first) = raw.first().and_then(|s| s.to_str()) else {
        return Ok(None);
    };
    if first == "__rattle-daemon" {
        #[cfg(unix)]
        {
            serve_cli(&raw[1..])?;
            return Ok(Some(ExitCode::SUCCESS));
        }
        #[cfg(not(unix))]
        {
            return Err("the incremental build daemon is only supported on Unix hosts".into());
        }
    }
    if first == "daemon" {
        let sub = raw.get(1).and_then(|s| s.to_str()).unwrap_or("status");
        match sub {
            "status" => {
                #[cfg(unix)]
                daemon_status()?;
                #[cfg(not(unix))]
                println!("Incremental daemon is not supported on this platform.");
                return Ok(Some(ExitCode::SUCCESS));
            }
            "stop" => {
                #[cfg(unix)]
                daemon_stop_all()?;
                #[cfg(not(unix))]
                println!("No daemons running.");
                return Ok(Some(ExitCode::SUCCESS));
            }
            "-h" | "--help" | "help" => {
                println!(
                    "Usage: danger daemon <status|stop>\n\n\
                     Manage persistent local incremental Rattle build daemons.\n\
                     Set DANGER_NO_DAEMON=1 to disable the daemon."
                );
                return Ok(Some(ExitCode::SUCCESS));
            }
            other => {
                return Err(format!(
                    "unknown `danger daemon` subcommand `{other}` (use `status` or `stop`)"
                ));
            }
        }
    }
    Ok(None)
}

#[cfg(unix)]
fn daemon_status() -> Result<(), String> {
    use std::os::unix::net::UnixStream;

    let dir = daemons_dir()?;
    let mut alive = 0usize;
    let entries = fs::read_dir(&dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("sock") {
            continue;
        }
        let meta_path = path.with_extension("meta");
        match UnixStream::connect(&path) {
            Ok(mut stream) => {
                let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
                let _ = stream.write_all(b"PING\n");
                let mut reply = String::new();
                let mut reader = BufReader::new(stream);
                if reader.read_line(&mut reply).is_ok() && reply.starts_with("PONG ") {
                    alive += 1;
                    let meta = fs::read_to_string(&meta_path).unwrap_or_default();
                    let label = meta
                        .lines()
                        .find_map(|l| l.strip_prefix("label="))
                        .unwrap_or("unknown");
                    let pid = reply.split_whitespace().nth(1).unwrap_or("?");
                    println!("  pid={pid}  {label}");
                } else {
                    let _ = fs::remove_file(&path);
                    let _ = fs::remove_file(&meta_path);
                }
            }
            Err(_) => {
                let _ = fs::remove_file(&path);
                let _ = fs::remove_file(&meta_path);
            }
        }
    }
    if alive == 0 {
        println!("No incremental Danger build daemons running.");
    } else {
        println!("{alive} incremental build daemon(s) running.");
    }
    Ok(())
}

#[cfg(unix)]
fn daemon_stop_all() -> Result<(), String> {
    use std::os::unix::net::UnixStream;

    let dir = daemons_dir()?;
    let mut stopped = 0usize;
    let entries = fs::read_dir(&dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("sock") {
            continue;
        }
        if let Ok(mut stream) = UnixStream::connect(&path) {
            let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
            let _ = stream.write_all(b"STOP\n");
            let mut reply = String::new();
            let mut reader = BufReader::new(stream);
            let _ = reader.read_line(&mut reply);
            stopped += 1;
        }
        let _ = fs::remove_file(&path);
        let _ = fs::remove_file(path.with_extension("meta"));
        let _ = fs::remove_file(path.with_extension("err"));
    }
    println!("Stopped {stopped} incremental build daemon(s).");
    Ok(())
}

#[cfg(unix)]
fn serve_cli(args: &[OsString]) -> Result<(), String> {
    use std::os::unix::net::UnixListener;

    let mut sock: Option<PathBuf> = None;
    let mut meta: Option<PathBuf> = None;
    let mut err_path: Option<PathBuf> = None;
    let mut config_hash = String::new();
    let mut label = String::new();
    let mut output_path = String::new();
    let mut cwd: Option<PathBuf> = None;
    let mut idle_secs = DEFAULT_IDLE_SECS;
    let mut rattle_cmd: Vec<OsString> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let key = args[i].to_str().unwrap_or("");
        if key == "--" {
            rattle_cmd = args[i + 1..].to_vec();
            break;
        }
        let val = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {key}"))?;
        match key {
            "--sock" => sock = Some(PathBuf::from(val)),
            "--meta" => meta = Some(PathBuf::from(val)),
            "--err" => err_path = Some(PathBuf::from(val)),
            "--config" => config_hash = val.to_string_lossy().into_owned(),
            "--label" => label = val.to_string_lossy().into_owned(),
            "--output" => output_path = val.to_string_lossy().into_owned(),
            "--cwd" => cwd = Some(PathBuf::from(val)),
            "--idle-secs" => {
                idle_secs = val.to_string_lossy().parse().unwrap_or(DEFAULT_IDLE_SECS);
            }
            _ => return Err(format!("unknown daemon option {key}")),
        }
        i += 2;
    }

    let sock = sock.ok_or("missing --sock")?;
    let meta = meta.ok_or("missing --meta")?;
    let err_path = err_path.ok_or("missing --err")?;
    if rattle_cmd.is_empty() {
        return Err("missing rattle command after --".into());
    }

    let _ = fs::remove_file(&sock);
    let listener = match UnixListener::bind(&sock) {
        Ok(l) => l,
        Err(_) => {
            // Another sibling already bound this socket.
            return Ok(());
        }
    };

    let _ = fs::write(
        &meta,
        format!(
            "pid={}\nconfig={config_hash}\nlabel={label}\noutput={output_path}\n",
            std::process::id()
        ),
    );

    // Open append-mode stderr file so every `write(2)` from `rattle` lands
    // synchronously in the page cache before `rattle` writes `ok\n`/`failed\n` to stdout.
    let _ = fs::remove_file(&err_path);
    let err_write = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&err_path)
        .map_err(|e| format!("cannot open {}: {e}", err_path.display()))?;
    let mut err_read = File::open(&err_path)
        .map_err(|e| format!("cannot open {}: {e}", err_path.display()))?;

    let mut cmd = Command::new(&rattle_cmd[0]);
    cmd.args(&rattle_cmd[1..])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::from(err_write));
    if let Some(dir) = &cwd {
        cmd.current_dir(dir);
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("cannot spawn rattle --incremental: {e}"))?;
    let mut child_in = child.stdin.take().ok_or("rattle stdin missing")?;
    let mut child_out = BufReader::new(child.stdout.take().ok_or("rattle stdout missing")?);

    let now_secs = || {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs()
    };
    let last_activity = Arc::new(AtomicU64::new(now_secs()));
    let shutting_down = Arc::new(AtomicBool::new(false));
    let watchdog_activity = Arc::clone(&last_activity);
    let watchdog_stop = Arc::clone(&shutting_down);
    let watchdog_sock = sock.clone();
    std::thread::spawn(move || {
        let check_interval = Duration::from_secs(idle_secs.clamp(1, 5));
        while !watchdog_stop.load(Ordering::Relaxed) {
            std::thread::sleep(check_interval);
            if watchdog_stop.load(Ordering::Relaxed) {
                break;
            }
            let elapsed = now_secs().saturating_sub(watchdog_activity.load(Ordering::Relaxed));
            if elapsed >= idle_secs {
                if let Ok(mut s) = std::os::unix::net::UnixStream::connect(&watchdog_sock) {
                    let _ = s.write_all(b"STOP\n");
                }
                break;
            }
        }
    });

    let mut initial_round_pending = true;
    let mut err_offset: u64 = 0;

    for incoming in listener.incoming() {
        let Ok(mut stream) = incoming else {
            break;
        };
        last_activity.store(now_secs(), Ordering::Relaxed);
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let mut line = String::new();
        let read_ok = {
            let mut r = BufReader::new(&stream);
            r.read_line(&mut line).is_ok()
        };
        if !read_ok {
            continue;
        }
        let req = line.trim();
        if req == "PING" {
            let _ = stream
                .write_all(format!("PONG {} {config_hash}\n", std::process::id()).as_bytes());
            continue;
        }
        if req == "STOP" {
            let _ = stream.write_all(b"BYE\n");
            break;
        }
        if let Some(wanted) = req.strip_prefix("BUILD ") {
            if wanted != config_hash {
                let _ = stream.write_all(b"MISMATCH\n");
                break;
            }
            if initial_round_pending {
                initial_round_pending = false;
            } else {
                err_offset = err_read.metadata().map(|m| m.len()).unwrap_or(err_offset);
                if child_in.write_all(b"\n").is_err() || child_in.flush().is_err() {
                    let _ = stream.write_all(b"DEAD\n");
                    break;
                }
            }
            let mut status_line = String::new();
            let got = child_out.read_line(&mut status_line);
            if !matches!(got, Ok(n) if n > 0) || !status_line.ends_with('\n') {
                let _ = stream.write_all(b"DEAD\n");
                break;
            }
            let end_offset = err_read.metadata().map(|m| m.len()).unwrap_or(err_offset);
            let mut diag = Vec::new();
            if end_offset > err_offset {
                let _ = err_read.seek(SeekFrom::Start(err_offset));
                let to_read = (end_offset - err_offset) as usize;
                diag.resize(to_read, 0);
                let _ = err_read.read_exact(&mut diag);
            }
            err_offset = end_offset;
            if err_offset > 2 * 1024 * 1024 {
                if let Ok(f) = OpenOptions::new().write(true).open(&err_path) {
                    if f.set_len(0).is_ok() {
                        err_offset = 0;
                    }
                }
            }
            let tag = if status_line.trim() == "ok" {
                "OK"
            } else {
                "ERR"
            };
            let header = format!("{tag} {}\n", diag.len());
            let _ = stream.write_all(header.as_bytes());
            if !diag.is_empty() {
                let _ = stream.write_all(&diag);
            }
        }
    }

    shutting_down.store(true, Ordering::Relaxed);
    drop(child_in);
    let _ = child.kill();
    let _ = child.wait();
    let _ = fs::remove_file(&sock);
    let _ = fs::remove_file(&meta);
    let _ = fs::remove_file(&err_path);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{filter_rattle_stderr, FileStamp};

    #[test]
    fn file_stamp_roundtrips() {
        let st = FileStamp {
            mtime_sec: 1_760_000_000,
            mtime_nsec: 123_456_789,
            size: 4096,
            identity: (1, 42, 1_760_000_123, 8),
        };
        assert_eq!(FileStamp::decode(&st.encode()), Some(st));
        assert_eq!(FileStamp::decode("bad"), None);
        assert_eq!(FileStamp::decode("1:2:3:4"), None);
    }

    #[test]
    fn filter_strips_only_unproved_note() {
        let input = b"note: this build checks no proof\nerror: mismatched types\nnote: keep me\n";
        let out = filter_rattle_stderr(input);
        assert_eq!(
            String::from_utf8_lossy(&out),
            "error: mismatched types\nnote: keep me\n"
        );
    }
}
