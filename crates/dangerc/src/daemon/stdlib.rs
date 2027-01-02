//! Prebuilt Rattle standard-library fingerprinting, cache validation, and compilation.

use crate::backend::{LocalToolchain, Target};
use crate::cargo::panic::Panics;
use crate::cli::toolchain::sha256_bytes;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const MAX_SYMLINK_DIR_DEPTH: usize = 32;

fn next_tmp_seq() -> u64 {
    TMP_SEQ.fetch_add(1, Ordering::Relaxed)
}

pub(crate) const STDLIB_CRATES: [(&str, &[&str]); 7] = [
    ("core", &[]),
    ("os", &["core"]),
    ("global", &["core"]),
    ("access", &["core", "os"]),
    ("alloc", &["core", "global"]),
    ("heap", &["core", "access", "os"]),
    ("std", &["core", "access", "alloc", "global", "heap", "os"]),
];

pub(crate) const STDLIB_LIST: &str = "core,os,access,heap,global,alloc,std";

/// Include Unix change time and file identity. Replacing a compiler or
/// restoring the original mtime on an edited manifest must invalidate the plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FileStamp {
    pub(crate) mtime_sec: i64,
    pub(crate) mtime_nsec: u32,
    pub(crate) size: u64,
    pub(super) identity: (u64, u64, i64, i64),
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

fn stdlib_key_cache_path(tc: &LocalToolchain, target: Target, release: bool, panics: Panics) -> PathBuf {
    let mode = match panics {
        Panics::Abort => "abort",
        Panics::UnwindMarked => "unwind",
        Panics::UnwindAll => "unwind-all",
    };
    let id = sha256_bytes(
        format!(
            "stdlib-key-cache-v1\n{}\n{}\n{}\n{release}\n{mode}\n",
            tc.rattle.display(),
            tc.sources.display(),
            rattle_target_flag(target).unwrap_or("x86_64-linux"),
        )
        .as_bytes(),
    );
    tc.mir_cache.join(format!(".stdlib-key-{}", &id[..16]))
}

fn try_cached_stdlib_key(cache_path: &Path, header_prefix: &str) -> Option<String> {
    let text = fs::read_to_string(cache_path).ok()?;
    let mut lines = text.lines();
    let header = lines.next()?;
    let rest = header.strip_prefix(header_prefix)?;
    let key = rest.trim();
    if key.len() != 16 {
        return None;
    }
    let entries: Vec<(bool, FileStamp, &str)> = lines
        .map(|line| {
            let mut parts = line.splitn(3, '\t');
            let kind = parts.next()?;
            let stamp = FileStamp::decode(parts.next()?)?;
            let path = parts.next()?;
            Some((kind == "D", stamp, path))
        })
        .collect::<Option<Vec<_>>>()?;
    if entries.is_empty() {
        return None;
    }
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, 4);
    let ok = if entries.len() < 128 || workers <= 1 {
        entries.iter().all(|&(is_dir, expected, path)| {
            let actual = fs::metadata(path)
                .ok()
                .and_then(|m| if is_dir { FileStamp::of_folder(&m) } else { FileStamp::from_meta(&m) });
            actual == Some(expected)
        })
    } else {
        let valid = std::sync::atomic::AtomicBool::new(true);
        let chunk_size = entries.len().div_ceil(workers);
        std::thread::scope(|scope| {
            for chunk in entries.chunks(chunk_size) {
                let valid = &valid;
                scope.spawn(move || {
                    for &(is_dir, expected, path) in chunk {
                        if !valid.load(Ordering::Relaxed) {
                            return;
                        }
                        let actual = fs::metadata(path).ok().and_then(|m| {
                            if is_dir {
                                FileStamp::of_folder(&m)
                            } else {
                                FileStamp::from_meta(&m)
                            }
                        });
                        if actual != Some(expected) {
                            valid.store(false, Ordering::Relaxed);
                            return;
                        }
                    }
                });
            }
        });
        valid.load(Ordering::Relaxed)
    };
    ok.then(|| key.to_string())
}

fn write_cached_stdlib_key(
    cache_path: &Path,
    header_prefix: &str,
    key: &str,
    dirs: &[(PathBuf, FileStamp)],
    files: &[(String, FileStamp)],
    lib_dir: &Path,
) {
    let Some(parent) = cache_path.parent() else {
        return;
    };
    if fs::create_dir_all(parent).is_err() {
        return;
    }
    let mut out = String::with_capacity((dirs.len() + files.len()) * 96);
    out.push_str(header_prefix);
    out.push_str(key);
    out.push('\n');
    for (dir, st) in dirs {
        out.push_str("D\t");
        out.push_str(&st.encode());
        out.push('\t');
        out.push_str(&dir.to_string_lossy());
        out.push('\n');
    }
    for (rel, st) in files {
        out.push_str("F\t");
        out.push_str(&st.encode());
        out.push('\t');
        out.push_str(&lib_dir.join(rel).to_string_lossy());
        out.push('\n');
    }
    let tmp = parent.join(format!(
        ".key-cache-tmp-{}-{}",
        std::process::id(),
        next_tmp_seq(),
    ));
    if fs::write(&tmp, out).is_ok() {
        let _ = fs::rename(&tmp, cache_path);
    }
}

/// Compute a fast fingerprint for `(rattle binary, library sources, target, release)`.
pub(crate) fn stdlib_key(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    panics: Panics,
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
    match panics {
        Panics::Abort => {}
        Panics::UnwindMarked => material.push_str("unwinds:true\n"),
        Panics::UnwindAll => material.push_str("unwinds:all\n"),
    }
    let mut header_prefix = format!("v1\t{}\t", rattle_stamp.encode());
    // An installation manifest does not make the compiler's library trees
    // immutable. A nested module can change without touching either root.
    if let Some(root) = tc.sources.parent() {
        for name in ["manifest.txt", "manifest.json"] {
            if let Some(stamp) = FileStamp::of(&root.join(name)) {
                let enc = stamp.encode();
                material.push_str(&format!("{name}:{enc}\n"));
                header_prefix.push_str(&enc);
            } else {
                header_prefix.push('-');
            }
            header_prefix.push('\t');
        }
    }
    let cache_path = stdlib_key_cache_path(tc, target, release, panics);
    if let Some(cached) = try_cached_stdlib_key(&cache_path, &header_prefix) {
        return Ok(cached);
    }
    let lib_dir = tc.sources.join("library");
    let mut files = Vec::with_capacity(512);
    let mut dirs = Vec::with_capacity(200);
    let mut work_dirs = Vec::with_capacity(64);
    for (crate_name, _) in STDLIB_CRATES {
        let src_dir = lib_dir.join(crate_name).join("src");
        if let Ok(meta) = fs::metadata(&src_dir) {
            if let Some(st) = FileStamp::of_folder(&meta) {
                dirs.push((src_dir.clone(), st));
            }
        }
        let entries = fs::read_dir(&src_dir)
            .map_err(|e| format!("cannot read {}: {e}", src_dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot read {}: {e}", src_dir.display()))?;
            let ft = entry
                .file_type()
                .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
            let path = entry.path();
            if ft.is_dir() || (ft.is_symlink() && fs::metadata(&path).is_ok_and(|m| m.is_dir())) {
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
                collect_source_stamps(&lib_dir, dir, 0, &mut dirs, &mut files)?;
            }
        } else {
            type StampChunk = (Vec<(PathBuf, FileStamp)>, Vec<(String, FileStamp)>);
            let next = std::sync::atomic::AtomicUsize::new(0);
            let chunks = std::thread::scope(|scope| -> Result<Vec<StampChunk>, String> {
                let mut handles = Vec::with_capacity(workers);
                for _ in 0..workers {
                    let lib_dir = &lib_dir;
                    let work_dirs = &work_dirs;
                    let next = &next;
                    handles.push(scope.spawn(move || {
                        let mut local_dirs = Vec::new();
                        let mut local_files = Vec::new();
                        loop {
                            let idx = next.fetch_add(1, Ordering::Relaxed);
                            if idx >= work_dirs.len() {
                                break;
                            }
                            collect_source_stamps(lib_dir, &work_dirs[idx], 0, &mut local_dirs, &mut local_files)?;
                        }
                        Ok::<_, String>((local_dirs, local_files))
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
            for (dchunk, fchunk) in chunks {
                dirs.extend(dchunk);
                files.extend(fchunk);
            }
        }
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    // Feed fixed-width stamps to the digest. Formatting every field for
    // every library module dominates a warm build in a debug CLI.
    let mut bytes = material.into_bytes();
    bytes.reserve(files.len() * 96);
    for (rel, st) in &files {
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
    let key = sha256_bytes(&bytes)[..16].to_string();
    write_cached_stdlib_key(&cache_path, &header_prefix, &key, &dirs, &files, &lib_dir);
    Ok(key)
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
    depth: usize,
    dirs_out: &mut Vec<(PathBuf, FileStamp)>,
    out: &mut Vec<(String, FileStamp)>,
) -> Result<(), String> {
    if depth >= MAX_SYMLINK_DIR_DEPTH {
        return Err(format!("library source directory nesting exceeded {MAX_SYMLINK_DIR_DEPTH} at {}", dir.display()));
    }
    if let Ok(meta) = fs::metadata(dir) {
        if let Some(st) = FileStamp::of_folder(&meta) {
            dirs_out.push((dir.to_path_buf(), st));
        }
    }
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let ft = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let path = entry.path();
        if ft.is_dir() || (ft.is_symlink() && fs::metadata(&path).is_ok_and(|m| m.is_dir())) {
            collect_source_stamps(base, &path, depth + 1, dirs_out, out)?;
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
        collect_source_paths(&lib_dir, &lib_dir.join(crate_name).join("src"), 0, &mut paths)?;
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
    depth: usize,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    if depth >= MAX_SYMLINK_DIR_DEPTH {
        return Err(format!("library source directory nesting exceeded {MAX_SYMLINK_DIR_DEPTH} at {}", dir.display()));
    }
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let ft = entry
            .file_type()
            .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let path = entry.path();
        if ft.is_dir() || (ft.is_symlink() && fs::metadata(&path).is_ok_and(|m| m.is_dir())) {
            collect_source_paths(base, &path, depth + 1, out)?;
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
    panics: Panics,
    key: &str,
    is_arm64: bool,
) -> Option<PathBuf> {
    if panics != Panics::Abort {
        return None;
    }
    let tc_root = tc.sources.parent()?;
    let profile = if release { "release" } else { "debug" };
    let dir = tc_root.join("stdlib-built").join(profile);
    if !stdlib_complete(&dir, is_arm64, Panics::Abort) {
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
    let key_tmp = dir.join(format!(".key-tmp-{}-{}", std::process::id(), next_tmp_seq()));
    if fs::write(&key_tmp, format!("{key}\n")).is_ok() {
        let _ = fs::rename(&key_tmp, dir.join(".key"));
    }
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
    let Ok(key) = stdlib_key(&tc, target, false, Panics::Abort) else {
        return false;
    };
    bundled_stdlib_dir(&tc, target, false, Panics::Abort, &key, is_arm64).is_some()
}

/// Ensures prebuilt `BuiltFiles` for the 7 Rattle standard library crates exist in
/// `<mir_cache>/stdlib-built/<key>/` (or a verified bundled `stdlib-built/` inside
/// an installed toolchain) and returns the CLI crate specs
/// (`core=<dir>/core.rti`, ...) plus the stdlib key.
pub(crate) fn ensure_stdlib_built(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    panics: Panics,
) -> Result<(String, Vec<String>), String> {
    let key = stdlib_key(tc, target, release, panics)?;
    let dir = tc.mir_cache.join("stdlib-built").join(&key);
    let is_arm64 = target == Target::Aarch64;
    if stdlib_complete(&dir, is_arm64, panics) {
        return Ok((key, stdlib_specs(&dir)));
    }
    if let Some(bundled) = bundled_stdlib_dir(tc, target, release, panics, &key, is_arm64) {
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
    if stdlib_complete(&dir, is_arm64, panics) {
        return Ok((key, stdlib_specs(&dir)));
    }

    let tmp = parent.join(format!(".tmp-{key}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)
        .map_err(|e| format!("cannot create {}: {e}", tmp.display()))?;

    let build_result = build_stdlib_into(tc, target, release, panics, is_arm64, &tmp);
    if let Err(err) = build_result {
        let _ = fs::remove_dir_all(&tmp);
        return Err(err);
    }
    if !stdlib_outputs(&tmp, is_arm64, panics) || stdlib_key(tc, target, release, panics)? != key {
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

fn stdlib_outputs(dir: &Path, is_arm64: bool, panics: Panics) -> bool {
    let unwinds = panics != Panics::Abort;
    let extensions: &[&str] = match (is_arm64, unwinds) {
        (true, false) => &["rti", "rtc", "rtb"],
        (true, true) => &["rti", "rtc", "rtb", "rtb.unwind"],
        (false, false) => &["rti", "rtc", "rtb", "rtg", "rts", "rto"],
        (false, true) => &["rti", "rtc", "rtb", "rtb.unwind", "rtg", "rtg.unwind", "rts", "rto"],
    };
    STDLIB_CRATES.iter().all(|(name, _)| {
        extensions.iter().all(|ext| dir.join(format!("{name}.{ext}")).is_file())
    })
}

fn stdlib_complete(dir: &Path, is_arm64: bool, panics: Panics) -> bool {
    dir.join(".complete").is_file() && stdlib_outputs(dir, is_arm64, panics)
}

pub(super) fn stdlib_specs(dir: &Path) -> Vec<String> {
    STDLIB_CRATES
        .iter()
        .map(|(name, _)| format!("{name}={}", dir.join(format!("{name}.rti")).display()))
        .collect()
}

#[derive(Clone, Copy)]
struct StdlibBuild<'a> {
    tc: &'a LocalToolchain,
    target_flag: Option<&'a str>,
    release: bool,
    panics: Panics,
    is_arm64: bool,
    out: &'a Path,
}

fn build_stdlib_into(
    tc: &LocalToolchain,
    target: Target,
    release: bool,
    panics: Panics,
    is_arm64: bool,
    out: &Path,
) -> Result<(), String> {
    let cfg = StdlibBuild {
        tc,
        target_flag: rattle_target_flag(target),
        release,
        panics,
        is_arm64,
        out,
    };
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
            build_one_stdlib_crate(cfg, name, deps)?;
        } else {
            std::thread::scope(|scope| {
                let handles: Vec<_> = wave
                    .iter()
                    .map(|&(name, deps)| scope.spawn(move || build_one_stdlib_crate(cfg, name, deps)))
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

fn build_one_stdlib_crate(cfg: StdlibBuild<'_>, name: &str, deps: &[&str]) -> Result<(), String> {
    let StdlibBuild { tc, target_flag, release, panics, is_arm64, out } = cfg;
    let unwinds = panics != Panics::Abort;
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
    if unwinds {
        common.push("--panic".into());
        common.push("unwind".into());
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
        if unwinds {
            cmd.arg("--panic").arg("unwind");
        }
        if panics == Panics::UnwindAll {
            cmd.arg("--unwind-as-rust");
        }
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn stdlib_key_follows_symlinked_subdirectory() {
        let root = std::env::temp_dir().join(format!("danger-stdlib-sym-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let rattle = root.join("bin/rattle");
        let sources = root.join("sources");
        let ext_dir = root.join("ext_mod");
        fs::create_dir_all(rattle.parent().unwrap()).unwrap();
        fs::write(&rattle, "fake").unwrap();
        fs::create_dir_all(&ext_dir).unwrap();
        fs::write(ext_dir.join("leaf.rt"), "pub fn v() -> u64 { 1 }\n").unwrap();
        for (name, _) in STDLIB_CRATES {
            let src_dir = sources.join("library").join(name).join("src");
            fs::create_dir_all(&src_dir).unwrap();
            fs::write(src_dir.join("lib.rt"), "").unwrap();
        }
        std::os::unix::fs::symlink(
            &ext_dir,
            sources.join("library/core/src/linked"),
        )
        .unwrap();
        let tc = LocalToolchain {
            rattle,
            sources,
            mir_cache: root.join("cache"),
        };
        let k1 = stdlib_key(&tc, Target::X86_64, false, Panics::Abort).unwrap();
        fs::write(ext_dir.join("leaf.rt"), "pub fn v() -> u64 { 2 }\n").unwrap();
        let k2 = std::panic::catch_unwind(|| {
            // Bump mtime/size cleanly to invalidate FileStamp even on coarse filesystems.
            fs::write(ext_dir.join("leaf.rt"), "pub fn v() -> u64 { 200 }\n").unwrap();
            stdlib_key(&tc, Target::X86_64, false, Panics::Abort).unwrap()
        })
        .unwrap();
        let _ = fs::remove_dir_all(&root);
        assert_ne!(k1, k2, "editing file inside symlinked subdir must change stdlib_key");
    }
}
