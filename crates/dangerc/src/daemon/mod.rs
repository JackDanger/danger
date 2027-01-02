//! Persistent local incremental build daemon and cached prebuilt standard library
//! for `--backend rattle` (and direct local execution for `--backend rattle-o3`).
//!
//! Eliminates `tar`/`gzip`/`base64`/`bash` staging overhead and keeps Rattle's
//! in-memory `build --incremental` compiler server warm across CLI invocations
//! so edits compile and link in milliseconds (sub-10ms on x86-64 Linux,
//! ~10-15ms on Apple Silicon macOS).

use crate::backend::{Backend, Target};
use crate::cli::toolchain::sha256_bytes;
use crate::home::Home;
use std::collections::HashSet;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};


pub(crate) mod deps;
#[cfg(unix)]
mod socket;
pub(crate) mod stdlib;

pub(crate) use self::stdlib::{
    current_exe_stamp, enabled, ensure_stdlib_built, rattle_target_flag, seal_bundled_stdlib,
    FileStamp,
};
pub(crate) use self::stdlib::STDLIB_LIST;

const DEFAULT_IDLE_SECS: u64 = 300;
/// How long it stays while at least half of the machine's memory is free. A new one compiles everything again,
/// which takes a hundred times as long as an edit.
const LONGEST_IDLE_SECS: u64 = 1800;
/// How often an idle daemon asks how much memory is free. That starts two programs on a Mac.
const MEMORY_CHECK_SECS: u64 = 15;
/// How long a daemon stays idle before it ends for a machine that is short of memory. It may hold a gigabyte.
const SHORT_IDLE_SECS: u64 = 120;
const EPHEMERAL_IDLE_SECS: u64 = 60;
const DEFAULT_TRIM_IDLE_SECS: u64 = 10;
const DEFAULT_MAX_DAEMONS: usize = 3;
const DEFAULT_MAX_DAEMON_MB: u64 = 2048;
const DEFAULT_DAEMON_THREADS: usize = 4;

/// How long a daemon may be idle: `usual` seconds, or `longest` while memory is plentiful.
#[derive(Clone, Copy)]
struct IdleLimit {
    usual: u64,
    longest: u64,
}

impl IdleLimit {
    /// Below `usual` only a lack of memory ends it, and from there on only plenty of it keeps it.
    fn is_reached(self, idle: u64, is_memory_short: impl FnOnce() -> bool, is_memory_plentiful: impl FnOnce() -> bool) -> bool {
        if idle >= self.usual {
            idle >= self.longest || !is_memory_plentiful()
        } else {
            idle >= SHORT_IDLE_SECS && is_memory_short()
        }
    }
}

fn now_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs()
}

fn is_ephemeral_path(path: &Path) -> bool {
    path.starts_with("/tmp")
        || path.starts_with("/var/tmp")
        || path.starts_with(std::env::temp_dir())
}

fn default_idle_secs_for(
    sock: &Path,
    output: &Path,
    work_dir: Option<&Path>,
    env_override: Option<&str>,
) -> u64 {
    if let Some(val) = env_override.and_then(|v| v.parse::<u64>().ok()) {
        return val;
    }
    if is_ephemeral_path(sock)
        || is_ephemeral_path(output)
        || work_dir.is_some_and(is_ephemeral_path)
    {
        EPHEMERAL_IDLE_SECS
    } else {
        DEFAULT_IDLE_SECS
    }
}

fn trim_idle_secs() -> u64 {
    std::env::var("DANGER_DAEMON_TRIM_SECS")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(DEFAULT_TRIM_IDLE_SECS)
}

fn max_daemons() -> usize {
    std::env::var("DANGER_MAX_DAEMONS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(DEFAULT_MAX_DAEMONS)
}

fn max_daemon_mb() -> u64 {
    std::env::var("DANGER_DAEMON_MAX_MB")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .unwrap_or(DEFAULT_MAX_DAEMON_MB)
}

pub(super) fn daemon_threads() -> Option<usize> {
    if let Ok(raw) = std::env::var("DANGER_RATTLE_THREADS") {
        let trimmed = raw.trim();
        if trimmed == "0" {
            return None;
        }
        if let Ok(n) = trimmed.parse::<usize>() {
            if n > 0 {
                return Some(n);
            }
        }
    }
    let avail = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(DEFAULT_DAEMON_THREADS);
    Some(avail.clamp(1, DEFAULT_DAEMON_THREADS))
}

/// Resolve `.pfacts` paths for a Rattle build: prefers `RATTLE_PROOF_FACTS` when set,
/// otherwise auto-detects a sibling `<source>.pfacts` (e.g. `foo.rs.pfacts`, as emitted by
/// `danger check --prove --output`) or `<stem>.pfacts` (e.g. `foo.pfacts`) file when present.
pub(crate) fn resolve_proof_facts(source: Option<&Path>) -> Option<String> {
    if let Ok(val) = std::env::var("RATTLE_PROOF_FACTS") {
        let trimmed = val.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_string());
        }
    }
    let src = source?;
    for sibling in [src.with_added_extension("pfacts"), src.with_extension("pfacts")] {
        if sibling.is_file() {
            let canonical = sibling.canonicalize().unwrap_or(sibling);
            return Some(canonical.to_string_lossy().into_owned());
        }
    }
    None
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
    pub(crate) proof_facts: Option<String>,
}

/// The compiler's option to compile every crate and link none, which released ones may lack.
pub(crate) const NO_LINK: &str = "--no-link";

/// The compiler's option to say what an image for foreign code has to be linked with, instead of needing
/// one from the start. Released compilers may lack it.
pub(crate) const IMAGE_ON_DEMAND: &str = "--image-on-demand";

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
        if matches!(mode, Some("--incremental" | "--watch"))
            && !self.extra_options.iter().any(|o| o == "--threads")
        {
            if let Some(threads) = daemon_threads() {
                args.push("--threads".to_string());
                args.push(threads.to_string());
            }
        }
        // Only a build that runs again takes these, or for the image an optimized one.
        let mut options = self.extra_options.iter();
        while let Some(option) = options.next() {
            let is_taken = match option.as_str() {
                NO_LINK => mode.is_some(),
                IMAGE_ON_DEMAND => mode.is_some() || self.backend == Backend::RattleO3,
                _ => true,
            };
            if is_taken {
                args.push(option.clone());
            } else if option == IMAGE_ON_DEMAND {
                options.next();
            }
        }
        args.extend(self.stdlib_specs.iter().cloned());
        args.extend(self.user_specs.iter().cloned());
        args
    }

    pub(crate) fn config_hash(&self, stdlib_key: &str) -> String {
        let rattle_stamp = FileStamp::of(&self.rattle)
            .map(FileStamp::encode)
            .unwrap_or_default();
        let mut material = format!(
            "daemon-cfg-v2\nrattle:{}:{rattle_stamp}\nstdlib:{stdlib_key}\nthreads:{:?}\n",
            self.rattle.display(),
            daemon_threads()
        );
        // A relative --output belongs to the requesting directory, not the
        // directory from which a previous daemon happened to be started.
        if let Some(wd) = self.work_dir.clone().or_else(|| std::env::current_dir().ok()) {
            material.push_str(&format!("cwd:{}\n", wd.display()));
        }
        if let Some(pf) = &self.proof_facts {
            material.push_str(&format!("pfacts:{pf}\n"));
            for part in pf.split(':') {
                if !part.is_empty() {
                    let stamp = FileStamp::of(Path::new(part))
                        .map(FileStamp::encode)
                        .unwrap_or_default();
                    material.push_str(&format!("pfact-stamp:{part}:{stamp}\n"));
                }
            }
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

/// Links the object that an optimized build left beside the image that it asked for.
pub(crate) fn link_asked(spec: &DirectRattleSpec, image: &Path) -> Result<(), String> {
    let mut object = image.as_os_str().to_owned();
    object.push(".rto");
    let previous = FileStamp::of(&spec.output);
    let output = Command::new(&spec.rattle)
        .args(["link", "--unproved", "--crate-name", &spec.crate_name, "--image"])
        .arg(image)
        .arg("--output")
        .arg(&spec.output)
        .arg(&object)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cannot run Rattle compiler {}: {e}", spec.rattle.display()))?;
    let _ = fs::remove_file(&object);
    let _ = io::stderr().write_all(&filter_rattle_stderr(&output.stderr));
    if !output.status.success() {
        return Err(format!("{} link of {} failed ({}). See the diagnostic above.", spec.backend.name(), spec.crate_name, output.status));
    }
    require_output(&spec.output, previous)
}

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
    if let Some(pf) = &spec.proof_facts {
        cmd.env("RATTLE_PROOF_FACTS", pf);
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
    if let Some(pf) = &spec.proof_facts {
        cmd.env("RATTLE_PROOF_FACTS", pf);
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

#[cfg(unix)]
fn registry_dir() -> Option<PathBuf> {
    let dir = std::env::var_os("DANGER_DAEMON_REGISTRY_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            crate::home::cache_dir()
                .or_else(|| Some(std::env::temp_dir()))
                .map(|d| d.join("daemons").join("registry"))
        })?;
    fs::create_dir_all(&dir).ok()?;
    Some(dir)
}

#[cfg(unix)]
fn registry_entry_path(sock: &Path) -> Option<PathBuf> {
    let key = &sha256_bytes(sock.to_string_lossy().as_bytes())[..24];
    Some(registry_dir()?.join(format!("{key}.entry")))
}

#[cfg(unix)]
struct RegistryEntry {
    sock: PathBuf,
    label: String,
    child_pid: u32,
    last_used: u64,
}

#[cfg(unix)]
struct RegistryRecord<'a> {
    pid: u32,
    child_pid: u32,
    sock: &'a Path,
    meta: &'a Path,
    err_path: &'a Path,
    label: &'a str,
    last_used: u64,
}

#[cfg(unix)]
fn write_registry_entry(path: &Path, rec: &RegistryRecord<'_>) {
    let Some(parent) = path.parent() else { return };
    let _ = fs::create_dir_all(parent);
    let content = format!(
        "pid={}\nchild_pid={}\nsock={}\nmeta={}\nerr={}\nlabel={}\nlast_used={}\n",
        rec.pid,
        rec.child_pid,
        rec.sock.display(),
        rec.meta.display(),
        rec.err_path.display(),
        rec.label,
        rec.last_used,
    );
    let tmp = path.with_extension(format!("tmp.{}", rec.pid));
    if fs::write(&tmp, content).is_ok() {
        let _ = fs::rename(&tmp, path);
    }
}

#[cfg(unix)]
fn read_registry_entry(path: &Path) -> Option<RegistryEntry> {
    let text = fs::read_to_string(path).ok()?;
    let mut sock = None;
    let mut label = String::new();
    let mut child_pid = 0u32;
    let mut last_used = 0u64;
    for line in text.lines() {
        if let Some(v) = line.strip_prefix("sock=") {
            sock = Some(PathBuf::from(v));
        } else if let Some(v) = line.strip_prefix("label=") {
            label = v.to_string();
        } else if let Some(v) = line.strip_prefix("child_pid=") {
            child_pid = v.parse().unwrap_or(0);
        } else if let Some(v) = line.strip_prefix("last_used=") {
            last_used = v.parse().unwrap_or(0);
        }
    }
    Some(RegistryEntry {
        sock: sock?,
        label,
        child_pid,
        last_used,
    })
}

#[cfg(target_os = "linux")]
fn read_proc_rss_mb(pid: u32) -> Option<u64> {
    if pid == 0 {
        return None;
    }
    let text = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let kib: u64 = text
        .lines()
        .find_map(|l| l.strip_prefix("VmRSS:"))?
        .split_whitespace()
        .next()?
        .parse()
        .ok()?;
    Some(kib.div_ceil(1024))
}

#[cfg(not(target_os = "linux"))]
fn read_proc_rss_mb(_pid: u32) -> Option<u64> {
    None
}

struct PongInfo {
    pid: String,
    last_used: Option<u64>,
    child_pid: Option<u32>,
}

fn parse_pong(reply: &str) -> Option<PongInfo> {
    let mut parts = reply.split_whitespace();
    if parts.next()? != "PONG" {
        return None;
    }
    let pid = parts.next()?.to_string();
    let _cfg = parts.next()?;
    let last_used = parts
        .next()
        .and_then(|_| parts.next())
        .and_then(|v| v.parse::<u64>().ok());
    let child_pid = parts.next().and_then(|v| v.parse::<u32>().ok());
    Some(PongInfo {
        pid,
        last_used,
        child_pid,
    })
}

#[cfg(unix)]
fn sock_identity(path: &Path) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    let meta = fs::symlink_metadata(path).ok()?;
    Some((meta.dev(), meta.ino()))
}

#[cfg(unix)]
fn cleanup_and_kill(
    child_handle: &Arc<Mutex<Option<std::process::Child>>>,
    sock: &Path,
    bound_id: Option<(u64, u64)>,
    meta: &Path,
    err_path: &Path,
    reg_entry: Option<&Path>,
) {
    if let Ok(mut guard) = child_handle.lock() {
        if let Some(mut child) = guard.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
    if bound_id.is_some() && sock_identity(sock) == bound_id {
        let _ = fs::remove_file(sock);
    }
    let _ = fs::remove_file(meta);
    let _ = fs::remove_file(err_path);
    if let Some(entry) = reg_entry {
        let _ = fs::remove_file(entry);
    }
}

#[cfg(unix)]
fn evict_excess_daemons(incoming_sock: &Path) {
    let max_d = max_daemons();
    let max_mb = max_daemon_mb();
    if max_d == 0 && max_mb == 0 {
        return;
    }
    let Some(reg_dir) = registry_dir() else {
        return;
    };
    evict_excess_daemons_in(&reg_dir, incoming_sock, max_d, max_mb);
}

#[cfg(unix)]
fn evict_excess_daemons_in(reg_dir: &Path, incoming_sock: &Path, max_d: usize, max_mb: u64) {

    if max_d == 0 && max_mb == 0 {
        return;
    }
    let Ok(entries) = fs::read_dir(reg_dir) else {
        return;
    };
    let mut alive_count = 0usize;
    let mut total_rss_mb = 0u64;
    let mut evictable: Vec<(u64, u64, PathBuf, PathBuf)> = Vec::new();

    for entry in entries.flatten() {
        let entry_path = entry.path();
        if entry_path.extension().and_then(|e| e.to_str()) != Some("entry") {
            continue;
        }
        let Some(parsed) = read_registry_entry(&entry_path) else {
            let _ = fs::remove_file(&entry_path);
            continue;
        };
        if parsed.sock == incoming_sock {
            continue;
        }
        match socket::connect(&parsed.sock) {
            Ok(mut stream) => {
                let _ = stream.set_read_timeout(Some(Duration::from_millis(150)));
                let _ = stream.set_write_timeout(Some(Duration::from_millis(150)));
                let _ = stream.write_all(b"PING\n");
                let mut reply = String::new();
                let mut reader = BufReader::new(stream);
                if reader.read_line(&mut reply).is_ok() {
                    if let Some(pong) = parse_pong(&reply) {
                        let last_used = pong.last_used.unwrap_or(parsed.last_used);
                        let child_pid = pong.child_pid.unwrap_or(parsed.child_pid);
                        let rss_mb = read_proc_rss_mb(child_pid).unwrap_or(0);
                        alive_count += 1;
                        total_rss_mb = total_rss_mb.saturating_add(rss_mb);
                        evictable.push((last_used, rss_mb, parsed.sock, entry_path));
                    } else {
                        let rss_mb = read_proc_rss_mb(parsed.child_pid).unwrap_or(0);
                        alive_count += 1;
                        total_rss_mb = total_rss_mb.saturating_add(rss_mb);
                    }
                } else {
                    let rss_mb = read_proc_rss_mb(parsed.child_pid).unwrap_or(0);
                    alive_count += 1;
                    total_rss_mb = total_rss_mb.saturating_add(rss_mb);
                }
            }
            Err(_) => {
                let _ = fs::remove_file(&entry_path);
            }
        }
    }

    evictable.sort_by_key(|(last_used, _, _, _)| *last_used);
    for (_, rss_mb, sock, entry_path) in evictable {
        let over_count = max_d > 0 && alive_count >= max_d;
        let over_mem = max_mb > 0 && total_rss_mb >= max_mb;
        if !over_count && !over_mem {
            break;
        }
        if let Ok(mut stream) = socket::connect(&sock) {
            let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
            let _ = stream.set_write_timeout(Some(Duration::from_millis(500)));
            let _ = stream.write_all(b"STOP\n");
            let mut reply = String::new();
            let mut reader = BufReader::new(stream);
            let _ = reader.read_line(&mut reply);
        }
        let _ = fs::remove_file(&entry_path);
        alive_count = alive_count.saturating_sub(1);
        total_rss_mb = total_rss_mb.saturating_sub(rss_mb);
    }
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

    if !enabled() || spec.backend != Backend::Rattle {
        return run_direct_once(spec, rewrite_stderr);
    }
    if let Some(parent) = spec.output.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }

    let dir = daemons_dir()?;
    let sock = dir.join(format!("{daemon_key}.sock"));
    if !socket::can_hold(&sock) {
        eprintln!("danger: the path of this folder is too long for incremental builds, so each build is a whole one. Set DANGER_TARGET_DIR to a shorter path.");
        return run_direct_once(spec, rewrite_stderr);
    }
    let meta = dir.join(format!("{daemon_key}.meta"));
    let err_path = dir.join(format!("{daemon_key}.err"));
    let config_hash = spec.config_hash(stdlib_key);

    for attempt in 0..2 {
        match socket::connect(&sock) {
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
        evict_excess_daemons(&sock);
        let previous = FileStamp::of(&spec.output);
        spawn_daemon(&sock, &meta, &err_path, &config_hash, label, spec)?;
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut connected = None;
        while Instant::now() < deadline {
            if let Ok(stream) = socket::connect(&sock) {
                connected = Some(stream);
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let Some(stream) = connected else {
            return run_direct_once(spec, rewrite_stderr);
        };
        // Another project's build may stop even a new daemon, to keep to the limit on all of them.
        match talk_to_daemon(stream, &config_hash, rewrite_stderr).unwrap_or(DaemonReply::MismatchOrDead) {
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
    let env_idle = std::env::var("DANGER_DAEMON_IDLE_SECS").ok();
    let idle_secs = default_idle_secs_for(
        sock,
        &spec.output,
        spec.work_dir.as_deref(),
        env_idle.as_deref(),
    );
    // A limit that someone chose, and that of a folder that won't last, is exact.
    let longest = if env_idle.is_none() && idle_secs == DEFAULT_IDLE_SECS { LONGEST_IDLE_SECS } else { idle_secs };
    let trim_secs = trim_idle_secs();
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
        .arg(idle_secs.to_string())
        .arg("--longest-idle-secs")
        .arg(longest.to_string())
        .arg("--trim-secs")
        .arg(trim_secs.to_string());
    if let Some(wd) = &spec.work_dir {
        cmd.arg("--cwd").arg(wd);
    }
    if let Some(pf) = &spec.proof_facts {
        cmd.env("RATTLE_PROOF_FACTS", pf);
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
                let stop_all = match raw.get(2).and_then(|s| s.to_str()) {
                    None => false,
                    Some("--all") => true,
                    Some(other) => {
                        return Err(format!(
                            "unknown `danger daemon stop` option `{other}` (use `--all`)"
                        ));
                    }
                };
                #[cfg(unix)]
                daemon_stop(stop_all)?;
                #[cfg(not(unix))]
                {
                    let _ = stop_all;
                    println!("No daemons running.");
                }
                return Ok(Some(ExitCode::SUCCESS));
            }
            "-h" | "--help" | "help" => {
                println!(
                    "Usage: danger daemon <status|stop [--all]>\n\n\
                     Manage persistent local incremental Rattle build daemons.\n\
                     Env: DANGER_NO_DAEMON=1, DANGER_MAX_DAEMONS=3, DANGER_DAEMON_MAX_MB=2048,\n\
                          DANGER_DAEMON_IDLE_SECS=300 (1800 while half the memory is free, 60 for /tmp),\n\
                          DANGER_DAEMON_TRIM_SECS=10,\n\
                          DANGER_RATTLE_THREADS=4 (0 = all cores)."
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
fn collect_daemon_sockets(include_global: bool) -> Result<Vec<(PathBuf, Option<PathBuf>, bool)>, String> {
    let dir = daemons_dir()?;
    let mut seen = HashSet::new();
    let mut found = Vec::new();
    let entries = fs::read_dir(&dir)
        .map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("sock") {
            continue;
        }
        seen.insert(path.clone());
        let reg = registry_entry_path(&path).filter(|p| p.exists());
        found.push((path, reg, true));
    }
    if include_global {
        if let Some(reg_dir) = registry_dir() {
            if let Ok(entries) = fs::read_dir(&reg_dir) {
                for entry in entries.flatten() {
                    let entry_path = entry.path();
                    if entry_path.extension().and_then(|e| e.to_str()) != Some("entry") {
                        continue;
                    }
                    let Some(parsed) = read_registry_entry(&entry_path) else {
                        let _ = fs::remove_file(&entry_path);
                        continue;
                    };
                    if seen.insert(parsed.sock.clone()) {
                        found.push((parsed.sock, Some(entry_path), false));
                    }
                }
            }
        }
    }
    Ok(found)
}

#[cfg(unix)]
fn daemon_status() -> Result<(), String> {

    let mut alive = 0usize;
    let now = now_secs();
    for (path, reg_entry, _) in collect_daemon_sockets(true)? {
        let meta_path = path.with_extension("meta");
        let err_path = path.with_extension("err");
        match socket::connect(&path) {
            Ok(mut stream) => {
                let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
                let _ = stream.write_all(b"PING\n");
                let mut reply = String::new();
                let mut reader = BufReader::new(stream);
                if reader.read_line(&mut reply).is_ok() {
                    if let Some(pong) = parse_pong(&reply) {
                        alive += 1;
                        let meta = fs::read_to_string(&meta_path).unwrap_or_default();
                        let label = meta
                            .lines()
                            .find_map(|l| l.strip_prefix("label="))
                            .map(str::to_owned)
                            .or_else(|| {
                                reg_entry
                                    .as_deref()
                                    .and_then(read_registry_entry)
                                    .map(|e| e.label)
                            })
                            .unwrap_or_else(|| "unknown".to_string());
                        let child_pid = pong.child_pid.or_else(|| {
                            reg_entry
                                .as_deref()
                                .and_then(read_registry_entry)
                                .map(|e| e.child_pid)
                        });
                        let rss_part = child_pid
                            .and_then(read_proc_rss_mb)
                            .map(|mb| format!("  rss={mb} MiB"))
                            .unwrap_or_default();
                        let idle_part = pong
                            .last_used
                            .map(|t| format!("  idle={}s", now.saturating_sub(t)))
                            .unwrap_or_default();
                        println!("  pid={}{rss_part}{idle_part}  {label}", pong.pid);
                        continue;
                    }
                }
                let _ = fs::remove_file(&path);
                let _ = fs::remove_file(&meta_path);
                let _ = fs::remove_file(&err_path);
                if let Some(entry) = reg_entry {
                    let _ = fs::remove_file(entry);
                }
            }
            Err(_) => {
                let _ = fs::remove_file(&path);
                let _ = fs::remove_file(&meta_path);
                let _ = fs::remove_file(&err_path);
                if let Some(entry) = reg_entry {
                    let _ = fs::remove_file(entry);
                }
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
fn daemon_stop(stop_all: bool) -> Result<(), String> {

    let include_global =
        stop_all || std::env::var_os("DANGER_TARGET_DIR").is_none_or(|v| v.is_empty());
    let mut stopped = 0usize;
    for (path, reg_entry, _) in collect_daemon_sockets(include_global)? {
        if let Ok(mut stream) = socket::connect(&path) {
            let _ = stream.set_read_timeout(Some(Duration::from_millis(500)));
            let _ = stream.set_write_timeout(Some(Duration::from_millis(500)));
            let _ = stream.write_all(b"STOP\n");
            let mut reply = String::new();
            let mut reader = BufReader::new(stream);
            let _ = reader.read_line(&mut reply);
            stopped += 1;
        }
        let _ = fs::remove_file(&path);
        let _ = fs::remove_file(path.with_extension("meta"));
        let _ = fs::remove_file(path.with_extension("err"));
        if let Some(entry) = reg_entry.or_else(|| registry_entry_path(&path)) {
            let _ = fs::remove_file(entry);
        }
    }
    println!("Stopped {stopped} incremental build daemon(s).");
    Ok(())
}

#[cfg(unix)]
fn serve_cli(args: &[OsString]) -> Result<(), String> {

    let mut sock: Option<PathBuf> = None;
    let mut meta: Option<PathBuf> = None;
    let mut err_path: Option<PathBuf> = None;
    let mut config_hash = String::new();
    let mut label = String::new();
    let mut output_path = String::new();
    let mut cwd: Option<PathBuf> = None;
    let mut idle_secs = DEFAULT_IDLE_SECS;
    let mut longest = None;
    let mut trim_secs = trim_idle_secs();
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
            "--longest-idle-secs" => longest = val.to_string_lossy().parse().ok(),
            "--trim-secs" => {
                trim_secs = val
                    .to_string_lossy()
                    .parse()
                    .unwrap_or(DEFAULT_TRIM_IDLE_SECS);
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
    let listener = match socket::bind(&sock) {
        Ok(l) => l,
        Err(_) => {
            // Another sibling already bound this socket.
            return Ok(());
        }
    };
    let bound_id = sock_identity(&sock);
    let reg_entry = registry_entry_path(&sock);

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
    let child_pid = child.id();
    let mut child_in = child.stdin.take().ok_or("rattle stdin missing")?;
    let mut child_out = BufReader::new(child.stdout.take().ok_or("rattle stdout missing")?);
    let child_handle = Arc::new(Mutex::new(Some(child)));

    let start_ts = now_secs();
    if let Some(entry) = reg_entry.as_deref() {
        write_registry_entry(
            entry,
            &RegistryRecord {
                pid: std::process::id(),
                child_pid,
                sock: &sock,
                meta: &meta,
                err_path: &err_path,
                label: &label,
                last_used: start_ts,
            },
        );
    }

    let last_activity = Arc::new(AtomicU64::new(start_ts));
    let busy = Arc::new(AtomicBool::new(false));
    let trimmed = Arc::new(AtomicBool::new(false));
    let shutting_down = Arc::new(AtomicBool::new(false));

    let watchdog_activity = Arc::clone(&last_activity);
    let watchdog_busy = Arc::clone(&busy);
    let watchdog_trimmed = Arc::clone(&trimmed);
    let watchdog_stop = Arc::clone(&shutting_down);
    let watchdog_child = Arc::clone(&child_handle);
    let watchdog_sock = sock.clone();
    let watchdog_meta = meta.clone();
    let watchdog_err = err_path.clone();
    let watchdog_reg = reg_entry.clone();
    std::thread::spawn(move || {
        let check_interval = Duration::from_secs(idle_secs.clamp(1, 2));
        let limit = IdleLimit { usual: idle_secs, longest: longest.unwrap_or(idle_secs) };
        let mut memory_checked: Option<Instant> = None;
        while !watchdog_stop.load(Ordering::Relaxed) {
            std::thread::sleep(check_interval);
            if watchdog_stop.load(Ordering::Relaxed) {
                break;
            }
            if watchdog_busy.load(Ordering::Acquire) {
                continue;
            }
            if bound_id.is_some() && sock_identity(&watchdog_sock) != bound_id {
                if !watchdog_busy.load(Ordering::Acquire) && !watchdog_stop.load(Ordering::Relaxed)
                {
                    cleanup_and_kill(
                        &watchdog_child,
                        &watchdog_sock,
                        bound_id,
                        &watchdog_meta,
                        &watchdog_err,
                        watchdog_reg.as_deref(),
                    );
                    std::process::exit(0);
                }
                continue;
            }
            let child_dead = watchdog_child
                .lock()
                .ok()
                .and_then(|mut g| g.as_mut().and_then(|c| c.try_wait().ok().flatten()))
                .is_some();
            if child_dead
                && !watchdog_busy.load(Ordering::Acquire)
                && !watchdog_stop.load(Ordering::Relaxed)
            {
                cleanup_and_kill(
                    &watchdog_child,
                    &watchdog_sock,
                    bound_id,
                    &watchdog_meta,
                    &watchdog_err,
                    watchdog_reg.as_deref(),
                );
                std::process::exit(0);
            }
            let elapsed = now_secs().saturating_sub(watchdog_activity.load(Ordering::Relaxed));
            // Between two checks of the memory it stays.
            let asks = elapsed >= SHORT_IDLE_SECS && memory_checked.is_none_or(|at| at.elapsed().as_secs() >= MEMORY_CHECK_SECS);
            if asks {
                memory_checked = Some(Instant::now());
            }
            if limit.is_reached(elapsed, || asks && danger_rt::check::memory_is_short(), || !asks || danger_rt::check::memory_is_plentiful()) {
                if bound_id.is_some() && sock_identity(&watchdog_sock) == bound_id {
                    if let Ok(mut s) = socket::connect(&watchdog_sock) {
                        let _ = s.set_write_timeout(Some(Duration::from_millis(500)));
                        let _ = s.write_all(b"STOP\n");
                    }
                }
                for _ in 0..20 {
                    if watchdog_stop.load(Ordering::Relaxed) {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(100));
                }
                if !watchdog_stop.load(Ordering::Relaxed) {
                    cleanup_and_kill(
                        &watchdog_child,
                        &watchdog_sock,
                        bound_id,
                        &watchdog_meta,
                        &watchdog_err,
                        watchdog_reg.as_deref(),
                    );
                    std::process::exit(0);
                }
                break;
            }
            if trim_secs > 0
                && elapsed >= trim_secs
                && !watchdog_trimmed.load(Ordering::Relaxed)
                && bound_id.is_some()
                && sock_identity(&watchdog_sock) == bound_id
            {
                if let Ok(mut s) = socket::connect(&watchdog_sock) {
                    let _ = s.set_read_timeout(Some(Duration::from_secs(5)));
                    let _ = s.set_write_timeout(Some(Duration::from_secs(5)));
                    if s.write_all(b"TRIM\n").is_ok() {
                        let mut reply = String::new();
                        let mut r = BufReader::new(s);
                        let _ = r.read_line(&mut reply);
                    }
                }
            }
        }
    });

    let mut initial_round_pending = true;
    let mut supports_trim = true;
    let mut err_offset: u64 = 0;

    for incoming in listener.incoming() {
        let Ok(mut stream) = incoming else {
            break;
        };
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
            let _ = stream.write_all(
                format!(
                    "PONG {} {config_hash} idle {} {child_pid}\n",
                    std::process::id(),
                    last_activity.load(Ordering::Relaxed)
                )
                .as_bytes(),
            );
            continue;
        }
        if req == "STOP" {
            let _ = stream.write_all(b"BYE\n");
            break;
        }
        if req == "TRIM" {
            if !initial_round_pending && supports_trim && !trimmed.load(Ordering::Relaxed) {
                busy.store(true, Ordering::Release);
                if child_in.write_all(b"trim\n").is_err() || child_in.flush().is_err() {
                    busy.store(false, Ordering::Release);
                    let _ = stream.write_all(b"DEAD\n");
                    break;
                }
                let mut status_line = String::new();
                let got = child_out.read_line(&mut status_line);
                if !matches!(got, Ok(n) if n > 0) || !status_line.ends_with('\n') {
                    busy.store(false, Ordering::Release);
                    let _ = stream.write_all(b"DEAD\n");
                    break;
                }
                match status_line.trim() {
                    "trimmed" => {
                        trimmed.store(true, Ordering::Release);
                        let _ = stream.write_all(b"TRIMMED\n");
                    }
                    "ok" | "failed" => {
                        err_offset = err_read.metadata().map(|m| m.len()).unwrap_or(err_offset);
                        supports_trim = false;
                        let _ = stream.write_all(b"UNSUPPORTED\n");
                    }
                    _ => {
                        let _ = stream.write_all(b"SKIPPED\n");
                    }
                }
                busy.store(false, Ordering::Release);
            } else {
                let _ = stream.write_all(b"SKIPPED\n");
            }
            continue;
        }
        if let Some(wanted) = req.strip_prefix("BUILD ") {
            if wanted != config_hash {
                let _ = stream.write_all(b"MISMATCH\n");
                break;
            }
            busy.store(true, Ordering::Release);
            trimmed.store(false, Ordering::Release);
            last_activity.store(now_secs(), Ordering::Relaxed);
            if initial_round_pending {
                initial_round_pending = false;
            } else {
                err_offset = err_read.metadata().map(|m| m.len()).unwrap_or(err_offset);
                if child_in.write_all(b"\n").is_err() || child_in.flush().is_err() {
                    busy.store(false, Ordering::Release);
                    let _ = stream.write_all(b"DEAD\n");
                    break;
                }
            }
            let mut status_line = String::new();
            let got = child_out.read_line(&mut status_line);
            if !matches!(got, Ok(n) if n > 0) || !status_line.ends_with('\n') {
                busy.store(false, Ordering::Release);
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
            let done_ts = now_secs();
            last_activity.store(done_ts, Ordering::Relaxed);
            if let Some(entry) = reg_entry.as_deref() {
                write_registry_entry(
                    entry,
                    &RegistryRecord {
                        pid: std::process::id(),
                        child_pid,
                        sock: &sock,
                        meta: &meta,
                        err_path: &err_path,
                        label: &label,
                        last_used: done_ts,
                    },
                );
            }
            busy.store(false, Ordering::Release);
        }
    }

    shutting_down.store(true, Ordering::Release);
    drop(child_in);
    cleanup_and_kill(
        &child_handle,
        &sock,
        bound_id,
        &meta,
        &err_path,
        reg_entry.as_deref(),
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{filter_rattle_stderr, FileStamp, IdleLimit};

    #[test]
    fn an_idle_daemon_stays_as_long_as_memory_allows() {
        let usual = IdleLimit { usual: 300, longest: 1800 };
        let (short, some, plenty) = ((true, false), (false, false), (false, true));
        let ends = |limit: IdleLimit, idle, (is_short, is_plentiful)| limit.is_reached(idle, || is_short, || is_plentiful);
        assert!(!ends(usual, 119, short));
        assert!(ends(usual, 120, short));
        assert!(!ends(usual, 299, some));
        assert!(ends(usual, 300, some));
        assert!(!ends(usual, 1799, plenty));
        assert!(ends(usual, 1800, plenty));
        let exact = IdleLimit { usual: 5, longest: 5 };
        assert!(!ends(exact, 4, short));
        assert!(ends(exact, 5, plenty));
    }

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

    #[test]
    fn stdlib_key_cache_invalidates_on_nested_edit_and_add() {
        use super::stdlib::stdlib_key;
        use crate::backend::{LocalToolchain, Target};
        let root = std::env::temp_dir().join(format!("danger-stdlib-cache-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let rattle = root.join("rattle-bin");
        let sources = root.join("sources");
        let cache = root.join("cache");
        std::fs::create_dir_all(&cache).unwrap();
        std::fs::write(&rattle, b"fake-rattle").unwrap();
        for name in ["core", "os", "global", "access", "alloc", "heap", "std"] {
            let sub = sources.join("library").join(name).join("src").join("nested");
            std::fs::create_dir_all(&sub).unwrap();
            std::fs::write(sub.join("mod.rt"), b"pub fn f() {}\n").unwrap();
        }
        let tc = LocalToolchain { rattle, sources: sources.clone(), mir_cache: cache };
        let k1 = stdlib_key(&tc, Target::Aarch64, false, crate::cargo::panic::Panics::Abort).unwrap();
        let k2 = stdlib_key(&tc, Target::Aarch64, false, crate::cargo::panic::Panics::Abort).unwrap();
        assert_eq!(k1, k2);
        let k_unwind = stdlib_key(&tc, Target::Aarch64, false, crate::cargo::panic::Panics::UnwindMarked).unwrap();
        let k_unwind_all = stdlib_key(&tc, Target::Aarch64, false, crate::cargo::panic::Panics::UnwindAll).unwrap();
        assert_ne!(k1, k_unwind);
        assert_ne!(k1, k_unwind_all);
        assert_ne!(k_unwind, k_unwind_all);
        let nested_file = sources.join("library/core/src/nested/mod.rt");
        std::fs::write(&nested_file, b"pub fn f() { let _ = 1; }\n").unwrap();
        let k3 = stdlib_key(&tc, Target::Aarch64, false, crate::cargo::panic::Panics::Abort).unwrap();
        assert_ne!(k1, k3);
        std::fs::write(sources.join("library/core/src/nested/extra.rt"), b"pub fn g() {}\n").unwrap();
        let k4 = stdlib_key(&tc, Target::Aarch64, false, crate::cargo::panic::Panics::Abort).unwrap();
        assert_ne!(k3, k4);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn resolve_proof_facts_finds_added_and_replaced_extension() {
        if std::env::var_os("RATTLE_PROOF_FACTS").is_some() {
            return;
        }
        let dir = std::env::temp_dir().join(format!("danger-pfacts-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("sample.rs");
        std::fs::write(&src, "fn main() {}\n").unwrap();
        assert_eq!(super::resolve_proof_facts(Some(&src)), None);

        let replaced = dir.join("sample.pfacts");
        std::fs::write(&replaced, "format 1\n").unwrap();
        let found_replaced = super::resolve_proof_facts(Some(&src)).unwrap();
        assert!(found_replaced.ends_with("sample.pfacts"), "{found_replaced}");

        let added = dir.join("sample.rs.pfacts");
        std::fs::write(&added, "format 1\n").unwrap();
        let found_added = super::resolve_proof_facts(Some(&src)).unwrap();
        assert!(found_added.ends_with("sample.rs.pfacts"), "{found_added}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn ephemeral_paths_get_shorter_idle_timeout() {
        use super::{default_idle_secs_for, DEFAULT_IDLE_SECS, EPHEMERAL_IDLE_SECS};
        use std::path::Path;

        assert_eq!(
            default_idle_secs_for(
                Path::new("/home/u/.cache/danger/daemons/a.sock"),
                Path::new("/home/u/proj/out"),
                Some(Path::new("/home/u/proj")),
                None
            ),
            DEFAULT_IDLE_SECS
        );
        assert_eq!(
            default_idle_secs_for(
                Path::new("/tmp/test/a.sock"),
                Path::new("/home/u/proj/out"),
                None,
                None
            ),
            EPHEMERAL_IDLE_SECS
        );
        assert_eq!(
            default_idle_secs_for(
                Path::new("/home/u/a.sock"),
                Path::new("/var/tmp/out"),
                None,
                None
            ),
            EPHEMERAL_IDLE_SECS
        );
        assert_eq!(
            default_idle_secs_for(
                Path::new("/tmp/test/a.sock"),
                Path::new("/tmp/test/out"),
                None,
                Some("42")
            ),
            42
        );
    }

    #[test]
    fn parse_pong_accepts_legacy_and_extended_replies() {
        let legacy = super::parse_pong("PONG 1234 abcdef\n").unwrap();
        assert_eq!(legacy.pid, "1234");
        assert_eq!(legacy.last_used, None);
        assert_eq!(legacy.child_pid, None);

        let extended = super::parse_pong("PONG 5678 abcdef idle 1700000000 5679\n").unwrap();
        assert_eq!(extended.pid, "5678");
        assert_eq!(extended.last_used, Some(1_700_000_000));
        assert_eq!(extended.child_pid, Some(5679));

        assert!(super::parse_pong("BAD 1 2\n").is_none());
    }

    #[cfg(unix)]
    #[test]
    fn global_registry_lru_evicts_oldest_idle_daemon() {
        use std::io::{BufRead, BufReader, Write};
        use std::os::unix::net::UnixListener;
        use std::sync::{Arc, Mutex};

        let root = std::env::temp_dir().join(format!("dlru-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let reg = root.join("reg");
        std::fs::create_dir_all(&reg).unwrap();

        let spawn_fake = |name: &str, last_used: u64| {
            let sock = root.join(format!("{name}.sock"));
            let listener = UnixListener::bind(&sock).unwrap();
            let stopped = Arc::new(Mutex::new(false));
            let stopped_bg = Arc::clone(&stopped);
            let entry = reg.join(format!("{name}.entry"));
            let meta = root.join(format!("{name}.meta"));
            let err_path = root.join(format!("{name}.err"));
            super::write_registry_entry(
                &entry,
                &super::RegistryRecord {
                    pid: std::process::id(),
                    child_pid: 0,
                    sock: &sock,
                    meta: &meta,
                    err_path: &err_path,
                    label: name,
                    last_used,
                },
            );
            let handle = std::thread::spawn(move || {
                for incoming in listener.incoming() {
                    let Ok(mut stream) = incoming else { break };
                    let mut line = String::new();
                    let _ = BufReader::new(&stream).read_line(&mut line);
                    match line.trim() {
                        "PING" => {
                            let _ = stream.write_all(
                                format!("PONG 1 cfg idle {last_used} 0\n").as_bytes(),
                            );
                        }
                        "STOP" => {
                            *stopped_bg.lock().unwrap() = true;
                            let _ = stream.write_all(b"BYE\n");
                            break;
                        }
                        _ => {}
                    }
                }
            });
            (sock, entry, stopped, handle)
        };

        let (old_sock, old_entry, old_stopped, old_h) = spawn_fake("old", 100);
        let (new_sock, new_entry, new_stopped, new_h) = spawn_fake("new", 200);

        super::evict_excess_daemons_in(&reg, &root.join("incoming.sock"), 2, 0);

        assert!(*old_stopped.lock().unwrap(), "oldest daemon should be evicted");
        assert!(!old_entry.exists(), "evicted registry entry should be removed");
        assert!(!*new_stopped.lock().unwrap(), "newer daemon should stay alive");
        assert!(new_entry.exists(), "newer registry entry should remain");

        if let Ok(mut s) = std::os::unix::net::UnixStream::connect(&new_sock) {
            let _ = s.write_all(b"STOP\n");
        }
        let _ = old_h.join();
        let _ = new_h.join();
        let _ = old_sock;
        let _ = std::fs::remove_dir_all(&root);
    }
}
