//! Extra evidence for explicit `check --prove`. Project files and generated model
//! obligations are different claims, checked in independent private projects.
//! Never accept a process status, a cache marker or a theorem in another
//! project as evidence for a model.

mod lower;
mod report;

use std::cell::Cell;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use crate::ast::Program;
use crate::cargo::json::Json;
use crate::formal::{json_escape, unbounded::Lowered, Finding};
use lower::Generated;

type Files = BTreeMap<PathBuf, Vec<u8>>;

#[derive(Clone, Copy)]
enum Source<'a> {
    Project(&'a Path),
    Generated(&'a Path, &'a Generated),
}

thread_local! {
    /// When true, `#[antt_proof]` and project `.antt` checks require independent rechecking
    /// by `antt-core` (failing closed if `antt-core` is missing or rejects).
    static DUAL_KERNEL: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` with `--dual-kernel` mode enabled or disabled for contract proof checks.
pub(crate) fn with_dual_kernel<R>(enabled: bool, f: impl FnOnce() -> R) -> R {
    let prev = DUAL_KERNEL.with(|cell| cell.replace(enabled));
    let out = f();
    DUAL_KERNEL.with(|cell| cell.set(prev));
    out
}

/// Whether `--dual-kernel` mode is active on the current thread.
pub(crate) fn dual_kernel_enabled() -> bool {
    DUAL_KERNEL.with(Cell::get)
}

/// Deduplicate shared project and identical generated obligation checks only within this
/// invocation. Retain exact bytes for the publication check, including new or removed files.
#[derive(Default)]
pub(super) struct Checks {
    selections: BTreeMap<PathBuf, Option<PathBuf>>,
    projects: BTreeMap<PathBuf, (Project, f64)>,
    generated_ok: BTreeMap<Vec<u8>, f64>,
    checker: Option<Checker>,
    dual_kernel: bool,
}

impl Checks {
    pub(super) fn new(dual_kernel: bool) -> Self {
        Self {
            dual_kernel,
            ..Self::default()
        }
    }

    pub(super) fn dual_kernel_active(&self) -> bool {
        self.dual_kernel
    }

    pub fn analyze(&mut self, module: &str, path: &Path, program: &Program, lowered: &Lowered<'_>) -> Vec<Finding> {
        let mut findings = Vec::new();
        let generated = Generated::new(module, program, lowered, &mut findings);
        let project = match find_project(path) {
            Ok(project) => project,
            Err(e) => {
                findings.push(Finding::error(module, "antt", None, e));
                return findings;
            }
        };
        if let Some(ref dir) = project {
            if let Ok(audit) = audit_project(dir) {
                if audit.clean() {
                    findings.push(Finding::info(
                        module,
                        "antt-audit",
                        None,
                        format!(
                            "AnTT static audit: {} file(s) under {}, 0 axioms, 0 proof holes, 0 unproved markers",
                            audit.files,
                            dir.display()
                        ),
                    ));
                } else {
                    for (file, line) in &audit.axioms {
                        findings.push(Finding::error(
                            module,
                            "antt-audit",
                            Some(*line),
                            format!("AnTT static audit: admitted `axiom` in {}:{}", file.display(), line),
                        ));
                    }
                    for (file, line) in &audit.holes {
                        findings.push(Finding::error(
                            module,
                            "antt-audit",
                            Some(*line),
                            format!("AnTT static audit: `?` proof hole in {}:{}", file.display(), line),
                        ));
                    }
                    for (file, line) in &audit.unproved {
                        findings.push(Finding::error(
                            module,
                            "antt-audit",
                            Some(*line),
                            format!("AnTT static audit: unproved marker in {}:{}", file.display(), line),
                        ));
                    }
                    for (file, line, ch) in &audit.confusables {
                        findings.push(Finding::error(
                            module,
                            "antt-audit",
                            Some(*line),
                            format!(
                                "AnTT static audit: suspicious Unicode confusable/bidi U+{:04X} in {}:{}",
                                *ch as u32,
                                file.display(),
                                line
                            ),
                        ));
                    }
                }
            }
        }
        self.selections.insert(path.to_owned(), project.clone());
        let checker = if let Some(ref c) = self.checker {
            c.clone()
        } else {
            match Checker::find() {
                Ok(Some(c)) => {
                    self.checker = Some(c.clone());
                    c
                }
                Ok(None) if self.dual_kernel => {
                    findings.push(Finding::error(
                        module,
                        "antt",
                        None,
                        "--dual-kernel requested, but AnTT is not installed. Set ANTT, ANTT_CORE, and ANTT_HOME",
                    ));
                    return findings;
                }
                Ok(None) if project.is_none() => {
                    findings.push(Finding::info(
                        module,
                        "antt",
                        None,
                        "skipped AnTT check (no prebuilt checker and library found)",
                    ));
                    return findings;
                }
                Ok(None) => {
                    findings.push(Finding::warn(
                        module,
                        "antt",
                        None,
                        "the project's own proofs are not checked: AnTT is not installed. Set ANTT and ANTT_HOME",
                    ));
                    return findings;
                }
                Err(reason) => {
                    findings.push(Finding::error(module, "antt", None, reason));
                    return findings;
                }
            }
        };

        if let Some(dir) = project {
            match self.check_project(&checker, &dir) {
                Ok((n, secs)) => {
                    let dual = if self.dual_kernel { " + antt-core dual-kernel" } else { "" };
                    findings.push(Finding::pass(
                        module,
                        "antt",
                        None,
                        format!("AnTT kernel{dual} checked {n} project file(s) under {} ({secs:.2}s)", dir.display()),
                    ));
                }
                Err(e) => findings.push(Finding::error(
                    module,
                    "antt",
                    None,
                    format!("AnTT proof failed in {}: {e}", dir.display()),
                )),
            }
        }
        if !generated.lemmas.is_empty() {
            let bytes = generated.source.as_bytes().to_vec();
            if let Some(&secs) = self.generated_ok.get(&bytes) {
                findings.push(Finding::pass(
                    module,
                    "antt",
                    None,
                    format!(
                        "AnTT verified {} initial predicate(s) and {} exhaustive byte update lemma(s) (reused, {secs:.2}s)",
                        generated.initial, generated.steps
                    ),
                ));
            } else {
                let started = Instant::now();
                let files = Files::from([(PathBuf::from("Lib.antt"), bytes.clone())]);
                match checker.run("danger_dg_proofs", &files, Source::Generated(path, &generated), self.dual_kernel) {
                    Ok(()) => {
                        let secs = started.elapsed().as_secs_f64();
                        self.generated_ok.insert(bytes, secs);
                        let dual = if self.dual_kernel { " (+ antt-core dual-kernel)" } else { "" };
                        findings.push(Finding::pass(
                            module,
                            "antt",
                            None,
                            format!(
                                "AnTT verified {} initial predicate(s) and {} exhaustive byte update lemma(s){dual} ({secs:.2}s)",
                                generated.initial, generated.steps
                            ),
                        ));
                    }
                    Err(e) => findings.push(Finding::error(module, "antt", None, format!("AnTT proof failed: {e}"))),
                }
            }
        }
        findings
    }

    fn check_project(&mut self, checker: &Checker, dir: &Path) -> Result<(usize, f64), String> {
        if let Some((checked, secs)) = self.projects.get(dir) {
            return Ok((checked.files.len(), *secs));
        }
        let project = Project::read(dir)?;
        let mut files = project.files.clone();
        if !files.contains_key(Path::new("Lib.antt")) {
            // Support standalone modules. Reject names that could inject
            // extra source into the generated root module.
            let mut root = String::new();
            for path in files.keys().filter(|p| p.components().count() == 1) {
                let name = path.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
                if !identifier(name) {
                    return Err(format!(
                        "unsupported module name {}. Provide a Lib.antt",
                        path.display()
                    ));
                }
                root.push_str(&format!("pub mod {name}\n"));
            }
            if root.is_empty() {
                return Err("expected a Lib.antt or a top-level .antt module".into());
            }
            files.insert(PathBuf::from("Lib.antt"), root.into_bytes());
        }
        let started = Instant::now();
        checker.run(&project.name, &files, Source::Project(dir), self.dual_kernel)?;
        let secs = started.elapsed().as_secs_f64();
        let count = project.files.len();
        self.projects.insert(dir.to_owned(), (project, secs));
        Ok((count, secs))
    }

    pub fn ensure_current(&self) -> Result<(), String> {
        for (dg, dir) in &self.selections {
            if &find_project(dg)? != dir {
                return Err(format!(
                    "--prove: AnTT project for {} changed during checking",
                    dg.display()
                ));
            }
        }
        for (dir, (project, _)) in &self.projects {
            if &Project::read(dir)? != project {
                return Err(format!(
                    "--prove: AnTT sources under {} changed during checking",
                    dir.display()
                ));
            }
        }
        Ok(())
    }
}

fn identifier(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic()) && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// The top of a Cargo package or a repository.
fn boundary(dir: &Path) -> Result<bool, String> {
    for name in ["Cargo.toml", ".git"] {
        if dir.join(name).try_exists().map_err(|e| e.to_string())? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The proofs beside the model, or those of the package or repository that holds it. Any other
/// `proofs/src` on the way up belongs to someone else.
fn find_project(path: &Path) -> Result<Option<PathBuf>, String> {
    let model = std::path::absolute(path).map_err(|e| e.to_string())?;
    let own = model.parent().map(Path::to_owned);
    for parent in model.ancestors().skip(1) {
        let dir = parent.join("proofs/src");
        let tied = own.as_deref() == Some(parent) || boundary(parent)?;
        if !tied {
            continue;
        }
        match fs::symlink_metadata(&dir) {
            Ok(md) if md.is_dir() => return Ok(Some(dir)),
            Ok(_) => return Err(format!("expected a regular AnTT source directory at {}", dir.display())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("cannot inspect {}: {e}", dir.display())),
        }
        if boundary(parent)? {
            break;
        }
    }
    Ok(None)
}

#[derive(PartialEq)]
struct Project {
    name: String,
    manifest: Option<String>,
    files: Files,
}

impl Project {
    fn read(src: &Path) -> Result<Self, String> {
        fn collect(dir: &Path, relative: &Path, files: &mut Files) -> io::Result<()> {
            for entry in fs::read_dir(dir)? {
                let entry = entry?;
                let path = entry.path();
                let relative = relative.join(entry.file_name());
                let kind = entry.file_type()?;
                if kind.is_dir() {
                    collect(&path, &relative, files)?;
                } else if !kind.is_file() {
                    return Err(io::Error::other(format!(
                        "unsupported AnTT project entry {}",
                        path.display()
                    )));
                } else if path.extension().is_some_and(|e| e == "antt") {
                    files.insert(relative, fs::read(path)?);
                }
            }
            Ok(())
        }
        let mut files = Files::new();
        collect(src, Path::new(""), &mut files).map_err(|e| format!("cannot read {}: {e}", src.display()))?;
        // Use the same std, native and nat configuration as proofs/check.sh.
        // Do not silently override custom mounts, trust settings or roots.
        let manifest = src.with_file_name("antt-project.json");
        let body = match fs::symlink_metadata(&manifest) {
            Ok(meta) if meta.is_file() => {
                Some(fs::read_to_string(&manifest).map_err(|e| format!("cannot read {}: {e}", manifest.display()))?)
            }
            Ok(_) => return Err(format!("expected a regular file at {}", manifest.display())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(format!("cannot inspect {}: {e}", manifest.display())),
        };
        let name = if let Some(text) = &body {
            let json = Json::parse(text)?;
            let name = json.get("name").text();
            if !matches!(&json, Json::Object(fields) if fields.len() == 1)
                || !identifier(name)
                || matches!(name, "std" | "native")
            {
                return Err(format!("unsupported AnTT configuration in {}", manifest.display()));
            }
            name.to_owned()
        } else {
            "danger_proofs".to_owned()
        };
        Ok(Self {
            name,
            manifest: body,
            files,
        })
    }
}

#[derive(Clone)]
struct Checker {
    bin: PathBuf,
    home: PathBuf,
    lib: PathBuf,
}

fn antt_jobs() -> usize {
    if let Ok(raw) = env::var("ANTT_JOBS") {
        if let Ok(n) = raw.parse::<usize>() {
            return n.max(1);
        }
    }
    std::thread::available_parallelism().map_or(2, |n| n.get().clamp(2, 16))
}

impl Checker {
    fn find() -> Result<Option<Self>, String> {
        // Never execute a binary discovered by walking up from an input file.
        let home = env::var_os("ANTT_HOME").map(PathBuf::from).unwrap_or_else(|| {
            let danger = env::var_os("DANGER_HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."));
            let bundled = danger.join("lib/danger/toolchain/antt");
            if bundled.is_dir() {
                bundled
            } else {
                danger.join("rattle/antt")
            }
        });
        let bin = if let Some(bin) = env::var_os("ANTT") {
            PathBuf::from(bin)
        } else if let Some(bin) = ["target/release/antt", "target/debug/antt"]
            .map(|p| home.join(p))
            .into_iter()
            .find(|p| p.is_file())
        {
            bin
        } else {
            return Ok(None);
        };
        let lib = home.join("lib");
        if !lib.join("native").is_dir() {
            return Err(format!("missing AnTT library at {}. Set ANTT_HOME", lib.display()));
        }
        Ok(Some(Self {
            bin,
            home,
            lib: lib.canonicalize().map_err(|e| e.to_string())?,
        }))
    }

    /// Resolves the `antt-core` independent kernel checker binary. Fails closed if
    /// `ANTT_CORE` points to a missing path or if no `antt-core` binary can be found.
    fn find_core(&self) -> Result<PathBuf, String> {
        if let Some(core) = env::var_os("ANTT_CORE") {
            let path = PathBuf::from(core);
            if path.is_file() {
                return Ok(path);
            }
            return Err(format!(
                "--dual-kernel: ANTT_CORE points to `{}`, which does not exist or is not a file",
                path.display()
            ));
        }
        let exe_name = if cfg!(windows) { "antt-core.exe" } else { "antt-core" };
        let sibling = self.bin.with_file_name(exe_name);
        if sibling.is_file() {
            return Ok(sibling);
        }
        for rel in [
            format!("target/release/{exe_name}"),
            format!("target/debug/{exe_name}"),
        ] {
            let candidate = self.home.join(rel);
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
        Err(format!(
            "--dual-kernel requested, but `antt-core` was not found beside `{}` or under `{}` (set ANTT_CORE or build `cargo build --release -p antt-core`)",
            self.bin.display(),
            self.home.display()
        ))
    }

    /// Independently rechecks a staged AnTT source directory using `antt-core` (with no elaborator).
    /// Populates a fresh private cache directory via `ANTT_CACHE_DIR=<fresh> antt check <src>`,
    /// then invokes `antt-core --kernel <both|new> --allow-native-ext nat <fresh>`.
    fn recheck_with_antt_core(&self, src: &Path, work_dir: &Path, label: &str) -> Result<(), String> {
        let core_bin = self.find_core()?;
        let cache = work_dir.join("core-cache");
        fs::create_dir_all(&cache)
            .map_err(|e| format!("--dual-kernel: cannot create cache dir for `antt-core`: {e}"))?;
        let jobs = antt_jobs().to_string();
        let emit = danger_rt::lifeline::output(
            Command::new(&self.bin)
                .env("ANTT_CACHE_DIR", &cache)
                .args(["check", "-j", &jobs])
                .arg(src),
        )
        .map_err(|e| format!("--dual-kernel: failed to run AnTT at {}: {e}", self.bin.display()))?;
        if !emit.status.success() {
            let stderr = String::from_utf8_lossy(&emit.stderr);
            let stdout = String::from_utf8_lossy(&emit.stdout);
            let detail = stderr
                .lines()
                .chain(stdout.lines())
                .find(|l| !l.trim().is_empty())
                .unwrap_or("AnTT rejected the proof");
            return Err(format!("--dual-kernel: `antt check` rejected {label}: {detail}"));
        }
        // On Linux, `antt-core --kernel both` checks with both the main (`new`) and proved kernels.
        // On macOS/other platforms, `proved` is Linux-only, so `antt-core --kernel new` rechecks
        // every `.oantt` item from an empty kernel with no elaborator.
        let kernel = if cfg!(target_os = "linux") { "both" } else { "new" };
        let recheck = danger_rt::lifeline::output(
            Command::new(&core_bin)
                .args(["--kernel", kernel, "--allow-native-ext", "nat", "-j", &jobs])
                .arg(&cache),
        )
        .map_err(|e| format!("--dual-kernel: failed to run `antt-core` at {}: {e}", core_bin.display()))?;
        if !recheck.status.success() {
            let stderr = String::from_utf8_lossy(&recheck.stderr);
            let stdout = String::from_utf8_lossy(&recheck.stdout);
            let detail = stderr
                .lines()
                .chain(stdout.lines())
                .find(|l| !l.trim().is_empty())
                .unwrap_or("antt-core rejected the proof");
            return Err(format!("--dual-kernel: `antt-core` rejected {label}: {detail}"));
        }
        Ok(())
    }

    fn run(&self, name: &str, files: &Files, source: Source<'_>, dual_kernel: bool) -> Result<(), String> {
        let dir = Scratch::new().map_err(|e| format!("cannot create AnTT work directory: {e}"))?;
        let src = dir.0.join("src");
        for (relative, bytes) in files {
            let path = src.join(relative);
            fs::create_dir_all(path.parent().unwrap())
                .and_then(|()| fs::write(&path, bytes))
                .map_err(|e| format!("cannot stage {}: {e}", relative.display()))?;
        }
        let lib = json_escape(self.lib.to_str().ok_or("AnTT library path must be UTF-8")?);
        let manifest = format!(
            r#"{{"name":"{name}","mounts":{{"std":"{lib}","native":"{lib}/native"}},"native-extensions":["nat"]}}"#
        );
        fs::write(dir.0.join("antt-project.json"), manifest).map_err(|e| format!("cannot stage AnTT manifest: {e}"))?;
        if let Some(to) = std::env::var_os("DANGER_ANTT_STAGE_DUMP") {
            let _ = std::fs::create_dir_all(&to);
            for (relative, bytes) in files {
                let target = Path::new(&to).join(relative);
                let _ = std::fs::create_dir_all(target.parent().unwrap_or(Path::new(".")));
                let _ = fs::write(&target, bytes);
            }
        }
        let jobs = antt_jobs().to_string();
        let output = danger_rt::lifeline::output(Command::new(&self.bin).args(["report", "--declared", "--no-cache", "-j", &jobs]).arg(&src))
            .map_err(|e| format!("failed to run AnTT at {}: {e}", self.bin.display()))?;
        report::check(output, &dir.0, name, files, source)?;
        if dual_kernel {
            self.recheck_with_antt_core(&src, &dir.0, name)?;
        }
        Ok(())
    }

    fn check_contract_file(&self, file_path: &Path, text: &str, dual_kernel: bool) -> Result<(), String> {
        let dir = Scratch::new().map_err(|e| format!("cannot create AnTT work directory: {e}"))?;
        let src = dir.0.join("src");
        let (project_name, target_file) = if let Some(parent) = file_path.parent() {
            let has_project = parent.join("Lib.antt").is_file()
                || parent
                    .parent()
                    .is_some_and(|p| p.join("antt-project.json").is_file());
            if has_project {
                let project = Project::read(parent)?;
                for (relative, bytes) in &project.files {
                    let dst = src.join(relative);
                    fs::create_dir_all(dst.parent().unwrap())
                        .and_then(|()| fs::write(&dst, bytes))
                        .map_err(|e| format!("cannot stage {}: {e}", relative.display()))?;
                }
                let fname = file_path
                    .file_name()
                    .ok_or_else(|| format!("invalid AnTT file path {}", file_path.display()))?;
                (project.name, src.join(fname))
            } else {
                let stem = file_path
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .filter(|s| identifier(s))
                    .unwrap_or("ContractProof");
                let mod_file = src.join(format!("{stem}.antt"));
                fs::create_dir_all(&src)
                    .and_then(|()| fs::write(&mod_file, text))
                    .and_then(|()| fs::write(src.join("Lib.antt"), format!("pub mod {stem}\n")))
                    .map_err(|e| format!("cannot stage {}: {e}", file_path.display()))?;
                ("danger_contract_proof".to_owned(), mod_file)
            }
        } else {
            let mod_file = src.join("ContractProof.antt");
            fs::create_dir_all(&src)
                .and_then(|()| fs::write(&mod_file, text))
                .and_then(|()| fs::write(src.join("Lib.antt"), "pub mod ContractProof\n"))
                .map_err(|e| format!("cannot stage {}: {e}", file_path.display()))?;
            ("danger_contract_proof".to_owned(), mod_file)
        };
        let lib = json_escape(self.lib.to_str().ok_or("AnTT library path must be UTF-8")?);
        let manifest = format!(
            r#"{{"name":"{project_name}","mounts":{{"std":"{lib}","native":"{lib}/native"}},"native-extensions":["nat"]}}"#
        );
        fs::write(dir.0.join("antt-project.json"), manifest)
            .map_err(|e| format!("cannot stage AnTT manifest: {e}"))?;
        let jobs = antt_jobs().to_string();
        let output = danger_rt::lifeline::output(
            Command::new(&self.bin)
                .args(["check", "--no-cache", "-j", &jobs])
                .arg(&target_file),
        )
        .map_err(|e| format!("failed to run AnTT at {}: {e}", self.bin.display()))?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            let stdout = String::from_utf8_lossy(&output.stdout);
            let detail = stderr
                .lines()
                .chain(stdout.lines())
                .find(|l| !l.trim().is_empty())
                .unwrap_or("AnTT rejected the proof");
            return Err(format!("`antt check --no-cache` rejected {}: {detail}", file_path.display()));
        }
        if dual_kernel {
            self.recheck_with_antt_core(&src, &dir.0, &file_path.display().to_string())?;
        }
        Ok(())
    }
}

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let base = env::temp_dir().canonicalize()?;
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("danger-antt-{}-{id}", std::process::id()));
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Static zero-trust audit of `.antt` project files for admitted axioms, `?` proof holes,
/// `unproved` markers (adapted from `apenugon/maraca`, Apache-2.0), and Trojan-Source BiDi /
/// Unicode operator-and-identifier homoglyphs (adapted from `guizo-lang/guizo`, Apache-2.0,
/// and `Krshs90/rattle-guard`, MIT).
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct StaticAudit {
    pub files: usize,
    pub axioms: Vec<(PathBuf, u32)>,
    pub holes: Vec<(PathBuf, u32)>,
    pub unproved: Vec<(PathBuf, u32)>,
    pub confusables: Vec<(PathBuf, u32, char)>,
}

impl StaticAudit {
    pub(crate) fn clean(&self) -> bool {
        self.axioms.is_empty()
            && self.holes.is_empty()
            && self.unproved.is_empty()
            && self.confusables.is_empty()
    }
}

fn is_suspicious_confusable(c: char) -> bool {
    matches!(
        c,
        // Trojan-Source BiDi overrides, isolates, and invisible formatting controls
        '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
            | '\u{200E}'
            | '\u{200F}'
            | '\u{061C}'
            | '\u{200B}'..='\u{200D}'
            | '\u{2060}'
            // Fullwidth & non-ASCII operator homoglyphs (e.g. fullwidth `+` U+FF0B)
            | '\u{FF01}'..='\u{FF5E}'
            | '\u{2795}'
            | '\u{2796}'
            // Cyrillic lookalikes for Latin ASCII letters (a, c, e, i, j, o, p, s, x, y, etc.)
            | '\u{0410}'..='\u{044F}'
            | '\u{0456}'
            | '\u{0458}'
            | '\u{0455}'
    )
}

fn audit_project(dir: &Path) -> Result<StaticAudit, String> {
    let project = Project::read(dir)?;
    let mut audit = StaticAudit::default();
    for (rel, bytes) in &project.files {
        audit.files += 1;
        if let Ok(text) = std::str::from_utf8(bytes) {
            audit_antt_text(rel, text, &mut audit);
        }
    }
    Ok(audit)
}

fn has_word(text: &str, word: &str) -> bool {
    let bytes = text.as_bytes();
    let wlen = word.len();
    let mut start = 0;
    while let Some(pos) = text[start..].find(word) {
        let abs = start + pos;
        let before_ok = abs == 0 || !(bytes[abs - 1].is_ascii_alphanumeric() || bytes[abs - 1] == b'_');
        let after = abs + wlen;
        let after_ok = after >= bytes.len() || !(bytes[after].is_ascii_alphanumeric() || bytes[after] == b'_');
        if before_ok && after_ok {
            return true;
        }
        start = abs + wlen;
    }
    false
}

fn is_hole_line(stripped: &str) -> bool {
    for (i, c) in stripped.char_indices() {
        if c != '?' {
            continue;
        }
        let before_ok = stripped[..i]
            .chars()
            .next_back()
            .is_none_or(|c| c.is_whitespace() || matches!(c, '(' | '[' | '{' | ',' | ';' | '='));
        let after_ok = stripped[i + c.len_utf8()..]
            .chars()
            .next()
            .is_none_or(|c| c.is_whitespace() || matches!(c, ')' | ']' | '}' | ',' | ';'));
        if before_ok && after_ok {
            return true;
        }
    }
    false
}

pub(crate) fn audit_antt_text(rel: &Path, text: &str, out: &mut StaticAudit) {
    let mut block_depth = 0usize;
    for (idx, raw) in text.lines().enumerate() {
        let line_no = (idx + 1) as u32;
        let mut stripped = String::with_capacity(raw.len());
        let mut chars = raw.chars().peekable();
        let mut in_string = false;
        while let Some(c) = chars.next() {
            if block_depth == 0 && in_string {
                if c == '\\' {
                    let _ = chars.next();
                } else if c == '"' {
                    in_string = false;
                    stripped.push(' ');
                }
                continue;
            }
            if block_depth == 0 && c == '"' {
                in_string = true;
                stripped.push(' ');
                continue;
            }
            if block_depth == 0 && c == '-' && chars.peek() == Some(&'-') {
                break;
            }
            if c == '{' && chars.peek() == Some(&'-') {
                block_depth += 1;
                chars.next();
                continue;
            }
            if block_depth > 0 && c == '-' && chars.peek() == Some(&'}') {
                block_depth -= 1;
                chars.next();
                continue;
            }
            if block_depth == 0 {
                stripped.push(c);
            }
        }
        if has_word(&stripped, "axiom") {
            out.axioms.push((rel.to_path_buf(), line_no));
        }
        if is_hole_line(&stripped) {
            out.holes.push((rel.to_path_buf(), line_no));
        }
        if has_word(&stripped, "unproved") || stripped.contains("proved = False") {
            out.unproved.push((rel.to_path_buf(), line_no));
        }
        if let Some(ch) = raw.chars().find(|&c| is_suspicious_confusable(c)) {
            out.confusables.push((rel.to_path_buf(), line_no, ch));
        }
    }
}

/// Outcome of verifying a `#[antt_proof("path/to/File.antt::theorem_name")]` fallback proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ProofBridgeResult {
    /// Static zero-axiom/zero-hole/zero-`unproved` audit passed, `theorem` is declared in the
    /// `.antt` file, and (when `antt` is installed) `antt check --no-cache` accepted the file.
    Verified {
        kernel_checked: bool,
        file: PathBuf,
        theorem: String,
    },
    /// Rejected due to missing file, static audit failure (`axiom`, `?` hole, `unproved`),
    /// missing theorem declaration, or AnTT kernel rejection.
    Rejected {
        reason: String,
    },
}

/// Returns `true` if `theorem` is declared as a named item in AnTT source `text`
/// (ignoring `-- ...` line comments, `{- ... -}` block comments, and string literals).
pub(crate) fn has_theorem_declaration(text: &str, theorem: &str) -> bool {
    let mut block_depth = 0usize;
    for raw in text.lines() {
        let mut stripped = String::with_capacity(raw.len());
        let mut chars = raw.chars().peekable();
        let mut in_string = false;
        while let Some(c) = chars.next() {
            if block_depth == 0 && in_string {
                if c == '\\' {
                    let _ = chars.next();
                } else if c == '"' {
                    in_string = false;
                    stripped.push(' ');
                }
                continue;
            }
            if block_depth == 0 && c == '"' {
                in_string = true;
                stripped.push(' ');
                continue;
            }
            if block_depth == 0 && c == '-' && chars.peek() == Some(&'-') {
                break;
            }
            if c == '{' && chars.peek() == Some(&'-') {
                block_depth += 1;
                chars.next();
                continue;
            }
            if block_depth > 0 && c == '-' && chars.peek() == Some(&'}') {
                block_depth -= 1;
                chars.next();
                continue;
            }
            if block_depth == 0 {
                stripped.push(c);
            }
        }
        let mut rest = stripped.trim_start();
        // Strip leading modifiers (`pub`, `abbrev`, `unfoldable`, `record`, `data`).
        loop {
            let mut advanced = false;
            for kw in ["pub", "abbrev", "unfoldable", "record", "data"] {
                if let Some(after) = rest.strip_prefix(kw) {
                    if after.is_empty() || after.starts_with(char::is_whitespace) {
                        rest = after.trim_start();
                        advanced = true;
                    }
                }
            }
            if !advanced {
                break;
            }
        }
        if let Some(after) = rest.strip_prefix(theorem) {
            let after_trim = after.trim_start();
            // Must be a whole identifier followed by `:` (type signature) or parameter binders + `:`.
            let boundary_ok = after.is_empty()
                || after.starts_with(char::is_whitespace)
                || after.starts_with(':');
            if boundary_ok && (after_trim.starts_with(':') || after_trim.contains(':')) {
                return true;
            }
        }
    }
    false
}

/// Verifies a `#[antt_proof("path/to/File.antt::theorem_name")]` fallback proof for a contracted
/// function whose body cannot be lowered to SMT:
/// 1. Resolves `rel_path` relative to `source_path` (when relative).
/// 2. Runs the static zero-axiom / zero-hole / zero-`unproved` audit (`audit_antt_text`).
/// 3. Verifies `theorem` is declared in that `.antt` file.
/// 4. When `antt` is available, runs `antt check --no-cache` on the file.
/// 5. When `--dual-kernel` is enabled, independently rechecks via `antt-core` (failing closed if
///    `antt` or `antt-core` is missing or rejects).
pub(crate) fn verify_contract_proof(
    source_path: &Path,
    rel_path: &str,
    theorem: &str,
) -> ProofBridgeResult {
    verify_contract_proof_with_dual_kernel(source_path, rel_path, theorem, dual_kernel_enabled())
}

pub(crate) fn verify_contract_proof_with_dual_kernel(
    source_path: &Path,
    rel_path: &str,
    theorem: &str,
    dual_kernel: bool,
) -> ProofBridgeResult {
    let candidate = Path::new(rel_path);
    let file_path = if candidate.is_absolute() {
        candidate.to_path_buf()
    } else {
        let base = source_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        base.join(candidate)
    };
    let text = match fs::read_to_string(&file_path) {
        Ok(t) => t,
        Err(e) => {
            return ProofBridgeResult::Rejected {
                reason: format!("cannot read AnTT proof file `{}`: {e}", file_path.display()),
            };
        }
    };

    // 1. Static zero-axiom / zero-hole / zero-`unproved` audit.
    let mut audit = StaticAudit::default();
    audit_antt_text(&file_path, &text, &mut audit);
    if !audit.clean() {
        let mut issues = Vec::new();
        if let Some((_, line)) = audit.axioms.first() {
            issues.push(format!("admitted `axiom` at line {line}"));
        }
        if let Some((_, line)) = audit.holes.first() {
            issues.push(format!("`?` proof hole at line {line}"));
        }
        if let Some((_, line)) = audit.unproved.first() {
            issues.push(format!("`unproved` marker at line {line}"));
        }
        if let Some((_, line, ch)) = audit.confusables.first() {
            issues.push(format!(
                "suspicious Unicode confusable/bidi U+{:04X} at line {line}",
                *ch as u32
            ));
        }
        return ProofBridgeResult::Rejected {
            reason: format!(
                "AnTT static audit failed for `{}`: {}",
                file_path.display(),
                issues.join("; ")
            ),
        };
    }

    // 2. Verify the named theorem is declared in the `.antt` file.
    if !has_theorem_declaration(&text, theorem) {
        return ProofBridgeResult::Rejected {
            reason: format!(
                "theorem `{theorem}` is not declared in `{}`",
                file_path.display()
            ),
        };
    }

    // 3. When AnTT is available, kernel-check with `antt check --no-cache` (and `antt-core` when `--dual-kernel`).
    match Checker::find() {
        Ok(Some(checker)) => match checker.check_contract_file(&file_path, &text, dual_kernel) {
            Ok(()) => ProofBridgeResult::Verified {
                kernel_checked: true,
                file: file_path,
                theorem: theorem.to_owned(),
            },
            Err(reason) => ProofBridgeResult::Rejected { reason },
        },
        Ok(None) if dual_kernel => ProofBridgeResult::Rejected {
            reason: "--dual-kernel requested, but AnTT is not installed. Set ANTT, ANTT_CORE, and ANTT_HOME".into(),
        },
        Ok(None) => ProofBridgeResult::Verified {
            kernel_checked: false,
            file: file_path,
            theorem: theorem.to_owned(),
        },
        Err(reason) => ProofBridgeResult::Rejected { reason },
    }
}

/// Independently rechecks any project `.antt` files beside `model_path` with `antt` + `antt-core`.
/// Returns `Ok(Some(summary))` if a project was found and passed both checkers, `Ok(None)` if no
/// `proofs/src` project exists beside `model_path`, or `Err(reason)` (failing closed) if static
/// audit, `antt`, or `antt-core` fails or is missing.
pub(crate) fn recheck_project_dual_kernel(model_path: &Path) -> Result<Option<String>, String> {
    let Some(dir) = find_project(model_path)? else {
        return Ok(None);
    };
    let audit = audit_project(&dir)?;
    if !audit.clean() {
        return Err(format!(
            "--dual-kernel: AnTT static audit failed under {} ({} axiom(s), {} hole(s), {} unproved, {} confusable(s))",
            dir.display(),
            audit.axioms.len(),
            audit.holes.len(),
            audit.unproved.len(),
            audit.confusables.len(),
        ));
    }
    let checker = Checker::find()?.ok_or_else(|| {
        "--dual-kernel requested, but AnTT is not installed. Set ANTT, ANTT_CORE, and ANTT_HOME".to_owned()
    })?;
    let mut checks = Checks::new(true);
    let (n, secs) = checks.check_project(&checker, &dir)?;
    Ok(Some(format!(
        "AnTT + antt-core dual-kernel checked {n} project file(s) under {} ({secs:.2}s)",
        dir.display()
    )))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn static_audit_handles_utf8_and_string_literals() {
        let mut audit = StaticAudit::default();
        let src = "\
pub msg : String = \" {- not a block comment; axiom ? unproved \"
-- UTF-8 symbols must stay intact
pub thm : ∀ x → x ≡ x = ?
axiom sneaking_after_string : Bool
";
        audit_antt_text(Path::new("Utf8.antt"), src, &mut audit);
        assert_eq!(audit.holes, vec![(PathBuf::from("Utf8.antt"), 3)]);
        assert_eq!(audit.axioms, vec![(PathBuf::from("Utf8.antt"), 4)]);
        assert!(audit.unproved.is_empty());
    }

    #[test]
    fn static_audit_detects_axioms_holes_and_unproved_ignoring_comments() {
        let mut audit = StaticAudit::default();
        let src = "\
-- axiom in a comment should be ignored
{- ? and unproved in a block comment -}
pub axioms_count : Nat = 0
axiom bad_assumption : Bool
pub thm : Bool = ?
-- proved = False in comment
unproved
";
        audit_antt_text(Path::new("Test.antt"), src, &mut audit);
        assert_eq!(audit.axioms, vec![(PathBuf::from("Test.antt"), 4)]);
        assert_eq!(audit.holes, vec![(PathBuf::from("Test.antt"), 5)]);
        assert_eq!(audit.unproved, vec![(PathBuf::from("Test.antt"), 7)]);
        assert!(!audit.clean());

        let mut clean = StaticAudit::default();
        audit_antt_text(Path::new("Clean.antt"), "pub ok : Bool = true\n", &mut clean);
        assert!(clean.clean());
    }

    #[test]
    fn static_audit_detects_unicode_homoglyphs_and_bidi() {
        let mut audit = StaticAudit::default();
        // Fullwidth `+` (U+FF0B), BiDi RLO (U+202E), and Cyrillic `а` (U+0430)
        let src = "pub f : Nat = 2 \u{FF0B} 3\npub g : Bool = true -- \u{202E}\npub \u{0430} : Nat = 1\n";
        audit_antt_text(Path::new("Homoglyph.antt"), src, &mut audit);
        assert_eq!(audit.confusables.len(), 3);
        assert_eq!(audit.confusables[0], (PathBuf::from("Homoglyph.antt"), 1, '\u{FF0B}'));
        assert_eq!(audit.confusables[1], (PathBuf::from("Homoglyph.antt"), 2, '\u{202E}'));
        assert_eq!(audit.confusables[2], (PathBuf::from("Homoglyph.antt"), 3, '\u{0430}'));
        assert!(!audit.clean());
    }

    #[cfg(unix)]
    #[test]
    fn dual_kernel_passes_and_fails_closed_on_missing_or_rejecting_antt_core() {
        use std::os::unix::fs::PermissionsExt;
        use std::sync::Mutex;

        // Serialize env-var mutations across tests in this module.
        static ENV_LOCK: Mutex<()> = Mutex::new(());
        let _guard = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());

        let scratch = Scratch::new().expect("create scratch dir");
        let home = scratch.0.join("antt-home");
        fs::create_dir_all(home.join("lib/native")).expect("create fake antt lib");

        // Fake `antt` binary: accepts `check`, writes a marker `.oantt` into ANTT_CACHE_DIR when set.
        let fake_antt = scratch.0.join("fake-antt");
        fs::write(
            &fake_antt,
            "#!/bin/sh\nif [ -n \"$ANTT_CACHE_DIR\" ]; then\n  touch \"$ANTT_CACHE_DIR/ok.oantt\"\nfi\nexit 0\n",
        )
        .expect("write fake-antt");
        fs::set_permissions(&fake_antt, fs::Permissions::from_mode(0o755)).expect("chmod fake-antt");

        // Fake `antt-core` binary that accepts.
        let fake_core_ok = scratch.0.join("fake-antt-core-ok");
        fs::write(&fake_core_ok, "#!/bin/sh\necho 'passed'\nexit 0\n").expect("write fake-core-ok");
        fs::set_permissions(&fake_core_ok, fs::Permissions::from_mode(0o755)).expect("chmod ok");

        // Fake `antt-core` binary that rejects even though `antt` accepted.
        let fake_core_reject = scratch.0.join("fake-antt-core-reject");
        fs::write(
            &fake_core_reject,
            "#!/bin/sh\necho 'kernel mismatch: refused item' >&2\nexit 1\n",
        )
        .expect("write fake-core-reject");
        fs::set_permissions(&fake_core_reject, fs::Permissions::from_mode(0o755)).expect("chmod reject");

        let proof_file = scratch.0.join("Safe.antt");
        fs::write(&proof_file, "pub ok_thm : Bool\nok_thm = true\n").expect("write proof");
        let rs_file = scratch.0.join("mod.rs");
        fs::write(&rs_file, "").expect("write rs");

        let prev_home = env::var_os("ANTT_HOME");
        let prev_antt = env::var_os("ANTT");
        let prev_core = env::var_os("ANTT_CORE");

        let restore = |k: &str, v: Option<std::ffi::OsString>| unsafe {
            match v {
                Some(val) => env::set_var(k, val),
                None => env::remove_var(k),
            }
        };

        // 1. Pass: both `antt` and `antt-core` accept.
        unsafe {
            env::set_var("ANTT_HOME", &home);
            env::set_var("ANTT", &fake_antt);
            env::set_var("ANTT_CORE", &fake_core_ok);
        }
        let pass = verify_contract_proof_with_dual_kernel(&rs_file, "Safe.antt", "ok_thm", true);
        assert!(
            matches!(pass, ProofBridgeResult::Verified { kernel_checked: true, .. }),
            "expected dual-kernel pass, got {pass:?}"
        );

        // 2. Fail-closed: `antt` passes, but `antt-core` rejects.
        unsafe {
            env::set_var("ANTT_CORE", &fake_core_reject);
        }
        let rej = verify_contract_proof_with_dual_kernel(&rs_file, "Safe.antt", "ok_thm", true);
        match rej {
            ProofBridgeResult::Rejected { reason } => {
                assert!(
                    reason.contains("antt-core") && reason.contains("kernel mismatch"),
                    "unexpected rejection reason: {reason}"
                );
            }
            other => panic!("expected fail-closed rejection when antt-core rejects, got {other:?}"),
        }

        // 3. Fail-closed: `ANTT_CORE` points to a missing binary.
        let missing_core = scratch.0.join("does-not-exist-antt-core");
        unsafe {
            env::set_var("ANTT_CORE", &missing_core);
        }
        let missing = verify_contract_proof_with_dual_kernel(&rs_file, "Safe.antt", "ok_thm", true);
        match missing {
            ProofBridgeResult::Rejected { reason } => {
                assert!(
                    reason.contains("ANTT_CORE") && reason.contains("--dual-kernel"),
                    "unexpected missing-core reason: {reason}"
                );
            }
            other => panic!("expected fail-closed rejection when ANTT_CORE is missing, got {other:?}"),
        }

        // 4. Fail-closed: `ANTT` itself is missing when `--dual-kernel` is requested.
        unsafe {
            env::remove_var("ANTT");
            env::remove_var("ANTT_CORE");
        }
        let no_antt = verify_contract_proof_with_dual_kernel(&rs_file, "Safe.antt", "ok_thm", true);
        match no_antt {
            ProofBridgeResult::Rejected { reason } => {
                assert!(
                    reason.contains("--dual-kernel") && reason.contains("AnTT is not installed"),
                    "unexpected no-antt reason: {reason}"
                );
            }
            other => panic!("expected fail-closed rejection when AnTT is absent, got {other:?}"),
        }

        restore("ANTT_HOME", prev_home);
        restore("ANTT", prev_antt);
        restore("ANTT_CORE", prev_core);
    }
}
