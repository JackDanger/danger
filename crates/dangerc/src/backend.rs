mod batch;
pub(crate) use batch::Results as CheckResults;
mod host;
mod locations;
mod remote;
pub(super) use remote::RemoteBuild;
pub(crate) use host::{BuildHost, Capture, LocalToolchain};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

pub(super) const LIBRARY_SCRIPT: &str = include_str!("../../../scripts/rattle-library.sh");
pub(super) const IMAGE_SCRIPT: &str = include_str!("../../../scripts/link-image.sh");
const BUILD_SCRIPT: &str = include_str!("../../../scripts/rattle-build.sh");
const VERDICT_SCRIPT: &str = include_str!("../../../scripts/rattle-verdict.sh");
const END_OF_TEXT: &str = "__DANGER_END_OF_TEXT__";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Backend {
    Rustc,
    Go,
    Rattle,
    RattleO3,
    Llvm,
}

impl Backend {
    pub fn parse(name: &str) -> Result<Backend, String> {
        match name {
            "rustc" => Ok(Backend::Rustc),
            "go" => Ok(Backend::Go),
            "native" | "fast" | "rattle" => Ok(Backend::Rattle),
            "native-o3" | "rattle-o3" => Ok(Backend::RattleO3),
            "llvm" => Ok(Backend::Llvm),
            other => Err(format!(
                "no codegen back end {other}: use native, native-o3, llvm, rustc or go (legacy aliases: rattle, rattle-o3)"
            )),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Backend::Rustc => "rustc",
            Backend::Go => "go",
            Backend::Rattle => "rattle",
            Backend::RattleO3 => "rattle-o3",
            Backend::Llvm => "llvm",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Explorer {
    Prototype,
    Mir,
}

impl Explorer {
    pub fn parse(name: &str) -> Result<Explorer, String> {
        match name {
            "local" | "prototype" => Ok(Explorer::Prototype),
            "mir" => Ok(Explorer::Mir),
            other => Err(format!("no explorer {other}: use local (prototype) or mir")),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    X86_64,
    Aarch64,
    /// Through LLVM only, and without a verdict.
    Riscv64,
}

impl Target {
    pub fn parse(name: &str) -> Result<Target, String> {
        match name {
            "x86_64" | "x86-64" => Ok(Target::X86_64),
            "aarch64" | "arm64" => Ok(Target::Aarch64),
            "riscv64" => Ok(Target::Riscv64),
            other if other.contains('-') => {
                let hint = if other.starts_with("aarch64-") || other.starts_with("arm64-") {
                    " (for this architecture, pass `--target aarch64`)"
                } else if other.starts_with("x86_64-") || other.starts_with("x86-64-") {
                    " (for this architecture, pass `--target x86_64`)"
                } else if other.starts_with("riscv64-") {
                    " (for this architecture, pass `--target riscv64`)"
                } else {
                    ""
                };
                Err(format!(
                    "no target {other}: `--target` takes an architecture name (`x86_64`, `aarch64`, or `riscv64`), not a target triple{hint}"
                ))
            }
            other => Err(format!("no target {other}: use x86_64, aarch64 or riscv64")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Target::X86_64 => "x86_64",
            Target::Aarch64 => "aarch64",
            Target::Riscv64 => "riscv64",
        }
    }

    /// What the name of a kept executable ends with.
    pub fn suffix(self) -> &'static str {
        match self {
            Target::X86_64 => "",
            Target::Aarch64 => "-aarch64",
            Target::Riscv64 => "-riscv64",
        }
    }

    pub fn host() -> Target {
        if std::env::consts::ARCH == "aarch64" {
            Target::Aarch64
        } else {
            Target::X86_64
        }
    }
}

/// The memory-model machine whose runs a build's verdict covers.
///
/// `AcquireRelease` is Rattle's default machine: every atomic read acquires and
/// every atomic write releases. `Weak` adds a relaxed mode where core's relaxed
/// stores lower to LLVM `monotonic` (plain `str` on AArch64) while reads keep
/// `acquire` (`ldar` / `ldapr`) so load buffering remains forbidden.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Machine {
    #[default]
    AcquireRelease,
    Weak,
}

impl Machine {
    pub fn parse(word: &str) -> Result<Self, String> {
        match word {
            "acquire-release" | "acq-rel" => Ok(Self::AcquireRelease),
            "weak" => Ok(Self::Weak),
            other => Err(format!("unknown machine `{other}` (expected acquire-release or weak)")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::AcquireRelease => "acquire-release",
            Self::Weak => "weak",
        }
    }

    #[cfg(test)]
    pub fn provenance_tag(self) -> &'static str {
        match self {
            Self::AcquireRelease => "machine=acquire-release",
            Self::Weak => "machine=weak",
        }
    }

    pub fn cache_suffix(self) -> &'static str {
        match self {
            Self::AcquireRelease => "",
            Self::Weak => "-weak",
        }
    }
}

/// One native build of a single-file program (or a Rattle crate directory with sibling modules and proofs/).
#[derive(Clone, Copy)]
pub struct Build<'a> {
    pub source: &'a Path,
    /// Optional crate directory holding sibling `.rt`/`.rs`/`.dg` modules and optional `proofs/`/`specs/`.
    pub project_root: Option<&'a Path>,
    pub crate_name: &'a str,
    pub variants: &'a [String],
    pub backend: Backend,
    pub target: Target,
    /// Integer overflow wraps instead of panicking, as in Rust's release builds.
    pub release: bool,
    /// Leaves the optimizer out, for a program that is wanted at once. Only rustc's back end reads it.
    pub draft: bool,
    /// What to call for rustc.
    pub rustc: &'a Path,
    /// The processor the code may assume, or the back end's default.
    pub target_cpu: Option<&'a str>,
    /// Rattle proves the program safe before the build, and a failed proof fails it.
    pub verdict: bool,
    /// Memory-model machine for LLVM lowering and verdict provenance (`acquire-release` or `weak`).
    pub machine: Machine,
    /// Freshly SMT-proved contract facts generated by `danger build --release` for THIS exact
    /// source file, to be cryptographically bound to `format 2` `mir_sha256` digests inside
    /// `rattle-build.sh`. Never populated from untrusted external sibling `.pfacts` files.
    pub auto_proof_facts: Option<&'a str>,
    pub output: &'a Path,
}

/// Default target architecture when `--target` is not passed.
/// Local Rattle and LLVM builds default to the host architecture (e.g. AArch64
/// on Apple Silicon or AArch64 Linux), while remote builds via
/// `DANGER_BUILD_HOST` keep defaulting to x86-64.
pub fn default_target(backend: Backend) -> Target {
    match backend {
        Backend::Rustc | Backend::Go => Target::host(),
        Backend::Rattle | Backend::RattleO3 | Backend::Llvm if BuildHost::is_local() => {
            Target::host()
        }
        Backend::Rattle | Backend::RattleO3 | Backend::Llvm => Target::X86_64,
    }
}

/// A release build for x86-64 with a Rattle or LLVM back end, whose executable is compiled from the
/// MIR that the verdict proved, carries a verdict unless `--unproved` says otherwise.
pub fn verdict_by_default(backend: Backend, target: Target, release: bool) -> bool {
    release && target == Target::X86_64 && !matches!(backend, Backend::Rustc | Backend::Go)
}

/// Why a fast build ran on rustc rather than the rattle dev backend, said once on stderr when it
/// happens: without a toolchain the backend is unreachable, and a standalone `.dg` file's fast
/// build compiles Rust directly unless `--backend rattle` asks for the daemon lane. `danger
/// doctor --backend rattle` says which of the two holds and what the toolchain reaches.
pub fn fast_rustc_notice(has_toolchain: bool) -> String {
    let reason = match has_toolchain {
        true => "a standalone file's fast build compiles Rust directly; `--backend rattle` takes the Rattle daemon",
        false => "no local Rattle toolchain; `danger toolchain install` installs one",
    };
    format!("fast: the Rattle dev backend is not used ({reason}) — used rustc; run danger doctor for setup")
}

/// Whether the back end can build for the target, with a verdict if one is asked for.
pub fn supports(backend: Backend, target: Target, verdict: bool) -> Result<(), String> {
    if target == Target::Riscv64 {
        if matches!(backend, Backend::Rattle | Backend::RattleO3) {
            return Err(format!("the {} back end does not build for riscv64; use --backend llvm", backend.name()));
        }
        if verdict && backend == Backend::Llvm {
            return Err("a riscv64 build has no --verdict yet; pass --unproved, or build for x86_64 or aarch64".to_string());
        }
    }
    Ok(())
}

impl Build<'_> {
    #[cfg(test)]
    pub fn run(&self) -> Result<(), String> {
        self.compile("2021", &[], false)
    }

    pub(crate) fn validate(&self) -> Result<(), String> {
        self.validate_for(false)
    }

    pub(crate) fn validate_for(&self, library: bool) -> Result<(), String> {
        supports(self.backend, self.target, self.verdict)?;
        if self.backend == Backend::Rustc && self.target != Target::host() {
            return Err(format!(
                "the rustc back end builds for this machine only; for {} use --backend llvm --target {}",
                self.target.name(),
                self.target.name()
            ));
        }
        if self.verdict && self.backend == Backend::Rustc {
            return Err("rustc gives no verdict: a verdict's executable is compiled from the MIR it proved, so --verdict needs rattle, rattle-o3 or llvm".to_string());
        }
        if self.machine == Machine::Weak && self.backend != Backend::Llvm {
            return Err(format!(
                "--machine weak requires --backend llvm (not {})",
                self.backend.name()
            ));
        }
        if self.backend == Backend::Rustc && self.source.extension().is_some_and(|e| e == "rt") {
            return Err("rustc cannot compile Rattle (.rt) programs; use --backend rattle, --backend rattle-o3, or --backend llvm".to_string());
        }
        if self.backend != Backend::Rustc && self.unwinds() {
            crate::cargo::panic::refuse(
                self.backend,
                self.verdict,
                library,
                crate::cargo::panic::Panics::UnwindMarked,
                "#![panic(unwind)]",
            )?;
        }
        Ok(())
    }

    fn unwinds(&self) -> bool {
        std::fs::read_to_string(self.source).is_ok_and(|text| crate::cargo::panic::has_attribute(&text))
    }

    pub fn execute(&self, edition: &str, args: &[String]) -> Result<std::process::ExitCode, String> {
        self.validate()?;
        self.remote_build(edition, false)?.execute(args)
    }

    pub fn compile(&self, edition: &str, rust_options: &[&str], verbose: bool) -> Result<(), String> {
        self.validate()?;
        if let Some(dir) = self.output.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
        let started = Instant::now();
        match self.backend {
            Backend::Rustc => self.rustc(edition, rust_options)?,
            Backend::Rattle | Backend::RattleO3 if !self.verdict => {
                if !self.try_compile_local_rattle(edition)? {
                    write_executable(
                        self.output,
                        &self.remote_build(edition, false)?.download(false)?,
                    )?;
                }
            }
            _ => {
                let bytes = self.remote_build(edition, false)?.download(false)?;
                if self.verdict && self.target == Target::Aarch64 {
                    let validation = if matches!(self.backend, Backend::Rattle | Backend::RattleO3) {
                        let contract = crate::arm64_validate::OrderingContract::verified_rattle_arm64();
                        crate::arm64_validate::validate_verdict_binary_with_relink(
                            &bytes,
                            None,
                            &contract,
                            &[],
                        )?
                    } else {
                        crate::arm64_validate::validate_verdict_output(
                            &bytes,
                            self.output,
                            self.machine == Machine::Weak,
                        )?
                    };
                    if verbose {
                        eprintln!(
                            "danger: arm64-validate ok ({}, {} instructions, verdict {}, relink={})",
                            validation.report.format.as_str(),
                            validation.report.instruction_count,
                            &validation.report.verdict_digest[..16],
                            validation
                                .relink_deterministic()
                                .map_or("unchecked", |ok| if ok { "deterministic" } else { "mismatch" }),
                        );
                    }
                }
                write_executable(self.output, &bytes)?;
            }
        }
        if verbose {
            let secs = started.elapsed().as_secs_f64();
            if secs < 1.0 {
                eprintln!("danger: {} back end {:.1} ms", self.describe(), secs * 1000.0);
            } else {
                eprintln!("danger: {} back end {:.2} s", self.describe(), secs);
            }
        } else if self.backend != Backend::Rustc {
            eprintln!("danger: {}", self.describe());
        }
        Ok(())
    }

    pub fn watch_local_rattle(&self, edition: &str) -> Result<(), String> {
        if self.backend != Backend::Rattle {
            return Err("--watch requires --backend rattle".into());
        }
        if self.verdict {
            return Err("--watch does not support --verdict (pass --unproved)".into());
        }
        let host = BuildHost::choose()?;
        let Some(tc) = host.local_toolchain() else {
            return Err(
                "--watch requires a local Rattle toolchain. Install one with `danger toolchain install`."
                    .into(),
            );
        };
        let (spec, canonical, staged, _stdlib_key) = self.build_local_rattle_spec(&tc, edition)?;
        let rewriter: Option<crate::daemon::OwnedStderrRewriter> = staged.map(|staged_path| {
            let from = staged_path.to_string_lossy().into_owned();
            let to = canonical.to_string_lossy().into_owned();
            Box::new(move |buf: &mut Vec<u8>| rewrite_single_path(buf, &from, &to))
                as crate::daemon::OwnedStderrRewriter
        });
        crate::daemon::run_watch(&spec, None, false, rewriter)
    }

    fn build_local_rattle_spec(
        &self,
        tc: &LocalToolchain,
        edition: &str,
    ) -> Result<(crate::daemon::DirectRattleSpec, PathBuf, Option<PathBuf>, String), String> {
        for variant in self.variants {
            validate_feature_name("variant", variant)?;
        }
        let canonical = self
            .source
            .canonicalize()
            .unwrap_or_else(|_| self.source.to_path_buf());
        let mut staged = None;
        let effective_source = if canonical.extension().and_then(|e| e.to_str()) == Some("dg") {
            let text = std::fs::read_to_string(&canonical)
                .map_err(|e| format!("cannot read {}: {e}", canonical.display()))?;
            if let Some(stripped) = crate::claims::plain_native(&text) {
                let home = crate::home::Home::find()?;
                let dir = home.work.join("standalone-staged");
                std::fs::create_dir_all(&dir)
                    .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
                let key = crate::cli::toolchain::sha256_bytes(
                    canonical.to_string_lossy().as_bytes(),
                )[..16]
                    .to_string();
                let file_name = canonical
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("main.dg");
                let dest = dir.join(format!("{key}-{file_name}"));
                if std::fs::read_to_string(&dest).ok().as_deref() != Some(stripped.as_str()) {
                    std::fs::write(&dest, &stripped)
                        .map_err(|e| format!("cannot write {}: {e}", dest.display()))?;
                }
                staged = Some(dest.clone());
                dest
            } else {
                canonical.clone()
            }
        } else {
            canonical.clone()
        };
        let unwinds = self.unwinds();
        let panics = if unwinds {
            crate::cargo::panic::Panics::UnwindMarked
        } else {
            crate::cargo::panic::Panics::Abort
        };
        let (stdlib_key, stdlib_specs) =
            crate::daemon::ensure_stdlib_built(tc, self.target, self.release, panics)?;
        let mut extra_options = Vec::new();
        if unwinds {
            extra_options.push("--panic".to_string());
            extra_options.push("unwind".to_string());
        }
        if canonical.extension().and_then(|e| e.to_str()) == Some("rs") {
            extra_options.push("--edition".to_string());
            extra_options.push(format!("{}/{edition}", self.crate_name));
        }
        for variant in self.variants {
            extra_options.push("--feature".to_string());
            extra_options.push(format!("{}/{variant}", self.crate_name));
        }
        if self.release {
            extra_options.push("--no-debug-assertions".to_string());
            extra_options.push(self.crate_name.to_string());
        }
        let user_specs = vec![format!(
            "{}={},core,std",
            self.crate_name,
            effective_source.display()
        )];
        let spec = crate::daemon::DirectRattleSpec {
            rattle: tc.rattle.clone(),
            backend: self.backend,
            target: self.target,
            crate_name: self.crate_name.to_string(),
            output: self.output.to_path_buf(),
            stdlib_specs,
            user_specs,
            extra_options,
            work_dir: None,
            proof_facts: crate::daemon::resolve_proof_facts(Some(&canonical)),
        };
        Ok((spec, canonical, staged, stdlib_key))
    }

    fn try_compile_local_rattle(&self, edition: &str) -> Result<bool, String> {
        let host = BuildHost::choose()?;
        let Some(tc) = host.local_toolchain() else {
            return Ok(false);
        };
        let (spec, canonical, staged, stdlib_key) = self.build_local_rattle_spec(&tc, edition)?;
        let unwinds = self.unwinds();
        let mut key_mat = format!(
            "standalone-v1\n{}\n{}\n{}\n{}\n{unwinds}\n{edition}\n{}\n",
            canonical.display(),
            self.crate_name,
            self.target.name(),
            self.release,
            self.output.display(),
        );
        for v in self.variants {
            key_mat.push_str(v);
            key_mat.push('\n');
        }
        let daemon_key = crate::cli::toolchain::sha256_bytes(key_mat.as_bytes())[..24].to_string();
        let rewrite_pair = staged.as_ref().map(|staged_path| {
            (
                staged_path.to_string_lossy().into_owned(),
                canonical.to_string_lossy().into_owned(),
            )
        });
        let rewrite_fn = move |buf: &mut Vec<u8>| {
            if let Some((from, to)) = &rewrite_pair {
                rewrite_single_path(buf, from, to);
            }
        };
        let rewriter: Option<crate::daemon::StderrRewriter<'_>> =
            staged.as_ref().map(|_| &rewrite_fn as crate::daemon::StderrRewriter<'_>);
        if self.backend == Backend::Rattle && crate::daemon::enabled() {
            let label = format!("file:{} ({})", self.crate_name, canonical.display());
            crate::daemon::run_via_daemon(&daemon_key, &label, &stdlib_key, &spec, rewriter)?;
        } else {
            crate::daemon::run_direct_once(&spec, rewriter)?;
        }
        Ok(true)
    }

    fn describe(&self) -> String {
        let target = match self.target {
            Target::X86_64 => "",
            Target::Aarch64 => " aarch64",
            Target::Riscv64 => " riscv64",
        };
        let machine = if self.machine == Machine::Weak { " weak" } else { "" };
        let proof = if self.verdict { " with a verdict" } else if self.backend != Backend::Rustc { " (unproved)" } else { "" };
        format!("{}{target}{machine}{proof}", self.backend.name())
    }

    fn rustc_command(&self, edition: &str, options: &[&str]) -> Command {
        let mut rustc = Command::new(self.rustc);
        let checks = if self.release { "off" } else { "on" };
        rustc.args(["--edition", edition, "-C", "strip=debuginfo", "--crate-name", self.crate_name]);
        if !self.draft && (self.release || options.is_empty()) {
            rustc.arg("-O");
            if self.release && options.is_empty() {
                rustc.args(["-C", "codegen-units=1"]);
            }
        }
        rustc.args(options);
        rustc.arg("-C").arg(format!("overflow-checks={checks}")).arg("-C").arg(format!("debug-assertions={checks}"));
        if let Some(cpu) = self.target_cpu {
            rustc.arg("-C").arg(format!("target-cpu={cpu}"));
        }
        rustc.arg("-o");
        rustc.arg(self.output).arg(self.source);
        for v in self.variants {
            rustc.arg("--cfg").arg(format!("feature=\"{v}\""));
        }
        rustc
    }

    /// Compiles with rustc as `compile` does, and returns what it prints instead of printing it.
    pub fn rustc_output(&self, source: &Path, extra: &[&str]) -> Result<std::process::Output, String> {
        self.validate()?;
        if let Some(dir) = self.output.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
        Build { source, ..*self }.rustc_command("2021", &[]).args(extra).output().map_err(Self::no_rustc)
    }

    /// Tells whether [`Build::rustc_output`] would make the program that is already there.
    pub fn stamp(&self, dir: &Path) -> Option<crate::native_cache::Stamp> {
        crate::native_cache::Stamp::of(&self.rustc_command("2021", &[]), self.source, self.output, dir)
    }

    fn no_rustc(e: std::io::Error) -> String {
        format!("cannot run rustc: {e}. Install Rust from https://rustup.rs and put rustc on PATH.")
    }

    /// Only standalone checks capture diagnostics. Builds and interactive
    /// checks keep their normal streaming behavior.
    pub fn type_check_output(&self, edition: &str, options: &[&str]) -> Result<std::process::Output, String> {
        self.validate()?;
        if self.backend != Backend::Rustc {
            return self.remote_build(edition, true)?.check_library();
        }
        if let Some(dir) = self.output.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
        self.rustc_command(edition, options).output().map_err(Self::no_rustc)
    }

    fn rustc(&self, edition: &str, options: &[&str]) -> Result<(), String> {
        let status = self.rustc_command(edition, options).status().map_err(Self::no_rustc)?;
        if !status.success() {
            return Err(format!("rustc rejected {}", self.source.display()));
        }
        Ok(())
    }

    /// Use the same no-link protocol as an alternate Cargo library build.
    /// The host returns a compilation receipt, never executable bytes.
    pub fn compile_library(&self, edition: &str, verbose: bool) -> Result<(), String> {
        self.validate_for(true)?;
        let started = Instant::now();
        self.remote_build(edition, true)?.download(true)?;
        if verbose {
            eprintln!("danger: Rattle library {:.2} s", started.elapsed().as_secs_f64());
        }
        Ok(())
    }

    /// The llvm back end's object of a library that foreign code links: the crate's exports, the
    /// hosted runtime without main, and the `.danger.mir` section (`rattle-build.sh --staticlib`).
    pub fn compile_hosted_library(&self, edition: &str, verbose: bool) -> Result<Vec<u8>, String> {
        self.validate()?;
        if self.backend != Backend::Llvm {
            return Err(format!("a hosted library is built by the llvm back end, not {}", self.backend.name()));
        }
        let started = Instant::now();
        let mut build = self.remote_build(edition, false)?;
        let plain = "rattle-build.sh\" --backend llvm ";
        if !build.script.contains(plain) {
            return Err("the build host's script runs no llvm build".into());
        }
        build.script = build.script.replacen(plain, "rattle-build.sh\" --backend llvm --staticlib ", 1);
        build.description = format!("llvm library build of {}", self.source.display());
        let object = build.download(false)?;
        if verbose {
            eprintln!("danger: llvm library {:.2} s", started.elapsed().as_secs_f64());
        }
        Ok(object)
    }

    /// Sends the program (or crate directory) and `scripts/rattle-build.sh` to the build host's
    /// shell, which builds it there and writes the executable to standard output.
    fn remote_build(&self, edition: &str, library: bool) -> Result<RemoteBuild, String> {
        self.remote_build_on(BuildHost::choose()?, edition, library)
    }

    fn remote_build_on(&self, host: BuildHost, edition: &str, library: bool) -> Result<RemoteBuild, String> {
        let edition_flag = match edition {
            "2021" => String::new(),
            "2015" | "2018" | "2024" => format!(" --edition {edition}"),
            _ => return Err("unsupported Rust edition".into()),
        };
        for variant in self.variants {
            validate_feature_name("variant", variant)?;
        }
        let features: String = self.variants.iter().map(|v| format!(" --feature {v}")).collect();
        let release = if self.release { " --release" } else { "" };
        let cpu = match self.target_cpu {
            Some(cpu) if cpu.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.') => format!(" --target-cpu {cpu}"),
            Some(cpu) => return Err(format!("no target CPU {cpu}")),
            None => String::new(),
        };
        let proof = if self.verdict { "-verdict" } else { "" };
        let machine_suffix = self.machine.cache_suffix();
        let machine_flag = if self.machine == Machine::Weak {
            format!(" --machine {}", self.machine.name())
        } else {
            String::new()
        };
        let name = self.crate_name;
        let stem = format!("{name}-{}-{}{}{machine_suffix}{proof}", self.backend.name(), self.target.name(), release.replace(" --", "-"));
        let build_dir = format!("$builds/{stem}.XXXXXX");
        let host = host.with_locations(locations::Locations::standalone(&stem, name, self.source, self.project_root));
        let mut script = format!(
            "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"{build_dir}\")\n\
             trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
             cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
             cat > \"$dir/rattle-build.sh\" <<'{END_OF_TEXT}'\n{BUILD_SCRIPT}{END_OF_TEXT}\n\
             cat > \"$dir/rattle-verdict.sh\" <<'{END_OF_TEXT}'\n{VERDICT_SCRIPT}{END_OF_TEXT}\n"
        );
        let remote_source = stage_source(&mut script, self.source, self.project_root, name, true)?;
        let crate_dir_flag = if self.project_root.is_some() { " --crate-dir \"$dir/crate\"" } else { "" };
        let target_flag = if self.target == Target::Aarch64 {
            format!(" --target {}", self.target.name())
        } else {
            String::new()
        };
        let level = match self.backend {
            Backend::RattleO3 => format!(" -O3{target_flag}"),
            Backend::Llvm => format!(" --llvm --target {}{cpu}", self.target.name()),
            _ => target_flag,
        };
        let lib = if library { " --lib" } else { "" };
        let mut proof_facts_flags = String::new();
        if self.backend == Backend::Llvm && !self.verdict && !library {
            if let Some(auto_facts) = self.auto_proof_facts {
                let encoded = base64_encode(auto_facts.as_bytes());
                script.push_str(&format!(
                    "base64 -d > \"$dir/auto-proof.pfacts\" <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n"
                ));
                proof_facts_flags.push_str(" --auto-proof-facts \"$dir/auto-proof.pfacts\"");
            }
            if let Some(resolved) = crate::daemon::resolve_proof_facts(Some(self.source)) {
                for (idx, raw) in resolved.split(':').enumerate() {
                    let trimmed = raw.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let Ok(text) = std::fs::read_to_string(trimmed) else {
                        continue;
                    };
                    if !crate::formal::control::elide::is_format2_pfacts(&text) {
                        continue;
                    }
                    let encoded = base64_encode(text.as_bytes());
                    script.push_str(&format!(
                        "base64 -d > \"$dir/proof-{idx}.pfacts\" <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n"
                    ));
                    proof_facts_flags.push_str(&format!(" --proof-facts \"$dir/proof-{idx}.pfacts\""));
                }
            }
        }
        let panic = if self.unwinds() && !library { " --panic-unwind" } else { "" };
        script += &if self.verdict {
            format!("bash \"$dir/rattle-verdict.sh\" --crate-name {name}{crate_dir_flag}{level}{machine_flag}{release}{panic}{features}{edition_flag}{lib} {remote_source} \"$dir/{name}\" >&2\n")
        } else {
            format!(
                "bash \"$dir/rattle-build.sh\" --backend {backend} --crate-name {name} --target {target}{release}{cpu}{machine_flag}{panic}{proof_facts_flags}{features}{edition_flag}{lib} {remote_source} \"$dir/{name}\" >&2\n",
                backend = self.backend.name(),
                target = self.target.name(),
            )
        };
        Ok(RemoteBuild {
            host,
            script,
            output: name.to_owned(),
            description: if library {
                format!("Rattle library build of {}", self.source.display())
            } else {
                format!("{} build of {}", self.describe(), self.source.display())
            },
            target: self.target,
        })
    }

    #[cfg(test)]
    pub(crate) fn remote_script_for_test(&self, edition: &str, library: bool) -> Result<String, String> {
        self.validate()?;
        Ok(self.remote_build_on(BuildHost::unused(), edition, library)?.script)
    }
}

/// Stage files beside their final destination and replace atomically. Never
/// follow an existing symlink or truncate a concurrent build's partial file.
fn stage_executable(dest: &Path, write: impl FnOnce(&mut std::fs::File) -> std::io::Result<()>) -> Result<(), String> {
    use std::fs::{self, File};
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;
    let mut name = dest.as_os_str().to_owned();
    name.push(format!(".{}.partial", std::process::id()));
    let partial = PathBuf::from(name);
    let create = || -> std::io::Result<()> {
        let mut file = File::create_new(&partial)?;
        let commit = || -> std::io::Result<()> {
            write(&mut file)?;
            #[cfg(unix)]
            file.set_permissions(fs::Permissions::from_mode(0o755))?;
            drop(file);
            fs::rename(&partial, dest)
        };
        let result = commit();
        if result.is_err() {
            let _ = fs::remove_file(&partial);
        }
        result
    };
    create().map_err(|e| format!("cannot write {}: {e}", dest.display()))
}

pub fn write_executable(path: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::io::Write;
    stage_executable(path, |file| file.write_all(bytes))
}

pub fn copy_executable(source: &Path, dest: &Path) -> Result<(), String> {
    let mut input = std::fs::File::open(source).map_err(|e| format!("cannot read {}: {e}", source.display()))?;
    stage_executable(dest, |file| std::io::copy(&mut input, file).map(|_| ()))
}

/// An archive is only needed for multi-file inputs or a Rattle project.
fn pack_sources(root: &Path, files: &[PathBuf]) -> Result<String, String> {
    let mut tar = Command::new("tar");
    tar.arg("-C").arg(root).arg("-czf").arg("-");
    #[cfg(target_os = "macos")]
    tar.env("COPYFILE_DISABLE", "1");
    tar.arg("--");
    for rel in files {
        tar.arg(rel);
    }
    let output = tar.output().map_err(|e| format!("cannot run tar to pack {}: {e}", root.display()))?;
    if !output.status.success() {
        return Err(format!(
            "tar failed while packing {}: {}",
            root.display(),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    Ok(base64_encode(&output.stdout))
}

fn collect_proofs(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let path = entry.path();
        if entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?.is_symlink() {
            continue;
        }
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if name.starts_with('.') { continue; }
        if path.is_dir() {
            if matches!(name, "target" | "build") || name.starts_with("bazel-") {
                continue;
            }
            collect_proofs(root, &path, out)?;
        } else if path.is_file() && path.extension().is_some_and(|e| e == "antt") {
            if let Ok(rel) = path.strip_prefix(root) {
                out.push(rel.to_path_buf());
            }
        }
    }
    Ok(())
}

/// How often a run that says nothing of itself names its elapsed time.
const BEAT: Duration = Duration::from_secs(10);

/// One line every `cadence`, until the surrounding run ends, naming what is
/// still going: a run that says nothing on stdout is easy to read as lost,
/// and a beat names the bound that would end it with a verdict of its own.
struct Heartbeat {
    /// Goes when the run ends, which wakes the thread at once.
    running: Option<mpsc::Sender<()>>,
    beat: Option<thread::JoinHandle<()>>,
}

impl Heartbeat {
    /// Beats only where the run's own diagnostics go and the caller looks
    /// live; a captured or JSON run must hold completed results only.
    fn started(
        what: &str,
        cadence: Duration,
        live: bool,
        say: Box<dyn FnMut(&str) + Send>,
    ) -> Self {
        if !live {
            return Self { running: None, beat: None };
        }
        let (running, ended) = mpsc::channel::<()>();
        let what = what.to_owned();
        let beat = thread::spawn(move || {
            let mut say = say;
            let started = Instant::now();
            while ended.recv_timeout(cadence) == Err(mpsc::RecvTimeoutError::Timeout) {
                say(&format!(
                    "danger: {what} still running ({}s), and its report arrives only when it ends",
                    started.elapsed().as_secs()
                ));
            }
        });
        Self { running: Some(running), beat: Some(beat) }
    }
}

impl Drop for Heartbeat {
    fn drop(&mut self) {
        drop(self.running.take());
        if let Some(beat) = self.beat.take() {
            let _ = beat.join();
        }
    }
}

fn base64_encode(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4 + bytes.len() / 57 + 2);
    let mut column = 0;
    for chunk in bytes.chunks(3) {
        let a = chunk[0] as u32;
        let b = chunk.get(1).copied().unwrap_or(0) as u32;
        let c = chunk.get(2).copied().unwrap_or(0) as u32;
        let n = (a << 16) | (b << 8) | c;
        let quad = [
            TABLE[((n >> 18) & 0x3f) as usize],
            TABLE[((n >> 12) & 0x3f) as usize],
            if chunk.len() > 1 { TABLE[((n >> 6) & 0x3f) as usize] } else { b'=' },
            if chunk.len() > 2 { TABLE[(n & 0x3f) as usize] } else { b'=' },
        ];
        for ch in quad {
            out.push(ch as char);
            column += 1;
            if column == 76 {
                out.push('\n');
                column = 0;
            }
        }
    }
    if column != 0 {
        out.push('\n');
    }
    out
}

/// One model-checking run through the Rattle fork's MIR explorer (`rattle mir` +
/// `rattle interpret --explore`), via local `DANGER_TOOLCHAIN` or `DANGER_BUILD_HOST`.
pub struct Explore<'a> {
    pub source: &'a Path,
    /// Optional crate directory holding sibling `.rt`/`.rs`/`.dg` modules and optional `proofs/`/`specs/`.
    pub project_root: Option<&'a Path>,
    pub crate_name: &'a str,
    /// True for `.dg` files (`rattle mir --danger-model` + `danger: explore` option probe),
    /// false for `.rt` files/crates (`rattle mir` + direct `rattle interpret --explore`).
    pub danger_model: bool,
    /// Compile the library and the model alike, then let the interpreter
    /// load the unwind facts emitted beside each MIR input.
    pub unwinds: bool,
    pub edition: &'a str,
    pub variants: &'a [String],
    pub model: Option<&'a str>,
    pub spec: Option<&'a str>,
    pub fine: bool,
    pub passthrough: &'a [String],
    /// Stream progress on stderr. The explorer writes its final report on stdout.
    pub stream: bool,
}

#[derive(Clone)]
pub struct ExploreOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    /// What the run says of each claim, once the program it ran is known.
    pub report: Option<Box<crate::claims::Report>>,
}

/// The exit code of a process, with a signal as shells report it. A checker that was killed has
/// decided nothing, so it must not share the code of a failure it found.
pub(crate) fn code_of(status: std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return 128 + signal;
    }
    status.code().unwrap_or(137)
}

fn rewrite_single_path(buf: &mut Vec<u8>, from: &str, to: &str) {
    let Ok(text) = std::str::from_utf8(buf) else {
        return;
    };
    if text.contains(from) {
        *buf = text.replace(from, to).into_bytes();
    }
}

/// Write exact source bytes, even without a final newline. The returned shell
/// word quotes the user-provided path separately from the host's scratch path.
fn stage_source(
    script: &mut String,
    source: &Path,
    root: Option<&Path>,
    name: &str,
    native: bool,
) -> Result<String, String> {
    let folder = root.or_else(|| source.parent());
    let mut files = Vec::new();
    if let Some(dir) = folder.filter(|_| matches!(source.extension().and_then(|e|e.to_str()), Some("rs" | "rt"))) {
        let sources = crate::cargo::direct_files(dir, source)?;
        files = sources.files;
        if let Some(entry) = sources.linked_entry {
            let file = if source.ends_with("src/lib.rt") { "lib.rt" } else { "main.rt" };
            let encoded = base64_encode(entry.as_bytes());
            script.push_str(&format!(
                "mkdir -p \"$dir/crate/src\"\nbase64 -d > \"$dir/crate/src/{file}\" <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n"
            ));
        }
    }
    if let Some(root) = root {
        for tree in ["proofs", "specs", "lemmas"] {
            let dir = root.join(tree);
            if !dir.is_symlink() && dir.is_dir() {
                collect_proofs(root, &dir, &mut files)?;
            }
        }
    }
    if let Some(root) = folder.filter(|_| root.is_some() || files.len() > 1) {
        let rel = source.strip_prefix(root).map_err(|_| format!("{} is not inside {}", source.display(), root.display()))?;
        let rel = rel.to_str().ok_or("expected a UTF-8 source path")?;
        #[cfg(windows)]
        let normalized = rel.replace('\\', "/");
        #[cfg(windows)]
        let rel = normalized.as_str();
        files.sort();
        files.dedup();
        if !files.is_empty() {
            let encoded = pack_sources(root, &files)?;
            script.push_str(&format!(
                "mkdir -p \"$dir/crate\"\nbase64 -d > \"$dir/crate.tar.gz\" <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n\
                 tar -C \"$dir/crate\" -xzf \"$dir/crate.tar.gz\"\n"
            ));
        }
        let mut dg_targets: Vec<PathBuf> = files
            .iter()
            .filter(|p| p.extension().is_some_and(|e| e == "dg"))
            .cloned()
            .collect();
        let rel_path = PathBuf::from(rel);
        if source.extension().is_some_and(|e| e == "dg") && !dg_targets.contains(&rel_path) {
            dg_targets.push(rel_path);
        }
        for dg_rel in dg_targets {
            let full = root.join(&dg_rel);
            if let Ok(text) = std::fs::read_to_string(&full) {
                let plain = if native {
                    crate::claims::plain_native(&text)
                } else {
                    crate::claims::plain_model(&text)
                };
                if let Some(stripped) = plain {
                    let dg_rel_str = dg_rel.to_string_lossy().replace('\\', "/");
                    let parent_rel = Path::new(&dg_rel_str)
                        .parent()
                        .and_then(|p| (!p.as_os_str().is_empty()).then(|| p.to_string_lossy().into_owned()));
                    if let Some(parent_rel) = parent_rel {
                        script.push_str(&format!("mkdir -p \"$dir/crate/\"{}\n", shell_quote(&parent_rel)));
                    }
                    let encoded = base64_encode(stripped.as_bytes());
                    script.push_str(&format!(
                        "base64 -d > \"$dir/crate/\"{} <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n",
                        shell_quote(&dg_rel_str)
                    ));
                }
            }
        }
        Ok(format!("\"$dir/crate/\"{}", shell_quote(rel)))
    } else {
        let input = std::fs::read(source).map_err(|e| format!("cannot read {}: {e}", source.display()))?;
        let plain = std::str::from_utf8(&input)
            .ok()
            .filter(|_| source.extension().is_some_and(|e| e == "dg"))
            .and_then(|text| {
                if native {
                    crate::claims::plain_native(text)
                } else {
                    crate::claims::plain_model(text)
                }
            });
        let encoded = base64_encode(plain.as_deref().map_or(&input, str::as_bytes));
        let ext = source.extension().and_then(|e| e.to_str()).unwrap_or("rs");
        let file = format!("\"$dir/{name}.{ext}\"");
        script.push_str(&format!("base64 -d > {file} <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n"));
        Ok(file)
    }
}

pub(crate) fn shell_quote(word: &str) -> String {
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

pub(crate) fn validate_feature_name(kind: &str, name: &str) -> Result<(), String> {
    if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-')) {
        Ok(())
    } else {
        Err(format!("invalid {kind} name `{name}`"))
    }
}

impl Explore<'_> {
    fn host(&self) -> Result<BuildHost, String> {
        let stem = format!("explore-{}", self.crate_name);
        Ok(BuildHost::choose()?.with_locations(locations::Locations::standalone(
            &stem, self.crate_name, self.source, self.project_root,
        )))
    }

    pub fn run(&self) -> Result<ExploreOutput, String> {
        let host = self.host()?;
        // The explorer says nothing on stdout until it hands over its report,
        // and a large model keeps it there for minutes (dz-port's deltazippy.dg
        // was silent after 90 s and still going). A beat every so often keeps
        // a caller with a merged log from reading the run as lost, names the
        // elapsed time, and carries the bound that would end it with a
        // verdict of its own: the run's `--max-states`, or none.
        let what = match self.cap() {
            Some(n) => format!("mir explorer, capped at {n} states,"),
            None => "mir explorer, with no state cap,".to_owned(),
        };
        let beat = Heartbeat::started(&what, BEAT, self.stream, Box::new(|line| eprintln!("{line}")));
        let output = host.run(self.build_script()?, if self.stream { Capture::Stdout } else { Capture::Both })?;
        drop(beat);
        Ok(output.into())
    }

    /// The `--max-states` bound of the run, from the options the caller passed through.
    fn cap(&self) -> Option<&str> {
        self.passthrough
            .iter()
            .position(|a| a == "--max-states")
            .and_then(|at| self.passthrough.get(at + 1))
            .map(String::as_str)
            .or_else(|| self.passthrough.iter().find_map(|a| a.strip_prefix("--max-states=")))
    }

    pub(crate) fn run_cases(&self, cases: &[crate::cli::report::Case]) -> Result<CheckResults, String> {
        let host = self.host()?;
        let (setup, run) = self.script_parts("\"$@\"")?;
        host.check_cases(setup, &run, self.crate_name, cases)
    }

    pub(crate) fn build_script(&self) -> Result<String, String> {
        let options = batch::features(self.crate_name, self.variants, self.model, self.spec)?;
        let options = options.iter().map(|a| shell_quote(a)).collect::<Vec<_>>().join(" ");
        let (mut setup, run) = self.script_parts(&options)?;
        setup.push_str(&run);
        Ok(setup)
    }

    fn script_parts(&self, options: &str) -> Result<(String, String), String> {
        let panic = if self.unwinds { " --panic unwind" } else { "" };
        let name = self.crate_name;
        validate_feature_name("crate", name)?;
        let mut mir_flags = Vec::new();
        if self.danger_model {
            mir_flags.push("--danger-model".to_string());
        }
        if self.danger_model || self.source.extension().is_some_and(|ext| ext == "rs") {
            mir_flags.push("--edition".to_string());
            mir_flags.push(format!("{name}/{}", self.edition));
        }
        let mut no_liveness = false;
        let mut has_no_model_heap = false;
        let mut has_fine = false;
        let mut extra = Vec::new();
        for arg in self.passthrough {
            if arg == "--no-liveness" {
                no_liveness = true;
                continue;
            }
            if arg == "--no-model-heap" || arg == "--model-heap" {
                has_no_model_heap = true;
            }
            if arg == "--fine" {
                has_fine = true;
            }
            extra.push(shell_quote(arg));
        }

        let mut defaults = Vec::new();
        if self.fine && !has_fine {
            defaults.push("--fine".to_string());
        }

        let mut script = format!(
            "set -euo pipefail\n\
             builds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\n\
             mkdir -p \"$builds\"\n\
             dir=$(mktemp -d \"$builds/explore-{name}.XXXXXX\")\n\
             trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
             fork_root=${{DANGER_FORK_ROOT:-$HOME/danger-fork}}\n\
             rattle=${{RATTLE:-$fork_root/rattle/rattle/build/rattle}}\n\
             sources=${{RATTLE_SOURCES:-$fork_root/rattle/rattle}}\n\
             bazel_library=${{RATTLE_LIBRARY:-$sources/bazel-bin/library}}\n\
             mir_llvm=${{MIR_LLVM:-$fork_root/mir-llvm}}\n\
             [ -x \"$rattle\" ] || {{ echo \"no Rattle compiler at $rattle. Set RATTLE on the build host.\" >&2; exit 1; }}\n\
             build_mode=debug\nbackend=\ndanger_model={model}\nunwinds={unwinds}\npanic_options=({panic_options})\n\
             cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
             source \"$dir/rattle-library.sh\"\nheap=()\n",
            model = if self.danger_model { "1" } else { "" },
            unwinds = if self.unwinds { "1" } else { "" },
            panic_options = panic.trim_start(),
        );
        if !has_no_model_heap {
            script.push_str("if [[ $rattle_help == *--model-heap* ]]; then heap=('--model-heap'); fi\n");
        }

        let remote_source = stage_source(&mut script, self.source, self.project_root, name, !self.danger_model)?;
        let setup = script;
        let mut script = String::new();
        let mir_flags_str = mir_flags.iter().map(|a| shell_quote(a)).collect::<Vec<_>>().join(" ");
        let defaults_str = defaults.iter().map(|a| shell_quote(a)).collect::<Vec<_>>().join(" ");
        let extra_str = extra.join(" ");

        script += &format!(
            "out=\"$dir/out\"\nmkdir -p \"$out\"\n\
             library_interfaces=() library_mir=()\n\
             for crate in \"${{crates[@]}}\"; do\n\
               library_interfaces+=(--interface \"$library/$crate/$crate.rti\" --codegen-interface \"$library/$crate/$crate.rtc\")\n\
               library_mir+=(\"$library/$crate/$crate.rtm\")\n\
             done\n\
             \"$rattle\" mir{panic} {mir_flags_str} {options} --library-crates \"$crate_list\" --crate-name {name} \"${{library_interfaces[@]}}\" --output \"$out/{name}.rtm\" {remote_source}\n"
        );

        if self.danger_model {
            script += &format!(
                "\"$rattle\" interpret --explore{panic} --replay 0 --model-heap --crate-name {name} --output \"$out/{name}.start\" \"${{library_mir[@]}}\" \"$out/{name}.rtm\" > \"$out/{name}.run\" 2> \"$out/{name}.err\" < /dev/null || true\n\
                 explore_opts=$(danger_model_options \"$out/{name}.run\" \"$out/{name}.err\")\n\
                 if [[ $rattle_help != *--daemon* ]]; then\n\
                   explore_opts=$(printf '%s\\n' \"$explore_opts\" | sed -E 's/--daemon [^ ]+//g')\n\
                 fi\n"
            );
            if no_liveness {
                script += "explore_opts=$(printf '%s\\n' \"$explore_opts\" | sed -E 's/--leads-to [^ ]+//g; s/--eventually-always [^ ]+//g')\n";
            }
            script += "if [[ -n ${danger_until:-} && $rattle_help == *--until* ]]; then explore_opts+=\" --until $danger_until\"; fi\n";
            script += "read -r -a parsed_opts <<< \"$explore_opts\"\n";
        } else {
            script += "parsed_opts=()\n";
        }

        script += &format!(
            "\"$rattle\" interpret --explore{panic} ${{heap[@]+\"${{heap[@]}}\"}} {defaults_str} ${{parsed_opts[@]+\"${{parsed_opts[@]}}\"}} {extra_str} --crate-name {name} --output \"$out/{name}.end\" \"${{library_mir[@]}}\" \"$out/{name}.rtm\" < /dev/null\n"
        );
        Ok((setup, script))
    }
}

fn is_native_macos_binary(path: &Path, target: Target) -> bool {
    if !cfg!(target_os = "macos") || target != Target::host() {
        return false;
    }
    let Ok(mut file) = std::fs::File::open(path) else {
        return false;
    };
    let mut header = [0u8; 16];
    if std::io::Read::read_exact(&mut file, &mut header).is_err() {
        return false;
    }
    let cpu = match target {
        Target::Aarch64 => [0x0c, 0x00, 0x00, 0x01],
        Target::X86_64 => [0x07, 0x00, 0x00, 0x01],
        Target::Riscv64 => return false,
    };
    header[0..4] == [0xcf, 0xfa, 0xed, 0xfe]
        && header[4..8] == cpu
        && header[12..16] == [0x02, 0x00, 0x00, 0x00]
}

/// Run a native program by absolute path (even when the user wrote -o tool).
pub fn run_program(path: &Path, backend: Backend, target: Target, args: &[String]) -> Result<std::process::ExitCode, String> {
    let binary = path.canonicalize().map_err(|e| format!("cannot find {}: {e}", path.display()))?;
    let mut cmd = if backend == Backend::Rustc || is_native_macos_binary(&binary, target) {
        Command::new(&binary)
    } else if let Some(wrapper) = std::env::var_os("DANGER_RUNNER").filter(|v| !v.is_empty()) {
        let mut cmd = Command::new(wrapper);
        cmd.arg(&binary);
        cmd
    } else if !cfg!(target_os = "linux") {
        return Err(format!("built {} for {} Linux. Run it on Linux, add --on-host, or set DANGER_RUNNER to an executable that accepts the binary path and arguments.", path.display(), target.name()));
    } else if target != Target::host() {
        let mut cmd = Command::new(format!("qemu-{}", target.name()));
        cmd.arg(&binary);
        cmd
    } else {
        Command::new(&binary)
    };
    let status = cmd.args(args).status().map_err(|e| {
        let runner = cmd.get_program().to_string_lossy();
        let hint = if runner.starts_with("qemu-") { ". Install qemu-user or set DANGER_RUNNER." } else { "" };
        format!("cannot run {runner}: {e}{hint}")
    })?;
    #[cfg(unix)]
    if let Some(why) = std::os::unix::process::ExitStatusExt::signal(&status).and_then(|signal| silent_end(signal, backend, target)) {
        if !explains_itself(&binary) {
            eprintln!("danger: {why}");
        }
    }
    Ok(std::process::ExitCode::from(status.code().unwrap_or(1) as u8))
}

/// How the runtimes' own message starts.
#[cfg(unix)]
const OUT_OF_STACK: &[u8] = b"the program ran out of stack";

/// Whether the runtime in this executable says itself why it ended. One that a verdict of
/// Rattle's back ends covers does not, as its theorem says that such an end is silent.
#[cfg(unix)]
fn explains_itself(binary: &Path) -> bool {
    std::fs::read(binary).is_ok_and(|bytes| bytes.windows(OUT_OF_STACK.len()).any(|at| at == OUT_OF_STACK))
}

/// Why a program that Rattle compiled ended by `signal`, where the program itself says nothing. On
/// x86-64 a panic ends in another signal than an empty stack. On AArch64 both were the same trap in
/// toolchains up to 0.1.29.
#[cfg(unix)]
fn silent_end(signal: i32, backend: Backend, target: Target) -> Option<&'static str> {
    const SIGTRAP: i32 = 5;
    if signal != SIGTRAP || backend == Backend::Rustc {
        return None;
    }
    Some(match target {
        Target::X86_64 => "the program ran out of stack or memory. Look for recursion that does not end, or do the work in a thread with a larger `stack_size`",
        Target::Aarch64 | Target::Riscv64 => {
            "if the program printed no panic, it ran out of stack or memory. Look for recursion that does not end, or do the work in a thread with a larger `stack_size`"
        }
    })
}

impl From<std::process::Output> for ExploreOutput {
    fn from(output: std::process::Output) -> Self {
        Self {
            exit_code: code_of(output.status),
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            report: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A host run that says nothing until it ends is announced while it goes,
    /// and stops when it does.
    #[cfg(unix)]
    #[test]
    fn a_silent_run_is_announced_on_a_fixed_cadence() {
        use std::sync::{Arc, Mutex};
        let said = Arc::new(Mutex::new(Vec::new()));
        {
            let said = Arc::clone(&said);
            let beat = Heartbeat::started(
                "mir explorer, with no state cap,",
                Duration::from_millis(20),
                true,
                Box::new(move |line| {
                    said.lock().unwrap().push(line.to_owned());
                }),
            );
            thread::sleep(Duration::from_millis(50));
            drop(beat);
        }
        let lines = said.lock().unwrap();
        assert!(lines.len() >= 2 && lines.len() <= 4, "{lines:?}");
        assert!(
            lines[0].contains("mir explorer, with no state cap, still running")
                && lines[0].contains("its report arrives only when it ends"),
            "{lines:?}"
        );
        // The end stops the beats: dropping joins the thread.
        let last = lines.last().unwrap().clone();
        drop(lines);
        thread::sleep(Duration::from_millis(40));
        assert_eq!(last, *said.lock().unwrap().last().unwrap_or(&last));
    }

    /// The end of a run does not wait for the next beat.
    #[cfg(unix)]
    #[test]
    fn a_run_that_ends_before_the_first_beat_ends_at_once() {
        let begun = Instant::now();
        drop(Heartbeat::started("mir explorer", Duration::from_secs(600), true, Box::new(|_| {})));
        assert!(begun.elapsed() < Duration::from_secs(60), "{:?}", begun.elapsed());
    }

    /// The beat names the bound the run is under: the `--max-states` the caller passed
    /// through, as two words or with `=`, or none.
    #[test]
    fn the_beat_carries_the_bound_the_run_is_under() {
        fn cap_of(passthrough: &[&str]) -> Option<String> {
            let owned: Vec<String> = passthrough.iter().map(|s| s.to_string()).collect();
            let explored = Explore {
                source: Path::new("model.dg"),
                project_root: None,
                crate_name: "model",
                danger_model: true,
                unwinds: false,
                edition: "2021",
                variants: &[],
                model: None,
                spec: None,
                fine: false,
                passthrough: &owned,
                stream: true,
            };
            explored.cap().map(str::to_owned)
        }
        assert_eq!(cap_of(&["--max-states", "50000"]).as_deref(), Some("50000"));
        assert_eq!(cap_of(&["--max-states=30000"]).as_deref(), Some("30000"));
        assert_eq!(cap_of(&["--replay", "0"]), None);
    }

    /// A captured or JSON run keeps its wait silent.
    #[test]
    fn a_captured_run_beats_nothing() {
        let said = Heartbeat::started("mir explorer", Duration::from_millis(20), false, Box::new(|_| {
            panic!("no beat may reach a captured run");
        }));
        thread::sleep(Duration::from_millis(40));
        drop(said);
    }

    /// `cargo test` runs with `DANGER_BUILD_HOST` unset, so this holds the
    /// documented local behaviour; remote setups keep x86-64 defaults.
    #[cfg(unix)]
    #[test]
    fn a_trap_is_explained_as_an_empty_stack() {
        let (trap, illegal) = (5, 4);
        assert!(silent_end(trap, Backend::Rattle, Target::X86_64).unwrap().starts_with("the program ran out of stack"));
        assert!(silent_end(trap, Backend::Rattle, Target::Aarch64).unwrap().starts_with("if the program printed no panic"));
        assert!(silent_end(illegal, Backend::Rattle, Target::X86_64).is_none());
        assert!(silent_end(trap, Backend::Rustc, Target::X86_64).is_none());
    }

    /// A fast build that ran on rustc says why, and names what points at the rattle dev backend.
    #[test]
    fn a_fast_build_on_rustc_names_the_reason_and_the_doctor() {
        for (has_toolchain, reason) in [
            (true, "a standalone file's fast build compiles Rust directly"),
            (false, "no local Rattle toolchain; `danger toolchain install` installs one"),
        ] {
            let notice = fast_rustc_notice(has_toolchain);
            assert!(notice.starts_with("fast: the Rattle dev backend is not used ("), "{notice}");
            assert!(notice.contains(reason), "{notice}");
            assert!(notice.ends_with("— used rustc; run danger doctor for setup"), "{notice}");
        }
    }

    #[test]
    fn local_builds_default_to_the_host_target() {
        if BuildHost::is_local() {
            assert_eq!(default_target(Backend::Rattle), Target::host());
            assert_eq!(default_target(Backend::RattleO3), Target::host());
            // LLVM joined Rattle in defaulting to the host on local builds.
            assert_eq!(default_target(Backend::Llvm), Target::host());
        }
    }

    #[test]
    fn target_parse_explains_arch_names_for_triples() {
        assert_eq!(Target::parse("aarch64").unwrap(), Target::Aarch64);
        assert_eq!(Target::parse("x86_64").unwrap(), Target::X86_64);
        assert_eq!(Target::parse("riscv64").unwrap(), Target::Riscv64);
        let mac = Target::parse("aarch64-apple-darwin").unwrap_err();
        assert!(mac.contains("not a target triple") && mac.contains("--target aarch64"), "{mac}");
        let linux = Target::parse("x86_64-unknown-linux-gnu").unwrap_err();
        assert!(linux.contains("not a target triple") && linux.contains("--target x86_64"), "{linux}");
    }

    #[test]
    fn llvm_remote_build_forwards_only_format2_proof_facts() {
        let dir = std::env::temp_dir().join(format!("danger-backend-pfacts2-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("sample.rs");
        let out = dir.join("sample");
        std::fs::write(&src, "fn main() {}\n").unwrap();
        let build = Build {
            source: &src,
            project_root: None,
            crate_name: "sample",
            output: &out,
            backend: Backend::Llvm,
            target: Target::X86_64,
            release: true,
            target_cpu: None,
            machine: Machine::AcquireRelease,
            auto_proof_facts: None,
            verdict: false,
            draft: false,
            rustc: Path::new("rustc"),
            variants: &[],
        };

        // Format 1 sibling `.pfacts` must NOT be forwarded to `mir-llvm --proof-facts`.
        let pfacts = dir.join("sample.rs.pfacts");
        std::fs::write(&pfacts, "format 1\nno_overflow main\n").unwrap();
        let remote_v1 = build.remote_build_on(BuildHost::unused(), "2021", false).unwrap();
        let invoke_v1 = remote_v1.script.lines().last().unwrap();
        assert!(!invoke_v1.contains("--proof-facts"), "{invoke_v1}");
        assert!(!invoke_v1.contains("--auto-proof-facts"), "{invoke_v1}");

        // Freshly SMT-proved internal `auto_proof_facts` IS staged via `--auto-proof-facts`
        // for `mir_sha256` format-2 binding inside `rattle-build.sh`.
        let auto_build = Build {
            auto_proof_facts: Some("format 1\nno_overflow main\ninbounds_proj main\n"),
            ..build
        };
        let remote_auto = auto_build
            .remote_build_on(BuildHost::unused(), "2021", false)
            .unwrap();
        let invoke_auto = remote_auto.script.lines().last().unwrap();
        assert!(
            invoke_auto.contains("--auto-proof-facts \"$dir/auto-proof.pfacts\""),
            "{invoke_auto}"
        );
        assert!(!invoke_auto.contains("--proof-facts"), "{invoke_auto}");

        // Format 2 sibling `.pfacts` IS staged and forwarded via `--proof-facts`.
        let digest = "a".repeat(64);
        std::fs::write(
            &pfacts,
            format!("format 2\nbind sample::main mir_sha256 {digest}\nno_overflow sample::main\n"),
        )
        .unwrap();
        let remote_v2 = build.remote_build_on(BuildHost::unused(), "2021", false).unwrap();
        let invoke_v2 = remote_v2.script.lines().last().unwrap();
        assert!(
            invoke_v2.contains("--proof-facts \"$dir/proof-0.pfacts\""),
            "{invoke_v2}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
