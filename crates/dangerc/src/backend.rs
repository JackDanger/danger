use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

const BUILD_SCRIPT: &str = include_str!("../../../scripts/rattle-build.sh");
const VERDICT_SCRIPT: &str = include_str!("../../../scripts/rattle-verdict.sh");
const END_OF_TEXT: &str = "__DANGER_END_OF_TEXT__";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Backend {
    Rustc,
    Rattle,
    RattleO3,
    Llvm,
}

impl Backend {
    pub fn parse(name: &str) -> Result<Backend, String> {
        match name {
            "rustc" => Ok(Backend::Rustc),
            "rattle" => Ok(Backend::Rattle),
            "rattle-o3" => Ok(Backend::RattleO3),
            "llvm" => Ok(Backend::Llvm),
            other => Err(format!("no back end {other}: use rustc, rattle, rattle-o3 or llvm")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Backend::Rustc => "rustc",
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
            "prototype" => Ok(Explorer::Prototype),
            "mir" => Ok(Explorer::Mir),
            other => Err(format!("no explorer {other}: use prototype or mir")),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    X86_64,
    Aarch64,
}

impl Target {
    pub fn parse(name: &str) -> Result<Target, String> {
        match name {
            "x86_64" | "x86-64" => Ok(Target::X86_64),
            "aarch64" | "arm64" => Ok(Target::Aarch64),
            other => Err(format!("no target {other}: use x86_64 or aarch64")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Target::X86_64 => "x86_64",
            Target::Aarch64 => "aarch64",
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

/// One native build of a single-file program (or a Rattle crate directory with sibling modules and proofs/).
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
    /// The processor the code may assume, or the back end's default.
    pub target_cpu: Option<&'a str>,
    /// Rattle proves the program safe before the build, and a failed proof fails it.
    pub verdict: bool,
    pub output: &'a Path,
}

/// A release build for x86-64 with a Rattle or LLVM back end, whose executable is compiled from the
/// MIR that the verdict proved, carries a verdict unless `--unproved` says otherwise.
pub fn verdict_by_default(backend: Backend, target: Target, release: bool) -> bool {
    release && target == Target::X86_64 && backend != Backend::Rustc
}

impl Build<'_> {
    pub fn run(&self) -> Result<(), String> {
        if self.target == Target::Aarch64 && matches!(self.backend, Backend::Rattle | Backend::RattleO3) {
            return Err(format!("the {} back end builds for x86-64 only; AArch64 needs --backend llvm", self.backend.name()));
        }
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
        if self.backend == Backend::Rustc && self.source.extension().is_some_and(|e| e == "rt") {
            return Err("rustc cannot compile Rattle (.rt) programs; use --backend rattle, --backend rattle-o3, or --backend llvm".to_string());
        }
        if let Some(dir) = self.output.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        }
        let started = Instant::now();
        match self.backend {
            Backend::Rustc => self.rustc()?,
            _ => self.on_build_host()?,
        }
        eprintln!("danger: {} back end {:.2} s", self.describe(), started.elapsed().as_secs_f64());
        Ok(())
    }

    fn describe(&self) -> String {
        let target = match self.target {
            Target::X86_64 => "",
            Target::Aarch64 => " aarch64",
        };
        let proof = if self.verdict { " with a verdict" } else { "" };
        format!("{}{target}{proof}", self.backend.name())
    }

    fn rustc(&self) -> Result<(), String> {
        let mut rustc = Command::new("rustc");
        let checks = if self.release { "off" } else { "on" };
        rustc.args(["--edition", "2021", "-O", "-C", "strip=debuginfo", "--crate-name", self.crate_name]);
        rustc.arg("-C").arg(format!("overflow-checks={checks}")).arg("-C").arg(format!("debug-assertions={checks}"));
        if let Some(cpu) = self.target_cpu {
            rustc.arg("-C").arg(format!("target-cpu={cpu}"));
        }
        rustc.arg("-o");
        rustc.arg(self.output).arg(self.source);
        for v in self.variants {
            rustc.arg("--cfg").arg(format!("feature=\"{v}\""));
        }
        let status = rustc.status().map_err(|e| format!("cannot run rustc: {e}"))?;
        if !status.success() {
            return Err(format!("rustc rejected the generated program {}", self.source.display()));
        }
        Ok(())
    }

    /// Sends the program (or crate directory) and `scripts/rattle-build.sh` to the build host's
    /// shell, which builds it there and writes the executable to standard output.
    fn on_build_host(&self) -> Result<(), String> {
        let features: String = self.variants.iter().map(|v| format!(" --feature {v}")).collect();
        let release = if self.release { " --release" } else { "" };
        let cpu = match self.target_cpu {
            Some(cpu) if cpu.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.') => format!(" --target-cpu {cpu}"),
            Some(cpu) => return Err(format!("no target CPU {cpu}")),
            None => String::new(),
        };
        let proof = if self.verdict { "-verdict" } else { "" };
        let name = self.crate_name;
        let build_dir = format!("$builds/{name}-{}-{}{}{proof}.XXXXXX", self.backend.name(), self.target.name(), release.replace(" --", "-"));
        let mut script = format!(
            "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"{build_dir}\")\n\
             trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
             cat > \"$dir/rattle-build.sh\" <<'{END_OF_TEXT}'\n{BUILD_SCRIPT}{END_OF_TEXT}\n\
             cat > \"$dir/rattle-verdict.sh\" <<'{END_OF_TEXT}'\n{VERDICT_SCRIPT}{END_OF_TEXT}\n"
        );
        let (remote_source, crate_dir_flag) = if let Some(root) = self.project_root {
            let rel = self.source.strip_prefix(root).map_err(|_| {
                format!("{} is not inside crate directory {}", self.source.display(), root.display())
            })?;
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            let encoded = pack_rattle_dir(root)?;
            script += &format!(
                "mkdir -p \"$dir/crate\"\nbase64 -d > \"$dir/crate.tar.gz\" <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n\
                 tar -C \"$dir/crate\" -xzf \"$dir/crate.tar.gz\"\n"
            );
            (format!("$dir/crate/{rel_str}"), " --crate-dir \"$dir/crate\"".to_string())
        } else {
            let program = std::fs::read_to_string(self.source).map_err(|e| format!("cannot read {}: {e}", self.source.display()))?;
            if program.contains(END_OF_TEXT) {
                return Err(format!("{} contains {END_OF_TEXT}, which ends the text sent to the build host", self.source.display()));
            }
            let ext = self.source.extension().and_then(|e| e.to_str()).unwrap_or("rs");
            script += &format!("cat > \"$dir/{name}.{ext}\" <<'{END_OF_TEXT}'\n{program}{END_OF_TEXT}\n");
            (format!("$dir/{name}.{ext}"), String::new())
        };
        let level = match self.backend {
            Backend::RattleO3 => " -O3".to_string(),
            Backend::Llvm => format!(" --llvm --target {}{cpu}", self.target.name()),
            _ => String::new(),
        };
        script += &if self.verdict {
            format!("bash \"$dir/rattle-verdict.sh\" --crate-name {name}{crate_dir_flag}{level}{release}{features} \"{remote_source}\" \"$dir/{name}\" >&2\n")
        } else {
            format!(
                "bash \"$dir/rattle-build.sh\" --backend {backend} --crate-name {name} --target {target}{release}{cpu}{features} \"{remote_source}\" \"$dir/{name}\" >&2\n",
                backend = self.backend.name(),
                target = self.target.name(),
            )
        };
        script += &format!("cat \"$dir/{name}\"\n");
        let host = BuildHost::choose()?;
        let mut command = Command::new("sh");
        command.arg("-c").arg(&host.shell).envs(host.environment.clone()).stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut shell = command.spawn().map_err(|e| format!("cannot start the build shell `{}`: {e}", host.shell))?;
        shell
            .stdin
            .take()
            .expect("stdin is piped")
            .write_all(script.as_bytes())
            .map_err(|e| format!("cannot send the build to `{}`: {e}", host.shell))?;
        let output = shell.wait_with_output().map_err(|e| format!("the build shell `{}` failed: {e}", host.shell))?;
        if !output.status.success() || output.stdout.is_empty() {
            return Err(format!(
                "the {} build of {} failed {}. The messages above are the toolchain's.\n  {}",
                self.describe(),
                self.source.display(),
                host.place,
                host.advice
            ));
        }
        write_executable(self.output, &output.stdout)
    }
}

/// The shell a fork build runs in: the shell `DANGER_BUILD_HOST` names, or else the toolchain that
/// `install.sh` unpacked, run here.
pub(crate) struct BuildHost {
    pub(crate) shell: String,
    pub(crate) environment: Vec<(String, PathBuf)>,
    pub(crate) place: String,
    pub(crate) advice: &'static str,
}

impl BuildHost {
    pub(crate) fn choose() -> Result<BuildHost, String> {
        if let Ok(shell) = std::env::var("DANGER_BUILD_HOST") {
            return Ok(BuildHost {
                place: format!("in DANGER_BUILD_HOST's shell `{shell}`"),
                shell,
                environment: Vec::new(),
                advice: "Check that the shell runs bash on a host with the fork's toolchain, or unset DANGER_BUILD_HOST to use the one install.sh unpacked.",
            });
        }
        let home = crate::home::Home::find()?;
        let Some(toolchain) = home.toolchain else {
            return Err("no fork toolchain found, so this danger cannot build with the rattle, rattle-o3 or llvm back end. \
                 Install one with install.sh and set DANGER_TOOLCHAIN to its lib/danger/toolchain, set DANGER_BUILD_HOST \
                 to a shell command that runs bash on a host that has one, or build with --backend rustc."
                .to_string());
        };
        if !toolchain.join("bin").join("rattle").is_file() {
            return Err(format!("the toolchain {} has no bin/rattle; reinstall it with install.sh", toolchain.display()));
        }
        let environment = vec![
            ("RATTLE".to_string(), toolchain.join("bin").join("rattle")),
            ("RATTLE_SOURCES".to_string(), toolchain.join("rattle")),
            ("RATTLE_LIBRARY".to_string(), toolchain.join("no-bazel-library")),
            ("MIR_LLVM".to_string(), toolchain.join("mir-llvm")),
            ("MIR_CACHE".to_string(), toolchain.join("mir")),
            ("RATTLE_PROOFS_ROOT".to_string(), toolchain.join("proofs")),
            ("RATTLE_VERDICTS".to_string(), home.work.join("verdicts")),
            ("DANGER_BUILD_DIR".to_string(), home.work.join("build")),
        ];
        Ok(BuildHost {
            shell: "bash -s".to_string(),
            environment,
            place: format!("with the toolchain in {}", toolchain.display()),
            advice: "The rattle back ends run on x86-64 Linux only, and llvm needs clang-19 and ld.lld on PATH. \
                     A verdict build fails when its proof fails; --unproved builds without one.",
        })
    }
}

pub fn write_executable(path: &Path, bytes: &[u8]) -> Result<(), String> {
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;
    let partial = PathBuf::from(format!("{}.partial", path.display()));
    std::fs::write(&partial, bytes).map_err(|e| format!("cannot write {}: {e}", partial.display()))?;
    #[cfg(unix)]
    std::fs::set_permissions(&partial, std::fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    std::fs::rename(&partial, path).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

/// Packs `.rt`, `.rs`, `.dg`, and `.antt` files from a Rattle crate directory into a base64-encoded
/// gzip tarball for the build host, skipping build outputs and VCS directories.
fn pack_rattle_dir(root: &Path) -> Result<String, String> {
    let mut files = Vec::new();
    collect_rattle_files(root, root, &mut files)?;
    if files.is_empty() {
        return Err(format!("{} contains no .rt, .rs, .dg or .antt files", root.display()));
    }
    files.sort();
    let mut tar = Command::new("tar");
    tar.arg("-C").arg(root).arg("-czf").arg("-");
    #[cfg(target_os = "macos")]
    tar.env("COPYFILE_DISABLE", "1");
    for rel in &files {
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

fn collect_rattle_files(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            if matches!(name, ".git" | "target" | "build") || name.starts_with("bazel-") {
                continue;
            }
            collect_rattle_files(root, &path, out)?;
        } else if path.extension().and_then(|e| e.to_str()).is_some_and(|e| matches!(e, "rt" | "rs" | "dg" | "antt")) {
            if let Ok(rel) = path.strip_prefix(root) {
                out.push(rel.to_path_buf());
            }
        }
    }
    Ok(())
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
    pub variants: &'a [String],
    pub model: Option<&'a str>,
    pub spec: Option<&'a str>,
    pub fine: bool,
    pub passthrough: &'a [String],
    /// When true, stream the explorer's output directly to stdout/stderr.
    pub stream: bool,
}

pub struct ExploreOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

fn shell_quote(word: &str) -> String {
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

fn validate_feature_name(kind: &str, name: &str) -> Result<(), String> {
    if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-')) {
        Ok(())
    } else {
        Err(format!("invalid {kind} name `{name}`"))
    }
}

impl Explore<'_> {
    pub fn run(&self) -> Result<ExploreOutput, String> {
        let script = self.build_script()?;
        let host = BuildHost::choose()?;
        let mut command = Command::new("sh");
        command.arg("-c").arg(&host.shell).envs(host.environment.clone()).stdin(Stdio::piped());
        if !self.stream {
            command.stdout(Stdio::piped()).stderr(Stdio::piped());
        }
        let mut shell = command.spawn().map_err(|e| format!("cannot start the build shell `{}`: {e}", host.shell))?;
        let mut input = shell.stdin.take().ok_or("the build shell has no standard input")?;
        let writer = std::thread::spawn(move || input.write_all(script.as_bytes()));
        let output = shell.wait_with_output().map_err(|e| format!("the build shell `{}` failed: {e}", host.shell))?;
        writer
            .join()
            .map_err(|_| "sending the model check failed".to_string())?
            .map_err(|e| format!("cannot send the model check to `{}`: {e}", host.shell))?;
        Ok(ExploreOutput {
            exit_code: output.status.code().unwrap_or(1),
            stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        })
    }

    pub(crate) fn build_script(&self) -> Result<String, String> {
        let name = self.crate_name;
        validate_feature_name("crate", name)?;
        let mut mir_flags = Vec::new();
        if self.danger_model {
            mir_flags.push("--danger-model".to_string());
            mir_flags.push("--edition".to_string());
            mir_flags.push(format!("{name}/2021"));
        }
        for v in self.variants {
            validate_feature_name("variant", v)?;
            mir_flags.push("--feature".to_string());
            mir_flags.push(format!("{name}/{v}"));
        }
        if let Some(m) = self.model {
            validate_feature_name("model", m)?;
            mir_flags.push("--feature".to_string());
            mir_flags.push(format!("{name}/{m}"));
        }
        if let Some(s) = self.spec {
            validate_feature_name("spec", s)?;
            mir_flags.push("--feature".to_string());
            mir_flags.push(format!("{name}/danger_spec_{s}"));
        }

        let mut no_liveness = false;
        let mut has_max_states = false;
        let mut has_no_model_heap = false;
        let mut has_fine = false;
        let mut extra = Vec::new();
        for arg in self.passthrough {
            if arg == "--no-liveness" {
                no_liveness = true;
                continue;
            }
            if arg == "--max-states" || arg.starts_with("--max-states=") {
                has_max_states = true;
            }
            if arg == "--no-model-heap" {
                has_no_model_heap = true;
            }
            if arg == "--fine" {
                has_fine = true;
            }
            extra.push(shell_quote(arg));
        }

        let mut defaults = Vec::new();
        if !has_no_model_heap {
            defaults.push("--model-heap".to_string());
        }
        if !has_max_states {
            defaults.push("--max-states".to_string());
            defaults.push("200000".to_string());
        }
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
             [ -x \"$rattle\" ] || {{ echo \"no Rattle compiler at $rattle: install the toolchain with install.sh, or set RATTLE\" >&2; exit 1; }}\n\
             crates=(core os access heap global alloc std)\n\
             crate_list=$(IFS=,; echo \"${{crates[*]}}\")\n\
             toolchain_inputs=(\"$rattle\")\n\
             [ ! -e \"$bazel_library/std/std.rti\" ] || toolchain_inputs+=(\"$bazel_library/std/std.rti\")\n\
             toolchain=$(cat \"${{toolchain_inputs[@]}}\" | sha256sum | cut -c1-16)\n\
             library=${{MIR_CACHE:-$fork_root/mir}}/$toolchain/debug\n\
             if [ -x \"$mir_llvm/library.sh\" ] && [ -e \"$bazel_library/std/std.rti\" ]; then\n\
               \"$mir_llvm/library.sh\" --rattle \"$rattle\" --sources \"$sources\" --library \"$bazel_library\" --mode debug --output \"$library\" 2>/dev/null || rm -rf \"$library\"\n\
             fi\n\
             if [ ! -s \"$library/std/std.rtm\" ]; then\n\
               mkdir -p \"$library\"\n\
               declare -A below_lib=([core]=\"\" [os]=\"core\" [access]=\"core os\" [heap]=\"core access os\" [global]=\"core\" [alloc]=\"core global\" [std]=\"core access alloc global heap os\")\n\
               for c in \"${{crates[@]}}\"; do\n\
                 mkdir -p \"$library/$c\"\n\
                 lib_ifaces=()\n\
                 for b in ${{below_lib[$c]}}; do\n\
                   lib_ifaces+=(--interface \"$library/$b/$b.rti\" --codegen-interface \"$library/$b/$b.rtc\")\n\
                 done\n\
                 lib_root=\"$sources/library/$c/src/lib.rt\"\n\
                 \"$rattle\" interface --library-crates \"$crate_list\" --crate-name \"$c\" \"${{lib_ifaces[@]}}\" --output \"$library/$c/$c.rti\" --codegen-output \"$library/$c/$c.rtc\" \"$lib_root\"\n\
                 \"$rattle\" mir --library-crates \"$crate_list\" --crate-name \"$c\" \"${{lib_ifaces[@]}}\" --output \"$library/$c/$c.rtm\" \"$lib_root\"\n\
               done\n\
             fi\n"
        );

        let remote_source = if let Some(root) = self.project_root {
            let rel = self.source.strip_prefix(root).map_err(|_| {
                format!("{} is not inside crate directory {}", self.source.display(), root.display())
            })?;
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            let encoded = pack_rattle_dir(root)?;
            script += &format!(
                "mkdir -p \"$dir/crate\"\nbase64 -d > \"$dir/crate.tar.gz\" <<'{END_OF_TEXT}'\n{encoded}{END_OF_TEXT}\n\
                 tar -C \"$dir/crate\" -xzf \"$dir/crate.tar.gz\"\n"
            );
            format!("$dir/crate/{rel_str}")
        } else {
            let program = std::fs::read_to_string(self.source).map_err(|e| format!("cannot read {}: {e}", self.source.display()))?;
            if program.contains(END_OF_TEXT) {
                return Err(format!("{} contains {END_OF_TEXT}, which ends the text sent to the build host", self.source.display()));
            }
            let ext = self.source.extension().and_then(|e| e.to_str()).unwrap_or(if self.danger_model { "dg" } else { "rt" });
            script += &format!("cat > \"$dir/{name}.{ext}\" <<'{END_OF_TEXT}'\n{program}\n{END_OF_TEXT}\n");
            format!("$dir/{name}.{ext}")
        };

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
             \"$rattle\" mir {mir_flags_str} --library-crates \"$crate_list\" --crate-name {name} \"${{library_interfaces[@]}}\" --output \"$out/{name}.rtm\" \"{remote_source}\"\n"
        );

        if self.danger_model {
            script += &format!(
                "\"$rattle\" interpret --explore --depth-first --max-states 64 --model-heap --crate-name {name} --output \"$out/{name}.start\" \"${{library_mir[@]}}\" \"$out/{name}.rtm\" > \"$out/{name}.run\" 2> \"$out/{name}.err\" < /dev/null || true\n\
                 explore_opts=$(sed -n 's/^danger: explore //p' \"$out/{name}.run\" \"$out/{name}.err\" | head -1)\n\
                 if ! \"$rattle\" --help 2>&1 | grep -q -- --daemon; then\n\
                   explore_opts=$(printf '%s\\n' \"$explore_opts\" | sed -E 's/--daemon [^ ]+//g')\n\
                 fi\n"
            );
            if no_liveness {
                script += "explore_opts=$(printf '%s\\n' \"$explore_opts\" | sed -E 's/--leads-to [^ ]+//g; s/--eventually-always [^ ]+//g')\n";
            }
            script += "read -r -a parsed_opts <<< \"$explore_opts\"\n";
        } else {
            script += "parsed_opts=()\n";
        }

        script += &format!(
            "exec \"$rattle\" interpret --explore {defaults_str} ${{parsed_opts[@]+\"${{parsed_opts[@]}}\"}} {extra_str} --crate-name {name} --output \"$out/{name}.end\" \"${{library_mir[@]}}\" \"$out/{name}.rtm\" < /dev/null\n"
        );
        Ok(script)
    }
}
