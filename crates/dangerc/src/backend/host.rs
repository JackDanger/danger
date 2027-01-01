//! Resolve Rattle once, before reading or transferring any project files.
//! An explicit remote shell owns its configuration. Never echo the command
//! (it can contain credentials) or look for executables in the input project.
use super::locations::Locations;
use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

pub(crate) struct BuildHost {
    shell: String,
    environment: Vec<(&'static str, PathBuf)>,
    pub(crate) place: String,
    locations: Option<Locations>,
}

#[cfg(test)]
impl BuildHost {
    /// One that never builds, for a test of what it would be sent.
    pub(crate) fn unused() -> Self {
        BuildHost { shell: "false".into(), environment: Vec::new(), place: "nowhere".into(), locations: None }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct LocalToolchain {
    pub(crate) rattle: PathBuf,
    pub(crate) sources: PathBuf,
    pub(crate) mir_cache: PathBuf,
}

#[derive(Clone, Copy)]
pub(crate) enum Capture {
    /// Collect an artifact or final checker report and stream diagnostics.
    Stdout,
    /// A program running remotely owns both streams.
    Stream,
    /// Compare a checker's result with its expected verdict.
    Both,
}

fn configured(name: &str) -> Option<PathBuf> {
    env::var_os(name)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

pub(crate) fn executable(file: &Path) -> bool {
    let Ok(meta) = file.metadata() else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o111 != 0
    }
    #[cfg(not(unix))]
    true
}

impl BuildHost {
    pub(crate) fn is_local() -> bool {
        env::var("DANGER_BUILD_HOST").map_or(true, |shell| shell.trim().is_empty())
    }

    /// The danger binary itself runs on AArch64 Linux, where the in-repo
    /// x86-64 `build/rattle` and `build/fast/rattle` binaries cannot execute;
    /// compiler discovery prefers the native `build/aarch64/rattle` first.
    pub(crate) fn is_aarch64_linux() -> bool {
        cfg!(all(target_os = "linux", target_arch = "aarch64"))
    }

    /// An executable compiler already built in a Rattle checkout. On AArch64
    /// Linux the x86-64 `build/rattle` and `build/fast/rattle` cannot run, so
    /// the native `build/aarch64/rattle` is preferred and the x86-64 pair
    /// remains the only option otherwise.
    pub(crate) fn built_compiler(sources: &Path) -> Option<PathBuf> {
        if Self::is_aarch64_linux() {
            let native = sources.join("build/aarch64/rattle");
            if executable(&native) {
                return Some(native);
            }
        }
        [
            sources.join("build/rattle"),
            sources.join("build/fast/rattle"),
        ]
        .into_iter()
        .find(|p| executable(p))
    }

    pub(crate) fn local_toolchain(&self) -> Option<LocalToolchain> {
        if !Self::is_local() {
            return None;
        }
        let lookup = |key: &str| {
            self.environment
                .iter()
                .find(|(k, _)| *k == key)
                .map(|(_, path)| path.clone())
                .or_else(|| configured(key))
        };
        let rattle = lookup("RATTLE")?;
        let sources = lookup("RATTLE_SOURCES")?;
        if !executable(&rattle) || !sources.join("library/core/src/lib.rt").is_file() {
            return None;
        }
        let mir_cache = configured("MIR_CACHE")
            .or_else(|| lookup("MIR_CACHE"))
            .or_else(|| configured("DANGER_FORK_ROOT").map(|p| p.join("mir")))
            .or_else(|| crate::home::Home::find().ok().map(|h| h.work.join("mir")))?;
        Some(LocalToolchain {
            rattle,
            sources,
            mir_cache,
        })
    }

    pub(crate) fn description(&self, backend: Option<super::Backend>) -> Result<String, String> {
        let lookup = |key: &str| {
            self.environment
                .iter()
                .find(|(k, _)| *k == key)
                .map(|(_, path)| path.clone())
                .or_else(|| configured(key))
        };
        let Some(path) = self
            .environment
            .iter()
            .find(|(key, _)| *key == "RATTLE")
            .map(|(_, path)| path)
        else {
            return Ok("DANGER_BUILD_HOST is set (remote tools not probed).".into());
        };
        if backend == Some(super::Backend::Llvm) {
            let candidates = [
                lookup("MIR_LLVM"),
                configured("DANGER_FORK_ROOT").map(|p| p.join("mir-llvm")),
                configured("DANGER_FORK_ROOT").map(|p| p.join("rattle/rattle/tools/mir-llvm")),
                lookup("RATTLE_SOURCES").map(|p| p.join("tools/mir-llvm")),
                crate::home::Home::find()
                    .ok()
                    .map(|h| h.root.join("rattle/rattle/tools/mir-llvm")),
            ];
            let has_mir_llvm = candidates.into_iter().flatten().any(|p| {
                executable(&p.join("target/release/mir-llvm")) && executable(&p.join("compile.sh"))
            });
            if !has_mir_llvm {
                return Err(
                    "LLVM needs a built mir-llvm. Run `scripts/build-toolchain.sh` or set MIR_LLVM to tools/mir-llvm."
                        .into(),
                );
            }
        }
        Ok(path.display().to_string())
    }

    /// Only requested probes contact the host. No sources or user-provided
    /// flags are sent. Ignore extraneous shell output, including possible
    /// credentials or connection strings in a host's startup diagnostics.
    pub(crate) fn probe(&self, backend: Option<super::Backend>) -> Result<String, String> {
        let script = r#"set -eu
fork_root=${DANGER_FORK_ROOT:-$HOME/danger-fork}
rattle=${RATTLE:-$fork_root/rattle/rattle/build/rattle}
sources=${RATTLE_SOURCES:-$fork_root/rattle/rattle}
if [[ -n ${MIR_LLVM:-} ]]; then
  mir_llvm=$MIR_LLVM
elif [[ -x $fork_root/mir-llvm/target/release/mir-llvm ]]; then
  mir_llvm=$fork_root/mir-llvm
elif [[ -x $sources/tools/mir-llvm/target/release/mir-llvm ]]; then
  mir_llvm=$sources/tools/mir-llvm
else
  mir_llvm=$fork_root/mir-llvm
fi
fail_probe() { printf 'danger-probe %s\n' "$1"; exit 2; }
host_os=$(uname -s)
[[ $host_os == Linux || $host_os == Darwin ]] || fail_probe os
[[ -x $rattle ]] || fail_probe compiler
for tool in tar base64 mktemp; do command -v "$tool" >/dev/null || fail_probe tools; done
if command -v sha256sum >/dev/null 2>&1; then
  hash256() { sha256sum; }
elif command -v shasum >/dev/null 2>&1; then
  hash256() { shasum -a 256; }
else
  fail_probe tools
fi
if [[ ! -f $sources/library/core/src/lib.rt || ! -f $sources/library/std/src/lib.rt ]]; then
  toolchain=$(hash256 <"$rattle" | cut -c1-16)
  [[ -s ${MIR_CACHE:-$fork_root/mir}/$toolchain/debug/std/std.rtm ]] || fail_probe library
fi
help=$("$rattle" --help 2>&1 || true)
if [[ $help != *--library-crates* ]]; then
  if [[ $host_os == Darwin ]]; then fail_probe darwin-incompatible; else fail_probe incompatible; fi
fi
if [[ $host_os == Darwin && $help != *arm64-macos* && $help != *arm64-link* && $help != *--target* ]]; then
  fail_probe darwin-target
fi
printf 'danger-probe ready\n'
if [[ $host_os == Darwin ]]; then
  printf 'danger-probe os-darwin\n'
else
  printf 'danger-probe os-linux\n'
fi
[[ $help != *--target* && $help != *arm64-link* ]] || printf 'danger-probe arm64\n'
[[ $help != *arm64-macos* ]] || printf 'danger-probe arm64-macos\n'
[[ $help != *--explore* ]] || printf 'danger-probe explorer\n'
[[ $help != *--danger-model* ]] || printf 'danger-probe models\n'
if [[ -x $mir_llvm/target/release/mir-llvm && -x $mir_llvm/compile.sh ]]; then
  clang_ok=
  if [[ -n ${CLANG:-} ]]; then
    command -v "$CLANG" >/dev/null && clang_ok=1
  else
    for cand in clang-19 clang-20 clang-18 clang; do
      if command -v "$cand" >/dev/null; then clang_ok=1; break; fi
    done
  fi
  lld_ok=
  for cand in ld.lld ld.lld-19 ld.lld-20 ld.lld-18; do
    if command -v "$cand" >/dev/null; then lld_ok=1; break; fi
  done
  if [[ -n $clang_ok && -n $lld_ok ]]; then
    printf 'danger-probe llvm\n'
  fi
fi
kit=${RATTLE_PROOFS:-${RATTLE_PROOFS_ROOT:-$fork_root/proofs}/current-release}
if [[ -s $kit/linux_logic.list && -x $kit/rattle ]]; then printf 'danger-probe proof-kit\n'; fi
"#;
        let output = self.run(script.to_owned(), Capture::Both)?;
        let text = String::from_utf8_lossy(&output.stdout);
        let features: Vec<&str> = text
            .lines()
            .filter_map(|l| l.strip_prefix("danger-probe "))
            .collect();
        if !output.status.success() || !features.contains(&"ready") {
            return Err(match features.first().copied() {
                Some("os") => "Rattle builds need a Linux or macOS host. Set DANGER_BUILD_HOST to a Linux shell.",
                Some("compiler") => "No Rattle compiler found on the build host. Set RATTLE to the executable.",
                Some("darwin-incompatible") => "The configured Rattle compiler cannot run on macOS (it may be a Linux binary). Use a native macOS ARM64 Rattle compiler or set DANGER_BUILD_HOST to a Linux shell.",
                Some("darwin-target") => "The configured Rattle compiler on macOS does not support arm64-macos / --target. Use a macOS ARM64 Rattle compiler or set DANGER_BUILD_HOST to a Linux shell.",
                Some("incompatible") => "The compiler did not run or recognize --help. Check RATTLE and the host architecture.",
                Some("library") => "Missing Rattle standard library. Set RATTLE_SOURCES to the matching rattle/ directory on the build host.",
                Some("tools") => "The build host needs tar, base64, mktemp, and sha256sum or shasum.",
                _ => "Could not probe Rattle. Check that the configured build host accepts a Bash script on stdin.",
            }.into());
        }
        if backend == Some(super::Backend::Llvm) && !features.contains(&"llvm") {
            return Err(
                "The build host needs a built MIR_LLVM, clang-19 and lld for --backend llvm."
                    .into(),
            );
        }
        let is_darwin = features.contains(&"os-darwin");
        let mut capabilities = vec![if is_darwin {
            if features.contains(&"arm64-macos") || features.contains(&"arm64") {
                "macOS ARM64 compiler"
            } else {
                "macOS compiler"
            }
        } else {
            "Linux compiler"
        }];
        if !is_darwin && features.contains(&"arm64") {
            capabilities.push("ARM64 target");
        }
        for (feature, label) in [
            ("explorer", "MIR explorer"),
            ("models", ".dg models"),
            ("llvm", "LLVM"),
            ("proof-kit", "release proof kit present"),
        ] {
            if features.contains(&feature) {
                capabilities.push(label);
            }
        }
        let mut summary = capabilities.join(", ");
        let mut missing = Vec::new();
        if !features.contains(&"proof-kit") && (is_darwin || features.contains(&"os-linux")) {
            missing.push("unproved only");
        }
        if !features.contains(&"explorer") && (is_darwin || features.contains(&"os-linux")) {
            missing.push("no --explore");
        }
        if !features.contains(&"models") && (is_darwin || features.contains(&"os-linux")) {
            missing.push("no --danger-model");
        }
        if !missing.is_empty() {
            summary.push_str(&format!(" ({})", missing.join(", ")));
        }
        Ok(summary)
    }

    fn from_toolchain(root: &Path, work: &Path) -> Result<Self, String> {
        let compiler = root.join("bin/rattle");
        if !executable(&compiler) {
            return Err(format!(
                "no executable at {}.\n  Set DANGER_TOOLCHAIN to a toolchain directory containing bin/rattle, or unset it.",
                compiler.display()
            ));
        }
        let has_sources = root.join("rattle/library/core/src/lib.rt").is_file();
        let has_prebuilt_mir = root.join("mir").is_dir();
        let mut environment = vec![
            ("RATTLE", compiler),
            ("RATTLE_SOURCES", root.join("rattle")),
            (
                "RATTLE_LIBRARY",
                if has_sources {
                    PathBuf::new()
                } else {
                    root.join("no-bazel-library")
                },
            ),
            (
                "MIR_CACHE",
                if has_prebuilt_mir {
                    root.join("mir")
                } else {
                    work.join("mir")
                },
            ),
            ("RATTLE_PROOFS_ROOT", root.join("proofs")),
            ("RATTLE_VERDICTS", work.join("verdicts")),
            ("DANGER_BUILD_DIR", work.join("build")),
        ];
        let bundled_mir_llvm = root.join("mir-llvm");
        if bundled_mir_llvm.join("target/release/mir-llvm").is_file()
            || configured("MIR_LLVM").is_none()
        {
            environment.push(("MIR_LLVM", bundled_mir_llvm));
        }
        Ok(Self::local(root, environment))
    }

    fn discover_user_toolchain(home_dir: Option<&Path>, work: &Path, target: &str) -> Result<Option<Self>, String> {
        let Some(home_dir) = home_dir else {
            return Ok(None);
        };
        let Some(root) = crate::cli::toolchain::installed_dir_in(home_dir, target) else {
            return Ok(None);
        };
        Self::from_toolchain(&root, work).map(Some)
    }

    pub(crate) fn choose() -> Result<Self, String> {
        if let Ok(shell) = env::var("DANGER_BUILD_HOST") {
            if !shell.trim().is_empty() {
                return Ok(Self {
                    place: "on DANGER_BUILD_HOST".into(),
                    shell,
                    environment: Vec::new(),
                    locations: None,
                });
            }
        }
        let home = crate::home::Home::find()?;
        if let Some(root) = home.toolchain {
            return Self::from_toolchain(&root, &home.work);
        }

        // A bootstrapped checkout is also usable directly. Accept the repository
        // root or its rattle/ subdirectory, and allow the fast-loop compiler.
        let fork = configured("DANGER_FORK_ROOT");
        if fork.is_none()
            && configured("RATTLE").is_none()
            && configured("RATTLE_SOURCES").is_none()
        {
            let user_home = crate::cli::toolchain::user_home_dir();
            if let Some(host) = Self::discover_user_toolchain(
                user_home.as_deref(),
                &home.work,
                crate::cli::toolchain::host_target(),
            )? {
                return Ok(host);
            }
        }
        let in_repo_sources = home.root.join("rattle/rattle");
        let in_repo_compiler = || Self::built_compiler(&in_repo_sources);
        let compiler = configured("RATTLE").or_else(|| {
            // Accept a normal Rattle installation on PATH when it resolves
            // to the same checkout as its library. Never guess a library
            // for a wrapper, execute a discovery command or search ".".
            if fork.is_some() || configured("RATTLE_SOURCES").is_some() {
                return None;
            }
            let from_path = env::var_os("PATH").and_then(|paths| {
                env::split_paths(&paths)
                    .filter(|dir| dir.is_absolute())
                    .map(|dir| dir.join("rattle"))
                    .find(|file| executable(file))
            });
            from_path.or_else(in_repo_compiler)
        });
        let sources = configured("RATTLE_SOURCES")
            .or_else(|| fork.as_ref().map(|p| p.join("rattle/rattle")))
            .or_else(|| {
                let file = compiler.as_ref()?.canonicalize().ok()?;
                file.ancestors()
                    .find(|p| p.join("library/core/src/lib.rt").is_file())
                    .map(Path::to_owned)
            });
        let Some(mut sources) = sources else {
            return Err("Rattle is not configured. The standard Danger install includes the Rust backend.\n  Install a prebuilt toolchain with `danger toolchain install`, or set RATTLE and RATTLE_SOURCES.\n  For a remote Linux host, set DANGER_BUILD_HOST='ssh HOST bash -s'.\n  Run `danger doctor` for setup details.".into());
        };
        if sources.join("rattle/library/core/src/lib.rt").is_file() {
            sources.push("rattle");
        }
        if !sources.join("library/core/src/lib.rt").is_file() {
            return Err(format!("{} has no library/core/src/lib.rt. Set RATTLE_SOURCES to the checkout's rattle directory.",sources.display()));
        }
        let sources = sources
            .canonicalize()
            .map_err(|e| format!("cannot open {}: {e}", sources.display()))?;
        let compiler = compiler.unwrap_or_else(|| {
            Self::built_compiler(&sources).unwrap_or_else(|| sources.join("build/rattle"))
        });
        if !executable(&compiler) {
            return Err(format!(
                "no Rattle compiler at {}. Set RATTLE to the built compiler binary.",
                compiler.display()
            ));
        }
        let mut environment = vec![
            (
                "RATTLE",
                compiler.canonicalize().map_err(|e| e.to_string())?,
            ),
            ("RATTLE_SOURCES", sources.clone()),
        ];
        let default_mir_llvm = fork
            .as_ref()
            .map(|p| p.join("mir-llvm"))
            .filter(|p| executable(&p.join("target/release/mir-llvm")))
            .unwrap_or_else(|| sources.join("tools/mir-llvm"));
        if configured("MIR_LLVM").is_none()
            && (fork.is_none() || default_mir_llvm.join("compile.sh").is_file())
        {
            environment.push(("MIR_LLVM", default_mir_llvm));
        }
        if fork.is_none() {
            for (key, path) in [
                ("MIR_CACHE", home.work.join("mir")),
                ("DANGER_BUILD_DIR", home.work.join("build")),
                ("RATTLE_VERDICTS", home.work.join("verdicts")),
            ] {
                if configured(key).is_none() {
                    environment.push((key, path));
                }
            }
        }
        Ok(Self::local(&sources, environment))
    }

    fn local(root: &Path, environment: Vec<(&'static str, PathBuf)>) -> Self {
        Self {
            shell: "bash -s".into(),
            environment,
            locations: None,
            place: format!("with the toolchain in {}", root.display()),
        }
    }

    pub(super) fn with_locations(mut self, locations: Locations) -> Self {
        self.locations = Some(locations);
        self
    }

    pub(crate) fn with_packages(
        self,
        stem: &str,
        prepared: Option<PathBuf>,
        origins: std::collections::HashMap<String, PathBuf>,
    ) -> Self {
        self.with_locations(Locations::cargo(stem, prepared, origins))
    }

    pub(super) fn translate_case(&self, text: &mut String) {
        if let Some(locations) = &self.locations {
            let mut bytes = std::mem::take(text).into_bytes();
            locations.rewrite(&mut bytes);
            // Every replacement is a UTF-8 string. Unchanged bytes come
            // from the complete lines of the original String.
            *text = String::from_utf8(bytes).expect("translated diagnostics are UTF-8");
        }
    }

    pub(crate) fn run(&self, script: String, capture: Capture) -> Result<Output, String> {
        // Only the user's configured host command goes through the local
        // shell. Send sources, executable arguments and the Bash script on
        // stdin so a Windows client needs neither Git Bash nor WSL.
        #[cfg(not(windows))]
        let mut command = {
            let mut c = Command::new("sh");
            c.arg("-c").arg(&self.shell);
            c
        };
        #[cfg(windows)]
        let mut command = {
            use std::os::windows::process::CommandExt;
            let mut c = Command::new("cmd.exe");
            c.args(["/D", "/S", "/C"])
                .raw_arg(format!("\"{}\"", self.shell));
            c
        };
        command
            .envs(self.environment.iter().map(|(k, v)| (*k, v)))
            .stdin(Stdio::piped());
        match capture {
            Capture::Stdout => {
                command.stdout(Stdio::piped());
            }
            Capture::Both => {
                command.stdout(Stdio::piped()).stderr(Stdio::piped());
            }
            Capture::Stream => {}
        }
        let translate_stream = self.locations.is_some() && !matches!(capture, Capture::Both);
        if translate_stream {
            command.stderr(Stdio::piped());
        }
        let mut child = command
            .spawn()
            .map_err(|e| format!("cannot start the shell for Rattle {}: {e}", self.place))?;
        let mut stdin = child
            .stdin
            .take()
            .ok_or("the build shell has no standard input")?;
        // Read stdout while the host consumes the script. A full pipe in either
        // direction must not deadlock large source trees or long diagnostics.
        let writer = std::thread::spawn(move || stdin.write_all(script.as_bytes()));
        let reader = if translate_stream {
            self.locations
                .clone()
                .zip(child.stderr.take())
                .map(|(locations, stderr)| {
                    std::thread::spawn(move || locations.stream(stderr, std::io::stderr()))
                })
        } else {
            None
        };
        let mut output = child
            .wait_with_output()
            .map_err(|e| format!("build shell failed {}: {e}", self.place))?;
        if let Some(reader) = reader {
            reader
                .join()
                .map_err(|_| "reading compiler diagnostics failed")?
                .map_err(|e| format!("cannot show compiler diagnostics: {e}"))?;
        } else if let Some(locations) = &self.locations {
            locations.rewrite(&mut output.stderr);
        }
        let sent = writer
            .join()
            .map_err(|_| "sending the build script failed")?;
        if output.status.success() {
            sent.map_err(|e| format!("cannot send the build script {}: {e}", self.place))?;
        }
        Ok(output)
    }

    pub(crate) fn build(&self, script: String, description: &str) -> Result<Vec<u8>, String> {
        let out = self.run(script, Capture::Stdout)?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            if let Some(hint) = Self::stale_toolchain_diagnostic(&stderr) {
                return Err(format!(
                    "{description} failed {} ({}).\n{hint}",
                    self.place, out.status
                ));
            }
            return Err(format!(
                "{description} failed {} ({}). See the diagnostic above.",
                self.place, out.status
            ));
        }
        if out.stdout.is_empty() {
            return Err(format!("{description} returned no artifact {}. Run `danger doctor` to check the toolchain.",self.place));
        }
        Ok(out.stdout)
    }

    /// Detects when an older installed Rattle compiler fails to parse newer `library/core`
    /// attributes (such as `#[dst_form(...)]`) from a newer checkout.
    pub(crate) fn stale_toolchain_diagnostic(stderr: &str) -> Option<String> {
        let mentions_core = stderr.contains("library/core/") || stderr.contains("library\\core\\");
        let unknown_core_attr = stderr.contains("unknown attribute")
            || stderr.contains("cannot find attribute")
            || stderr.contains("dst_form");
        if mentions_core && unknown_core_attr {
            Some(
                "hint: the installed Rattle compiler lags this checkout's `library/core` (e.g., missing `#[dst_form]` support). Refresh the toolchain with `scripts/build-toolchain.sh` or set `RATTLE` and `RATTLE_SOURCES` to matching versions."
                    .into(),
            )
        } else {
            None
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::BuildHost;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::path::{Path, PathBuf};

    fn fake_host(shell: &str) -> BuildHost {
        BuildHost {
            shell: shell.into(),
            environment: Vec::new(),
            place: "on test host".into(),
            locations: None,
        }
    }

    fn make_exec(path: &Path) {
        if let Some(p) = path.parent() {
            fs::create_dir_all(p).unwrap();
        }
        fs::write(path, b"#!/bin/sh\n").unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    #[test]
    fn probe_reports_macos_arm64_and_missing_fork_capabilities() {
        let host = fake_host(
            "cat >/dev/null; printf 'danger-probe ready\\ndanger-probe os-darwin\\ndanger-probe arm64\\ndanger-probe arm64-macos\\n'",
        );
        let summary = host.probe(Some(super::super::Backend::RattleO3)).unwrap();
        assert!(summary.contains("macOS ARM64 compiler"), "got: {summary}");
        assert!(summary.contains("unproved only"), "got: {summary}");
        assert!(summary.contains("no --explore"), "got: {summary}");
        assert!(summary.contains("no --danger-model"), "got: {summary}");
    }

    #[test]
    fn probe_explains_darwin_incompatible_rattle_clearly() {
        let host = fake_host("cat >/dev/null; printf 'danger-probe darwin-incompatible\\n'; exit 2");
        let err = host.probe(Some(super::super::Backend::Rattle)).unwrap_err();
        assert!(err.contains("cannot run on macOS"), "got: {err}");
        assert!(err.contains("DANGER_BUILD_HOST"), "got: {err}");
    }

    #[test]
    fn discover_user_toolchain_auto_discovers_source_bearing_toolchain() {
        let root = std::env::temp_dir().join(format!(
            "danger-host-discover-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&root);
        let target = "x86_64-unknown-linux-gnu";
        let work = root.join("work");
        assert!(BuildHost::discover_user_toolchain(Some(&root), &work, target)
            .unwrap()
            .is_none());

        let tc = root.join(".danger/toolchain").join(target);
        make_exec(&tc.join("bin/rattle"));
        fs::create_dir_all(tc.join("rattle/library/core/src")).unwrap();
        fs::write(tc.join("rattle/library/core/src/lib.rt"), "// core\n").unwrap();
        make_exec(&tc.join("mir-llvm/target/release/mir-llvm"));
        make_exec(&tc.join("mir-llvm/compile.sh"));

        let host = BuildHost::discover_user_toolchain(Some(&root), &work, target)
            .unwrap()
            .expect("expected user toolchain to be discovered");
        let env_val = |k: &str| {
            host.environment
                .iter()
                .find(|(key, _)| *key == k)
                .map(|(_, v)| v.clone())
        };
        assert_eq!(env_val("RATTLE"), Some(tc.join("bin/rattle")));
        assert_eq!(env_val("RATTLE_SOURCES"), Some(tc.join("rattle")));
        assert_eq!(env_val("RATTLE_LIBRARY"), Some(PathBuf::new()));
        assert_eq!(env_val("MIR_CACHE"), Some(work.join("mir")));
        assert_eq!(env_val("MIR_LLVM"), Some(tc.join("mir-llvm")));
        assert!(host
            .description(Some(super::super::Backend::Llvm))
            .unwrap()
            .ends_with("bin/rattle"));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn from_toolchain_preserves_prebuilt_mir_layout_without_sources() {
        let root = std::env::temp_dir().join(format!(
            "danger-host-prebuilt-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&root);
        let work = root.join("work");
        let tc = root.join("tc");
        make_exec(&tc.join("bin/rattle"));
        fs::create_dir_all(tc.join("mir")).unwrap();

        let host = BuildHost::from_toolchain(&tc, &work).unwrap();
        let env_val = |k: &str| {
            host.environment
                .iter()
                .find(|(key, _)| *key == k)
                .map(|(_, v)| v.clone())
        };
        assert_eq!(env_val("RATTLE_LIBRARY"), Some(tc.join("no-bazel-library")));
        assert_eq!(env_val("MIR_CACHE"), Some(tc.join("mir")));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn stale_toolchain_diagnostic_flags_core_unknown_attribute_only() {
        let core_err = "error: unknown attribute\n  --> /repo/rattle/library/core/src/convert/references.rt:12:3\n   |\n12 | #[dst_form(AsCustomDst)]\n";
        let hint = BuildHost::stale_toolchain_diagnostic(core_err)
            .expect("expected stale-toolchain diagnostic for library/core #[dst_form]");
        assert!(hint.contains("lags this checkout's `library/core`"), "got: {hint}");
        assert!(hint.contains("build-toolchain.sh"), "got: {hint}");

        let user_err = "error: unknown attribute\n  --> src/main.rs:3:3\n   |\n3 | #[bogus_attr]\n";
        assert!(
            BuildHost::stale_toolchain_diagnostic(user_err).is_none(),
            "ordinary user unknown-attribute error must not trigger stale-toolchain hint"
        );
    }

    #[test]
    fn built_compiler_prefers_native_aarch64_then_the_x86_64_builds() {
        let root = std::env::temp_dir().join(format!("danger-host-built-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let sources = root.join("rattle");
        make_exec(&sources.join("build/rattle"));
        make_exec(&sources.join("build/fast/rattle"));
        make_exec(&sources.join("build/aarch64/rattle"));
        let expected = if BuildHost::is_aarch64_linux() {
            "build/aarch64/rattle"
        } else {
            "build/rattle"
        };
        let found = BuildHost::built_compiler(&sources).expect("found a built compiler");
        assert!(found.ends_with(expected), "got: {}", found.display());

        // Without a native build the x86-64 compilers stay the only option.
        fs::remove_file(sources.join("build/aarch64/rattle")).unwrap();
        let found = BuildHost::built_compiler(&sources).expect("found a built compiler");
        assert!(found.ends_with("build/rattle"), "got: {}", found.display());
        fs::remove_file(sources.join("build/rattle")).unwrap();
        let found = BuildHost::built_compiler(&sources).expect("found a built compiler");
        assert!(
            found.ends_with("build/fast/rattle"),
            "got: {}",
            found.display()
        );
        let _ = fs::remove_dir_all(&root);
    }
}
