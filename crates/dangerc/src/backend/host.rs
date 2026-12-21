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

#[derive(Clone, Copy)]
pub(crate) enum Capture {
    /// A build returns its executable on stdout and streams diagnostics.
    Binary,
    /// Show a checker trace as it arrives.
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
            let ml = lookup("MIR_LLVM")
                .or_else(|| configured("DANGER_FORK_ROOT").map(|p| p.join("mir-llvm")));
            if !ml.is_some_and(|p| {
                executable(&p.join("target/release/mir-llvm")) && executable(&p.join("compile.sh"))
            }) {
                return Err(
                    "LLVM needs a built mir-llvm. Set MIR_LLVM to the tools/mir-llvm directory."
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
mir_llvm=${MIR_LLVM:-$fork_root/mir-llvm}
fail_probe() { printf 'danger-probe %s\n' "$1"; exit 2; }
[[ $(uname -s) == Linux ]] || fail_probe linux
[[ -x $rattle ]] || fail_probe compiler
for tool in tar base64 sha256sum mktemp; do command -v "$tool" >/dev/null || fail_probe tools; done
if [[ ! -f $sources/library/core/src/lib.rt || ! -f $sources/library/std/src/lib.rt ]]; then
  toolchain=$(sha256sum <"$rattle" | cut -c1-16)
  [[ -s ${MIR_CACHE:-$fork_root/mir}/$toolchain/debug/std/std.rtm ]] || fail_probe library
fi
help=$("$rattle" --help 2>&1 || true)
[[ $help == *--library-crates* ]] || fail_probe incompatible
printf 'danger-probe ready\n'
[[ $help != *--explore* ]] || printf 'danger-probe explorer\n'
[[ $help != *--danger-model* ]] || printf 'danger-probe models\n'
if [[ -x $mir_llvm/target/release/mir-llvm && -x $mir_llvm/compile.sh ]] &&
  command -v "${CLANG:-clang-19}" >/dev/null && (command -v ld.lld >/dev/null || command -v ld.lld-19 >/dev/null); then
  printf 'danger-probe llvm\n'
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
                Some("linux") => "Rattle builds need a Linux host. Set DANGER_BUILD_HOST to a Linux shell.",
                Some("compiler") => "No Rattle compiler found on the build host. Set RATTLE to the executable.",
                Some("incompatible") => "The compiler did not run or recognize --help. Check RATTLE and the host architecture.",
                Some("library") => "Missing Rattle standard library. Set RATTLE_SOURCES to the matching rattle/ directory on the build host.",
                Some("tools") => "The Linux host needs tar, base64, sha256sum and mktemp.",
                _ => "Could not probe Rattle. Check that the configured build host accepts a Bash script on stdin.",
            }.into());
        }
        if backend == Some(super::Backend::Llvm) && !features.contains(&"llvm") {
            return Err(
                "The build host needs a built MIR_LLVM, clang-19 and lld for --backend llvm."
                    .into(),
            );
        }
        let mut capabilities = vec!["Linux compiler"];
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
        Ok(capabilities.join(", "))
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
            let compiler = root.join("bin/rattle");
            if !executable(&compiler) {
                return Err(format!("no executable at {}.\n  Set DANGER_TOOLCHAIN to a toolchain directory containing bin/rattle, or unset it.", compiler.display()));
            }
            let environment = vec![
                ("RATTLE", compiler),
                ("RATTLE_SOURCES", root.join("rattle")),
                ("RATTLE_LIBRARY", root.join("no-bazel-library")),
                ("MIR_LLVM", root.join("mir-llvm")),
                ("MIR_CACHE", root.join("mir")),
                ("RATTLE_PROOFS_ROOT", root.join("proofs")),
                ("RATTLE_VERDICTS", home.work.join("verdicts")),
                ("DANGER_BUILD_DIR", home.work.join("build")),
            ];
            return Ok(Self::local(&root, environment));
        }

        // A bootstrapped checkout is also usable directly. Accept the repository
        // root or its rattle/ subdirectory, and allow the fast-loop compiler.
        let fork = configured("DANGER_FORK_ROOT");
        let compiler = configured("RATTLE").or_else(|| {
            // Accept a normal Rattle installation on PATH when it resolves
            // to the same checkout as its library. Never guess a library
            // for a wrapper, execute a discovery command or search ".".
            if fork.is_some() || configured("RATTLE_SOURCES").is_some() {
                return None;
            }
            let paths = env::var_os("PATH")?;
            env::split_paths(&paths)
                .filter(|dir| dir.is_absolute())
                .map(|dir| dir.join("rattle"))
                .find(|file| executable(file))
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
            return Err("Rattle is not configured. The standard Danger install includes the Rust backend.\n  On Linux, set RATTLE_SOURCES to a built Rattle checkout's rattle directory.\n  For a configured Linux host, set DANGER_BUILD_HOST='ssh HOST bash -s'.\n  Run `danger doctor` for setup details.".into());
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
        let compiler = compiler.unwrap_or_else(|| sources.join("build/rattle"));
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
        if fork.is_none() {
            for (key, path) in [
                ("MIR_LLVM", sources.join("tools/mir-llvm")),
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
            Capture::Binary => {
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
        let out = self.run(script, Capture::Binary)?;
        if !out.status.success() {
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
}
