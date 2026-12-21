//! Resolve Rattle once, before reading or transferring any project files.
//! An explicit remote shell owns its configuration. Never echo the command
//! (it can contain credentials) or look for executables in the input project.
use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

pub(crate) struct BuildHost {
    shell: String,
    environment: Vec<(&'static str, PathBuf)>,
    pub(crate) place: String,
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

    pub(crate) fn choose() -> Result<Self, String> {
        if let Ok(shell) = env::var("DANGER_BUILD_HOST") {
            if !shell.trim().is_empty() {
                return Ok(Self {
                    place: "on DANGER_BUILD_HOST".into(),
                    shell,
                    environment: Vec::new(),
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
        let compiler = configured("RATTLE");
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
            place: format!("with the toolchain in {}", root.display()),
        }
    }

    pub(crate) fn run(&self, script: String, capture: Capture) -> Result<Output, String> {
        let mut command = Command::new("sh");
        command
            .arg("-c")
            .arg(&self.shell)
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
        let mut child = command
            .spawn()
            .map_err(|e| format!("cannot start sh for Rattle {}: {e}", self.place))?;
        let mut stdin = child
            .stdin
            .take()
            .ok_or("the build shell has no standard input")?;
        // Read stdout while the host consumes the script. A full pipe in either
        // direction must not deadlock large source trees or long diagnostics.
        let writer = std::thread::spawn(move || stdin.write_all(script.as_bytes()));
        let output = child
            .wait_with_output()
            .map_err(|e| format!("build shell failed {}: {e}", self.place))?;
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
