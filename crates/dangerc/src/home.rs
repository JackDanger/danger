use std::path::{Path, PathBuf};

/// Where `danger` finds the runtime crate and the fork's toolchain, and where it writes the code
/// it generates and the programs it builds.
pub struct Home {
    /// Holds `crates/danger-rt`, which every checker build depends on.
    pub root: PathBuf,
    /// Holds `danger/NAME/`, each program's generated crate, and `danger-build/`, what is built.
    pub work: PathBuf,
    /// The fork's toolchain that `install.sh` unpacked, when there is one.
    pub toolchain: Option<PathBuf>,
}

fn runtime_in(dir: &Path) -> bool {
    dir.join("crates")
        .join("danger-rt")
        .join("Cargo.toml")
        .is_file()
}

fn checkout(dir: &Path) -> bool {
    runtime_in(dir)
        && dir
            .join("crates")
            .join("dangerc")
            .join("Cargo.toml")
            .is_file()
}

fn installed_root() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let root = exe.parent()?.parent()?.join("lib").join("danger");
    runtime_in(&root).then_some(root)
}

fn cache_dir() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("XDG_CACHE_HOME").filter(|d| !d.is_empty()) {
        return Some(PathBuf::from(dir).join("danger"));
    }
    if cfg!(windows) {
        if let Some(dir) = std::env::var_os("LOCALAPPDATA").filter(|s| !s.is_empty()) {
            return Some(PathBuf::from(dir).join("Danger").join("cache"));
        }
    }
    std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))
        .filter(|d| !d.is_empty())
        .map(|home| PathBuf::from(home).join(".cache").join("danger"))
}

impl Home {
    pub fn find() -> Result<Home, String> {
        let root = match std::env::var_os("DANGER_HOME").filter(|d| !d.is_empty()) {
            Some(dir) => {
                let dir = PathBuf::from(dir);
                if !runtime_in(&dir) {
                    return Err(format!(
                        "DANGER_HOME is {}, which has no crates/danger-rt/Cargo.toml.\n  \
                         Set DANGER_HOME to a Danger checkout or to the lib/danger directory that install.sh made, or unset it.",
                        dir.display()
                    ));
                }
                dir
            }
            None => {
                let built_from = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..");
                match installed_root() {
                    Some(root) => root,
                    None if checkout(&built_from) => built_from.canonicalize().unwrap_or(built_from),
                    None => {
                        return Err("cannot find Danger's runtime crate, crates/danger-rt.\n  \
                             Run the `danger` installed by Homebrew or install.sh, or set DANGER_HOME to a Danger checkout."
                            .to_string())
                    }
                }
            }
        };
        let work = match std::env::var_os("DANGER_TARGET_DIR").filter(|d| !d.is_empty()) {
            Some(dir) => PathBuf::from(dir),
            None if checkout(&root) => root.join("target"),
            None => cache_dir().ok_or("neither DANGER_TARGET_DIR nor HOME is set, so danger has nowhere to write the code it generates")?,
        };
        let work = std::path::absolute(&work)
            .map_err(|e| format!("cannot resolve {}: {e}", work.display()))?;
        let toolchain = match std::env::var_os("DANGER_TOOLCHAIN").filter(|d| !d.is_empty()) {
            Some(dir) => Some(PathBuf::from(dir)),
            None => {
                Some(root.join("toolchain")).filter(|dir| dir.join("bin").join("rattle").is_file())
            }
        };
        Ok(Home {
            root,
            work,
            toolchain,
        })
    }

    /// Only execute prebuilt checkers delivered beside this CLI. A user
    /// setting DANGER_HOME to a checkout never opts into running its binaries.
    pub fn demo_checkers(&self, source: &str) -> Option<[PathBuf; 2]> {
        if source != include_str!("../../../bench/agent/counter/counter.dg")
            || self.root != installed_root()?
        {
            return None;
        }
        let paths = ["atomic", "racy"].map(|name| {
            self.root
                .join("demo")
                .join(format!("{name}{}", std::env::consts::EXE_SUFFIX))
        });
        paths.iter().all(|p| p.is_file()).then_some(paths)
    }

    pub fn runtime(&self) -> PathBuf {
        self.root.join("crates").join("danger-rt")
    }
}

/// Disambiguate unrelated projects with the same package or source name.
pub(super) fn source_key(file: &Path) -> String {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hash = DefaultHasher::new();
    file.canonicalize()
        .unwrap_or_else(|_| file.to_owned())
        .hash(&mut hash);
    format!("{:016x}", hash.finish())
}

/// Concurrent agents can share a cache. Serialize writes to one generated
/// crate or package while leaving unrelated work free to proceed.
pub(super) fn lock(dir: &Path) -> Result<std::fs::File, String> {
    use std::fs;
    fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    let path = dir.join(".danger.lock");
    let file = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&path)
        .map_err(|e| format!("cannot open {}: {e}", path.display()))?;
    if let Err(e) = file.try_lock() {
        if !matches!(e, fs::TryLockError::WouldBlock) {
            return Err(format!("cannot lock {}: {e}", path.display()));
        }
        eprintln!("Waiting for another Danger build in {}", dir.display());
        file.lock()
            .map_err(|e| format!("cannot lock {}: {e}", path.display()))?;
    }
    Ok(file)
}

pub(super) fn project_cache(manifest: &Path) -> Result<(PathBuf, std::fs::File), String> {
    let custom = ["DANGER_TARGET_DIR", "CARGO_TARGET_DIR"]
        .into_iter()
        .filter_map(std::env::var_os)
        .find(|v| !v.is_empty());
    let dir = match custom {
        Some(dir) => PathBuf::from(dir)
            .join("danger-cargo")
            .join(source_key(manifest)),
        None => manifest
            .parent()
            .unwrap_or(Path::new("."))
            .join("target/danger-cargo"),
    };
    let file = lock(&dir)?;
    let dir = dir
        .canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", dir.display()))?;
    Ok((dir, file))
}
