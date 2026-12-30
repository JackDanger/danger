use std::path::{Path, PathBuf};

/// Where `danger` finds the runtime crate and the fork's toolchain, and where it writes the code
/// it generates and the programs it builds.
#[derive(Clone)]
pub struct Home {
    /// Holds `crates/danger-rt`, which every checker build depends on.
    pub root: PathBuf,
    /// Holds `danger/NAME/`, each program's generated crate, and `danger-build/`, what is built.
    pub work: PathBuf,
    /// The fork's toolchain that `install.sh` unpacked, when there is one.
    pub toolchain: Option<PathBuf>,
}

mod hashing {
    include!("runtime_hash.rs");
}

/// The hash of the runtime sources that this binary was built with.
pub(crate) const RUNTIME_HASH: &str = include_str!(concat!(env!("OUT_DIR"), "/runtime_hash"));

/// That the runtime under `root` is the one this binary was built with: a model compiled against
/// another one may not build, or may mean something else.
fn same_runtime(root: &Path) -> Result<(), String> {
    let dir = root.join("crates").join("danger-rt");
    let found = hashing::runtime_hash(&dir).map(|h| format!("{h:016x}"));
    if found.as_deref() == Some(RUNTIME_HASH) {
        return Ok(());
    }
    Err(format!(
        "the runtime in {} (sources {}) is not the one this danger was built with (sources {RUNTIME_HASH}).\n  \
         Point DANGER_HOME at the checkout, or a `git archive` of the commit, that built this binary, or unset it.",
        dir.display(),
        found.unwrap_or_else(|| "unreadable".into())
    ))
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

pub(crate) fn cache_dir() -> Option<PathBuf> {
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
        same_runtime(&root)?;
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

    /// Where to keep what is named by all that went into it, so that any number of target directories
    /// can share it: `DANGER_SHARED_DIR`, or this target directory.
    pub fn shared(&self) -> PathBuf {
        std::env::var_os("DANGER_SHARED_DIR").filter(|d| !d.is_empty()).map_or_else(|| self.work.join("shared"), PathBuf::from)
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
    project_cache_in(manifest, custom.as_deref().map(Path::new))
}

/// Marks a folder that has nothing but what builds made, as Cargo marks the ones it creates. Without the
/// mark, a build with another target folder would copy one that is inside the package.
fn mark_as_cache(dir: &Path) {
    let tag = dir.join("CACHEDIR.TAG");
    let Ok(mut entries) = std::fs::read_dir(dir) else { return };
    let is_ours = |name: &std::ffi::OsStr| matches!(name.to_str(), Some("build" | "daemons" | "danger-cargo" | "mir" | "z3"));
    if !tag.exists() && entries.all(|entry| entry.is_ok_and(|entry| is_ours(&entry.file_name()))) {
        // A build goes on without it.
        let _ = std::fs::write(tag, "Signature: 8a477f597d28d172789f06886806bc55\n# This folder was made by danger.\n");
    }
}

fn project_cache_in(
    manifest: &Path,
    custom: Option<&Path>,
) -> Result<(PathBuf, std::fs::File), String> {
    let dir = match custom {
        Some(dir) => dir.join("danger-cargo").join(source_key(manifest)),
        None => crate::cargo::target_directory(manifest)?.join("danger-cargo"),
    };
    let file = lock(&dir)?;
    if let Some(custom) = custom {
        mark_as_cache(custom);
    }
    let dir = dir
        .canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", dir.display()))?;
    Ok((dir, file))
}

#[cfg(test)]
mod tests {
    use super::{project_cache_in, source_key};
    use std::fs;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    #[test]
    fn project_cache_uses_workspace_target_dir_for_member_manifests() {
        let root = std::env::temp_dir().join(format!(
            "danger-home-ws-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        let member = root.join("crates/foo");
        fs::create_dir_all(member.join("src")).unwrap();
        fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nresolver = \"2\"\nmembers = [\"crates/foo\"]\n",
        )
        .unwrap();
        fs::write(
            member.join("Cargo.toml"),
            "[package]\nname = \"foo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        fs::write(member.join("src/lib.rs"), "").unwrap();

        let member_manifest = member.join("Cargo.toml").canonicalize().unwrap();
        // Exercise both branches even when the test runner sets a shared target.
        // Changing the process environment would race other tests.
        let expected_target = crate::cargo::target_directory(&root.join("Cargo.toml")).unwrap();
        {
            let (cache, _lock) = project_cache_in(&member_manifest, None).unwrap();
            assert_eq!(cache, expected_target.canonicalize().unwrap().join("danger-cargo"));
        }
        {
            let shared = root.join("custom");
            let (cache, _lock) = project_cache_in(&member_manifest, Some(&shared)).unwrap();
            let expected = shared.canonicalize().unwrap().join("danger-cargo");
            assert_eq!(cache, expected.join(source_key(&member_manifest)));
            assert!(shared.join("CACHEDIR.TAG").is_file());
        }
        {
            // This folder has something else in it.
            let mixed = root.join("crates");
            project_cache_in(&member_manifest, Some(&mixed)).unwrap();
            assert!(!mixed.join("CACHEDIR.TAG").exists());
        }
        assert!(!member.join("target").exists());
        assert!(!root.join("Cargo.lock").exists());

        fs::remove_dir_all(&root).unwrap();
    }
}
