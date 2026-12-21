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
    /// Whether `root` is a checkout of the Danger repository rather than an installed copy.
    pub checkout: bool,
}

fn runtime_in(dir: &Path) -> bool {
    dir.join("crates").join("danger-rt").join("Cargo.toml").is_file()
}

fn checkout(dir: &Path) -> bool {
    runtime_in(dir) && dir.join("crates").join("dangerc").join("Cargo.toml").is_file()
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
    std::env::var_os("HOME").filter(|d| !d.is_empty()).map(|home| PathBuf::from(home).join(".cache").join("danger"))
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
                             Run the `danger` that install.sh put in PREFIX/bin, or set DANGER_HOME to a Danger checkout."
                            .to_string())
                    }
                }
            }
        };
        let in_checkout = checkout(&root);
        let work = match std::env::var_os("DANGER_TARGET_DIR").filter(|d| !d.is_empty()) {
            Some(dir) => PathBuf::from(dir),
            None if in_checkout => root.join("target"),
            None => cache_dir().ok_or("neither DANGER_TARGET_DIR nor HOME is set, so danger has nowhere to write the code it generates")?,
        };
        let toolchain = match std::env::var_os("DANGER_TOOLCHAIN").filter(|d| !d.is_empty()) {
            Some(dir) => Some(PathBuf::from(dir)),
            None => Some(root.join("toolchain")).filter(|dir| dir.join("bin").join("rattle").is_file()),
        };
        Ok(Home { root, work, toolchain, checkout: in_checkout })
    }

    pub fn runtime(&self) -> PathBuf {
        self.root.join("crates").join("danger-rt")
    }
}
