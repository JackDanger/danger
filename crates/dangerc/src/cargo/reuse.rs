//! Whether an earlier executable is still what a compiler that runs once would make. A daemon knows
//! which files it read. For the others this hashes all that they may read, and where that isn't certain
//! the compiler runs again.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::stage::names;
use super::tokens::Tokens;
use crate::cli::toolchain::sha256_bytes;
use crate::daemon::{DirectRattleSpec, FileStamp};

pub(super) struct Made {
    record: PathBuf,
    output: PathBuf,
    /// None if a file may be read that wasn't hashed.
    from: Option<String>,
}

impl Made {
    pub(super) fn of(spec: &DirectRattleSpec, stdlib_key: &str, stage: &Path) -> Self {
        Self { record: spec.output.with_extension("made-from"), output: spec.output.clone(), from: digest(spec, stdlib_key, stage) }
    }

    /// The executable is the one that `keep` saw, made from the same files.
    pub(super) fn is_current(&self) -> bool {
        self.text().is_some_and(|now| fs::read_to_string(&self.record).is_ok_and(|kept| kept == now))
    }

    pub(super) fn forget(&self) {
        let _ = fs::remove_file(&self.record);
    }

    pub(super) fn keep(&self) {
        if let Some(text) = self.text() {
            // Without it the next build only compiles again.
            let _ = fs::write(&self.record, text);
        }
    }

    fn text(&self) -> Option<String> {
        Some(format!("{} {}\n", self.from.as_ref()?, FileStamp::of(&self.output)?.encode()))
    }
}

fn digest(spec: &DirectRattleSpec, stdlib_key: &str, stage: &Path) -> Option<String> {
    let mut parts = vec![spec.config_hash(stdlib_key)];
    let (mut packages, mut roots) = (BTreeSet::new(), Vec::new());
    for unit in fs::read_dir(stage.join("units")).into_iter().flatten().flatten() {
        packages.insert(unit.path().canonicalize().ok()?);
    }
    for unit in &spec.user_specs {
        let root = Path::new(unit.split_once('=')?.1.split(',').next()?);
        if root.extension().is_some_and(|it| it == "rti") {
            parts.push(FileStamp::of(root)?.encode());
            continue;
        }
        let root = root.canonicalize().ok()?;
        if !packages.iter().any(|package| root.starts_with(package)) {
            packages.insert(root.ancestors().skip(1).find(|folder| folder.join("Cargo.toml").is_file())?.to_owned());
        }
        roots.push(root);
    }

    let mut files = BTreeMap::new();
    for package in &packages {
        add_files(package, package, &mut files)?;
    }
    if !roots.iter().all(|root| files.contains_key(root)) {
        return None;
    }
    for (path, (package, bytes)) in &files {
        if ["rs", "rt", "dg"].iter().any(|ending| path.extension().is_some_and(|it| it == *ending)) {
            let text = std::str::from_utf8(bytes).ok()?;
            if (text.contains("include") || text.contains("path")) && !names_only(text, path, package, &files) {
                return None;
            }
        }
        parts.push(format!("{} {}", path.display(), sha256_bytes(bytes)));
    }
    Some(sha256_bytes(parts.join("\n").as_bytes()))
}

type Files = BTreeMap<PathBuf, (PathBuf, Vec<u8>)>;

/// Adds each file below `folder`, except in Git's and in those that hold what is built.
fn add_files(package: &Path, folder: &Path, files: &mut Files) -> Option<()> {
    let is_package = folder.join("Cargo.toml").is_file();
    for entry in fs::read_dir(folder).ok()? {
        let path = entry.ok()?.path();
        let name = path.file_name()?.to_str()?;
        if path.is_dir() {
            let is_built = is_package && matches!(name, "target" | "node_modules") || path.join("CACHEDIR.TAG").is_file();
            if name == ".git" || is_built {
                continue;
            }
            // Below a link the same file has another path.
            if path.is_symlink() {
                return None;
            }
            add_files(package, &path, files)?;
        } else if !files.contains_key(&path) && path.is_file() {
            let bytes = fs::read(&path).ok()?;
            files.insert(path, (package.to_owned(), bytes));
        }
    }
    Some(())
}

/// Whether each file that the text names is one of `files`, or is absent. Code that names an absent one
/// is left out of a build that succeeds.
fn names_only(text: &str, file: &Path, package: &Path, files: &Files) -> bool {
    let (Ok(tokens), Some(folder)) = (Tokens::lex(text), file.parent()) else { return false };
    let is_include = |at: &usize| ["include", "include_str", "include_bytes"].iter().any(|word| tokens.is_ident(*at, word)) && tokens.is_punct(at + 1, b'!');
    let named = names(text);
    named.iter().filter(|name| !name.is_module()).count() == (0..tokens.len()).filter(is_include).count()
        && named.iter().all(|name| {
            let path = name.from(package, folder);
            !path.exists() || path.canonicalize().is_ok_and(|path| files.contains_key(&path))
        })
}
