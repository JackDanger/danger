//! Prepare only code and its declared resources for an alternate backend.
//! A Cargo package may share a directory with a home directory, a secrets
//! file, another checkout, or the output directory itself.
use super::rewrite::{env_suffix, literal_path};
use super::tokens::{Kind, Tokens};
use std::collections::HashSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

pub(super) fn code(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|ext| ext.to_str()),
        Some("rs" | "rt" | "dg")
    )
}

/// A file that code names by `#[path]` or `include!` and the like.
#[derive(Debug)]
pub(super) struct Named {
    path: String,
    /// Whether the path starts at the package's folder and not at the file's.
    from_package: bool,
    is_code: bool,
    /// Whether an attribute names it, for a module.
    is_module: bool,
}

impl Named {
    /// The file, given the folder of the package and that of the file that names it.
    pub(super) fn from(&self, package: &Path, folder: &Path) -> PathBuf {
        if self.from_package { package.join(self.path.trim_start_matches('/')) } else { folder.join(&self.path) }
    }

    pub(super) fn is_code(&self) -> bool {
        self.is_code
    }

    pub(super) fn is_module(&self) -> bool {
        self.is_module
    }
}

pub(super) fn names(text: &str) -> Vec<Named> {
    if !text.contains("include") && !text.contains("path") {
        return Vec::new();
    }
    let Ok(tokens) = Tokens::lex(text) else { return Vec::new() };
    let mut found = Vec::new();
    for i in 0..tokens.len() {
        let kind = tokens.spelling(i);
        if kind == "path" && tokens.is_punct(i + 1, b'=') {
            found.extend(literal_path(&tokens, i + 2, i + 3).map(|path| Named { path, from_package: false, is_code: true, is_module: true }));
        }
        if !matches!(kind, "include" | "include_str" | "include_bytes")
            || !tokens.is_punct(i + 1, b'!')
            || !matches!(tokens.kind(i + 2), Some(Kind::Open(_)))
        {
            continue;
        }
        let close = tokens.partner[i + 2];
        let stop = if tokens.is_punct(close - 1, b',') { close - 1 } else { close };
        let is_code = kind == "include";
        if let Some(path) = literal_path(&tokens, i + 3, stop) {
            found.push(Named { path, from_package: false, is_code, is_module: false });
        } else if let Some(path) = env_suffix(&tokens, i + 3, stop, "CARGO_MANIFEST_DIR") {
            found.push(Named { path, from_package: true, is_code, is_module: false });
        }
    }
    found
}

struct Copy<'a> {
    source: PathBuf,
    /// None to find the files only.
    target: Option<&'a Path>,
    work: PathBuf,
    native_strip: bool,
    rewrote: bool,
    seen: HashSet<PathBuf>,
    found: Vec<(PathBuf, PathBuf)>,
    /// What an `include_str!` or `include_bytes!` reads by a path that may leave the package.
    read: Vec<(PathBuf, PathBuf)>,
}

impl Copy<'_> {
    fn directory(&mut self, dir: &Path, entry: &Path) -> Result<(), String> {
        if dir == self.work
            || (dir != self.source
                && (dir.join("CACHEDIR.TAG").is_file() || dir.join("Cargo.toml").is_file())
                && !entry.starts_with(dir))
        {
            return Ok(());
        }
        for item in fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))? {
            let item = item.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
            let kind = item.file_type().map_err(|e| e.to_string())?;
            if kind.is_symlink() {
                continue;
            }
            let path = item.path();
            let name = item.file_name();
            let name = name.to_string_lossy();
            if name.starts_with('.')
                || matches!(name.as_ref(), "target" | "node_modules" | "__pycache__")
            {
                continue;
            }
            if kind.is_dir() {
                if dir == self.source
                    && matches!(name.as_ref(), "tests" | "examples" | "benches" | "fuzz")
                    && !entry.starts_with(&path)
                {
                    continue;
                }
                self.directory(&path, entry)?;
            } else if kind.is_file() && (code(&path) || entry == path) {
                self.file(&path, true)?;
            }
        }
        Ok(())
    }

    fn file(&mut self, path: &Path, is_code: bool) -> Result<(), String> {
        let Ok(relative) = path.strip_prefix(&self.source) else {
            return Ok(());
        };
        if !self.seen.insert(relative.to_owned()) {
            return Ok(());
        }
        self.found.push((relative.to_owned(), path.to_owned()));
        let dest = self.target.map(|target| target.join(relative));
        if let Some(dest) = &dest {
            let dir = dest.parent().ok_or("missing staging directory")?;
            fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
            fs::copy(path, dest).map_err(|e| format!("cannot copy {}: {e}", path.display()))?;
        }
        if !is_code {
            return Ok(());
        }
        let Ok(text) = fs::read_to_string(path) else {
            return Ok(());
        };
        if let Some(dest) = &dest {
            let stripped = path.extension().filter(|e| *e == "dg").and_then(|_| {
                if self.native_strip {
                    crate::claims::plain_native(&text)
                } else {
                    crate::claims::plain_model(&text)
                }
            });
            if let Some(plain) = stripped {
                fs::write(dest, plain).map_err(|e| format!("cannot write {}: {e}", dest.display()))?;
                self.rewrote = true;
            }
        }
        let folder = path.parent().unwrap_or(&self.source).to_path_buf();
        for named in names(&text) {
            if named.from_package {
                self.resource(&self.source.clone(), named.path.trim_start_matches('/'), named.is_code)?;
                continue;
            }
            self.resource(&folder, &named.path, named.is_code)?;
            let file = folder.join(&named.path);
            if !named.is_code && (named.path.contains("..") || named.path.starts_with('/')) && file.is_file() {
                self.read.push((PathBuf::from(&named.path), file));
            }
        }
        Ok(())
    }

    /// Resolve relative include paths without following a symlink or
    /// accepting a reference outside the package. Missing includes may
    /// belong to a disabled cfg; the compiler checks them if active.
    fn resource(&mut self, folder: &Path, path: &str, source: bool) -> Result<(), String> {
        let mut file = folder.to_path_buf();
        for part in Path::new(path).components() {
            match part {
                Component::CurDir => {}
                Component::ParentDir if file != self.source => {
                    file.pop();
                }
                Component::Normal(segment) => {
                    if segment.to_string_lossy().starts_with('.') || segment == "target" {
                        return Ok(());
                    }
                    file.push(segment);
                    if file == self.work || file.is_symlink() {
                        return Ok(());
                    }
                }
                _ => return Ok(()),
            }
        }
        if file.is_file() {
            self.file(&file, source || code(&file))?;
        }
        Ok(())
    }
}

pub(super) fn package(
    dir: &Path,
    dest: &Path,
    entry: &Path,
    work: &Path,
    native_strip: bool,
) -> Result<bool, String> {
    walk(dir, Some(dest), entry, work, native_strip).map(|copier| copier.rewrote)
}

/// The files that decide what `package` stages and how it is rewritten, each by its place in the
/// package, or as an `include_str!` says it, and by where it is.
pub(super) fn files(dir: &Path, entry: &Path, work: &Path) -> Result<Vec<(PathBuf, PathBuf)>, String> {
    let copier = walk(dir, None, entry, work, true)?;
    let mut found = [copier.found, copier.read].concat();
    found.sort();
    Ok(found)
}

fn walk<'a>(
    dir: &Path,
    target: Option<&'a Path>,
    entry: &Path,
    work: &Path,
    native_strip: bool,
) -> Result<Copy<'a>, String> {
    let source = dir
        .canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", dir.display()))?;
    let entry = entry
        .canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", entry.display()))?;
    let work = work
        .canonicalize()
        .map_err(|e| format!("cannot open {}: {e}", work.display()))?;
    let mut copier = Copy {
        source: source.clone(),
        target,
        work,
        native_strip,
        rewrote: false,
        seen: HashSet::new(),
        found: Vec::new(),
        read: Vec::new(),
    };
    copier.directory(&source, &entry)?;
    if !entry.starts_with(&source)
        || !copier
            .seen
            .contains(entry.strip_prefix(&source).unwrap_or(&entry))
    {
        return Err(format!(
            "cannot stage {}. The crate root must be a regular source file inside its package.",
            entry.display()
        ));
    }
    Ok(copier)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage_sources_and_declared_assets_without_copying_the_working_directory() {
        let root = std::env::temp_dir().join(format!("danger-stage-{}", std::process::id()));
        let project = root.join("project");
        let work = project.join("custom-cache");
        let target = work.join("units/program");
        for dir in [
            "src",
            "assets",
            "target",
            "custom-cache",
            ".private",
            "examples",
            "subrepo/src",
        ] {
            fs::create_dir_all(project.join(dir)).unwrap();
        }
        fs::write(project.join("src/main.rs"),r#"
            const DATA: &[u8] = include_bytes!("../assets/icon.bin");
            const TEXT: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/assets/help.txt"));
            const SPECIAL: &str = include!("./strings.in");
            #[path="notes.module"] mod notes;
            // include_str!("../not-an-input.txt")
            fn main() {}
        "#).unwrap();
        for file in [
            "src/other.dg",
            "assets/icon.bin",
            "assets/help.txt",
            "src/strings.in",
            "src/notes.module",
            ".env",
            "not-an-input.txt",
            "src/secret.key",
            "assets/unused.bin",
            ".private/hidden.rs",
            "target/debug.rs",
            "custom-cache/generated.rs",
            "examples/test.rs",
            "subrepo/Cargo.toml",
            "subrepo/src/lib.rs",
        ] {
            fs::write(project.join(file), "data").unwrap();
        }
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(project.join(".env"), project.join("src/link.rs")).unwrap();
            std::os::unix::fs::symlink(&project, project.join("loop")).unwrap();
        }
        let seen = walk(&project, None, &project.join("src/main.rs"), &work, true).unwrap();
        assert!(seen.read.iter().any(|(_, file)| file.ends_with("assets/icon.bin")), "{:?}", seen.read);
        let found = seen.found;
        assert!(!target.exists());
        let rewrote = package(&project, &target, &project.join("src/main.rs"), &work, true).unwrap();
        assert!(!rewrote);
        assert!(found.len() == 6 && found.iter().all(|(place, _)| target.join(place).is_file()), "{found:?}");
        for file in [
            "src/main.rs",
            "src/other.dg",
            "assets/icon.bin",
            "assets/help.txt",
            "src/strings.in",
            "src/notes.module",
        ] {
            assert!(target.join(file).is_file(), "{file}");
        }
        for file in [
            ".env",
            "not-an-input.txt",
            "src/secret.key",
            "assets/unused.bin",
            ".private",
            "target",
            "custom-cache",
            "examples",
            "subrepo",
            "src/link.rs",
            "loop",
        ] {
            assert!(!target.join(file).exists(), "{file}");
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn package_reports_when_dg_claims_are_stripped() {
        let root = std::env::temp_dir().join(format!("danger-stage-dg-{}", std::process::id()));
        let project = root.join("project");
        let work = root.join("work");
        let target = work.join("units/program");
        fs::create_dir_all(project.join("src")).unwrap();
        fs::create_dir_all(&work).unwrap();
        fs::write(project.join("src/main.rs"), "fn main() {}\n").unwrap();
        fs::write(
            project.join("src/model.dg"),
            "pub fn f() -> u8 { 1 }\ninvariant ok: true;\nlemma l: true;\n",
        )
        .unwrap();
        let rewrote = package(&project, &target, &project.join("src/main.rs"), &work, true).unwrap();
        assert!(rewrote);
        let staged = fs::read_to_string(target.join("src/model.dg")).unwrap();
        assert!(staged.contains("pub fn f() -> u8 { 1 }"));
        assert!(!staged.contains("invariant"));
        assert!(!staged.contains("lemma"));
        fs::remove_dir_all(root).unwrap();
    }
}
