//! Prepare only code and its declared resources for an alternate backend.
//! A Cargo package may share a directory with a home directory, a secrets
//! file, another checkout, or the output directory itself.
use super::rewrite::{env_suffix, literal_path};
use super::tokens::{Kind, Tokens};
use std::collections::HashSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

fn code(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|ext| ext.to_str()),
        Some("rs" | "rt" | "dg")
    )
}

struct Copy<'a> {
    source: PathBuf,
    target: &'a Path,
    work: PathBuf,
    seen: HashSet<PathBuf>,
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
        let dest = self.target.join(relative);
        let dir = dest.parent().ok_or("missing staging directory")?;
        fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        fs::copy(path, &dest).map_err(|e| format!("cannot copy {}: {e}", path.display()))?;
        if !is_code {
            return Ok(());
        }
        let Ok(text) = fs::read_to_string(path) else {
            return Ok(());
        };
        if let Some(plain) = path
            .extension()
            .filter(|e| *e == "dg")
            .and_then(|_| crate::claims::plain(&text))
        {
            fs::write(&dest, plain).map_err(|e| format!("cannot write {}: {e}", dest.display()))?;
        }
        if !text.contains("include") && !text.contains("path") {
            return Ok(());
        }
        let Ok(tokens) = Tokens::lex(&text) else {
            return Ok(());
        };
        let folder = path.parent().unwrap_or(&self.source).to_path_buf();
        for i in 0..tokens.len() {
            let kind = tokens.spelling(i);
            if kind == "path" && tokens.is_punct(i + 1, b'=') {
                if let Some(path) = literal_path(&tokens, i + 2, i + 3) {
                    self.resource(&folder, &path, true)?;
                }
            }
            if !matches!(kind, "include" | "include_str" | "include_bytes")
                || !tokens.is_punct(i + 1, b'!')
                || !matches!(tokens.kind(i + 2), Some(Kind::Open(_)))
            {
                continue;
            }
            let close = tokens.partner[i + 2];
            let stop = if tokens.is_punct(close - 1, b',') {
                close - 1
            } else {
                close
            };
            let source = kind == "include";
            if let Some(path) = literal_path(&tokens, i + 3, stop) {
                self.resource(&folder, &path, source)?;
            } else if let Some(path) = env_suffix(&tokens, i + 3, stop, "CARGO_MANIFEST_DIR") {
                self.resource(&self.source.clone(), path.trim_start_matches('/'), source)?;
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

pub(super) fn package(dir: &Path, dest: &Path, entry: &Path, work: &Path) -> Result<(), String> {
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
        target: dest,
        work,
        seen: HashSet::new(),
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
    Ok(())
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
        package(&project, &target, &project.join("src/main.rs"), &work).unwrap();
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
}
