//! A standalone entry point can live in a directory full of unrelated
//! projects. Follow literal source references instead of archiving the tree.
use super::rewrite::literal_path;
use super::tokens::{Kind, Tokens};
use std::collections::{BTreeSet, HashSet};
use std::path::{Component, Path, PathBuf};

struct Sources<'a> {
    root: &'a Path,
    files: BTreeSet<PathBuf>,
    visited: HashSet<PathBuf>,
    todo: Vec<(PathBuf, PathBuf)>,
}

impl Sources<'_> {
    /// Resolve components ourselves so no parent symlink is followed. A
    /// missing file may be cfg-disabled. The compiler diagnoses active ones.
    fn add(&mut self, relative: &Path, scan: bool, directory: Option<&Path>) {
        let mut file = PathBuf::new();
        for component in relative.components() {
            match component {
                Component::CurDir => {}
                Component::Normal(part) => {
                    if part.to_string_lossy().starts_with('.') || part == "target" {
                        return;
                    }
                    file.push(part);
                    if self.root.join(&file).is_symlink() {
                        return;
                    }
                }
                Component::ParentDir if file.pop() => {}
                _ => return,
            }
        }
        if !self.root.join(&file).is_file() {
            return;
        }
        self.files.insert(file.clone());
        if scan && self.visited.insert(file.clone()) {
            let dir = directory
                .or_else(|| file.parent())
                .unwrap_or(Path::new(""))
                .to_owned();
            self.todo.push((file, dir));
        }
    }

    fn scan(&mut self, file: &Path, mut dir: PathBuf) -> Result<(), String> {
        let path = self.root.join(file);
        let text = std::fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if !text.contains("mod") && !text.contains("include") {
            return Ok(());
        }
        let Ok(tokens) = Tokens::lex(&text) else {
            return Ok(());
        };
        let parent = file.parent().unwrap_or(Path::new(""));
        let mut nested = Vec::new();
        let mut explicit = None;
        let extension = file.extension().and_then(|e| e.to_str()).unwrap_or("rs");
        for i in 0..tokens.len() {
            if nested.last() == Some(&i) {
                nested.pop();
                dir.pop();
            }
            if tokens.is_ident(i, "path")
                && tokens.is_punct(i + 1, b'=')
                && i > 0
                && tokens.kind(i - 1) == Some(Kind::Open(b'['))
            {
                explicit = literal_path(&tokens, i + 2, i + 3);
            }
            if matches!(
                tokens.spelling(i),
                "include" | "include_str" | "include_bytes"
            ) && tokens.is_punct(i + 1, b'!')
                && matches!(tokens.kind(i + 2), Some(Kind::Open(_)))
            {
                let close = tokens.partner[i + 2];
                let stop = if tokens.is_punct(close - 1, b',') {
                    close - 1
                } else {
                    close
                };
                if let Some(resource) = literal_path(&tokens, i + 3, stop) {
                    self.add(&parent.join(resource), tokens.is_ident(i, "include"), None);
                }
            }
            if !tokens.is_ident(i, "mod") || tokens.kind(i + 1) != Some(Kind::Ident) {
                continue;
            }
            let name = tokens.spelling(i + 1).trim_start_matches("r#");
            if tokens.is_punct(i + 2, b';') {
                if let Some(resource) = explicit.take() {
                    self.add(&parent.join(resource), true, None);
                } else {
                    let child = dir.join(name);
                    self.add(&child.with_extension(extension), true, Some(&child));
                    self.add(&child.join(format!("mod.{extension}")), true, Some(&child));
                }
            } else if tokens.kind(i + 2) == Some(Kind::Open(b'{')) {
                nested.push(tokens.partner[i + 2]);
                dir.push(name);
                explicit = None;
            }
        }
        Ok(())
    }
}

pub(crate) fn direct_files(root: &Path, entry: &Path) -> Result<Vec<PathBuf>, String> {
    let relative = entry
        .strip_prefix(root)
        .map_err(|_| format!("{} is outside {}", entry.display(), root.display()))?;
    let mut current = root.to_owned();
    for part in relative.components() {
        current.push(part.as_os_str());
        if current.is_symlink() {
            return Err(format!(
                "{} is a symlink inside the project. Use a regular entry file.",
                current.display()
            ));
        }
    }
    let mut sources = Sources {
        root,
        files: BTreeSet::from([relative.to_owned()]),
        visited: HashSet::from([relative.to_owned()]),
        todo: vec![],
    };
    sources.scan(
        relative,
        relative.parent().unwrap_or(Path::new("")).to_owned(),
    )?;
    while let Some((file, dir)) = sources.todo.pop() {
        sources.scan(&file, dir)?;
    }
    Ok(sources.files.into_iter().collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn includes_reachable_nested_sources_but_not_unrelated_files() {
        let root = std::env::temp_dir().join(format!("danger-direct-{}", std::process::id()));
        std::fs::create_dir_all(root.join("inner")).unwrap();
        for (name, text) in [
            (
                "main.rs",
                r#"
            // mod private;
            mod inner;
            mod hidden;
            mod foo { mod nest; }
            #[path="other.rs"] mod named;
            const TEXT: &str = include_str!("assets/input.txt");
            const UNUSED: &str = include_str!(".credentials");
            "#,
            ),
            ("inner.rs", "pub mod math;"),
            ("inner/math.rs", ""),
            ("foo/nest.rs", ""),
            ("private.rs", ""),
            ("assets/input.txt", "text"),
            ("other.rs", "mod leaf;"),
            ("leaf.rs", ""),
            (".credentials", ""),
        ] {
            let f = root.join(name);
            std::fs::create_dir_all(f.parent().unwrap()).unwrap();
            std::fs::write(f, text).unwrap();
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(root.join("private.rs"), root.join("hidden.rs")).unwrap();
        let got = direct_files(&root, &root.join("main.rs")).unwrap();
        assert_eq!(
            got,
            [
                "assets/input.txt",
                "foo/nest.rs",
                "inner/math.rs",
                "inner.rs",
                "leaf.rs",
                "main.rs",
                "other.rs"
            ]
            .map(PathBuf::from)
        );
        std::fs::remove_dir_all(root).unwrap();
    }
}
