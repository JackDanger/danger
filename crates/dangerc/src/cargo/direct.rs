//! A standalone entry point can live in a directory full of unrelated
//! projects. Follow literal source references instead of archiving the tree.
use super::rewrite::literal_path;
use super::tokens::{Kind, Tokens};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

struct Sources<'a> {
    root: &'a Path,
    files: BTreeSet<PathBuf>,
    visited: HashSet<PathBuf>,
    first_link: Option<PathBuf>,
    workspace: Option<&'a Path>,
    modules: HashMap<PathBuf, PathBuf>,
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
                        // Only an explicitly requested Rattle dependency graph
                        // follows tracked .rt modules. Parent links and resources
                        // (including include_bytes!) never qualify.
                        if file == relative
                            && directory.is_some()
                            && file.extension().is_some_and(|e| e == "rt")
                        {
                            if let Some(target) = self.workspace.and_then(|workspace| {
                                let target =
                                    tracked_rattle_file(self.root, &self.root.join(&file))?;
                                (workspace_of(&target) == Some(workspace)).then_some(target)
                            }) {
                                self.modules.insert(file.clone(), target);
                                continue;
                            }
                        }
                        self.first_link.get_or_insert_with(|| self.root.join(&file));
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

    fn scan(&mut self, file: &Path, dir: PathBuf) -> Result<(), String> {
        let path = self
            .modules
            .get(file)
            .cloned()
            .unwrap_or_else(|| self.root.join(file));
        let text = std::fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        self.scan_text(file, dir, &text);
        Ok(())
    }

    fn scan_text(&mut self, file: &Path, mut dir: PathBuf, text: &str) {
        if !text.contains("mod") && !text.contains("include") {
            return;
        }
        let tokens = if file.extension().is_some_and(|ext| ext == "rt") {
            Tokens::rattle(text)
        } else {
            Tokens::lex(text)
        };
        let Ok(tokens) = tokens else {
            return;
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
    }
}

pub(crate) struct DirectFiles {
    pub files: Vec<PathBuf>,
    pub linked_entry: Option<String>,
    pub(super) modules: HashMap<PathBuf, PathBuf>,
}

fn workspace_of(path: &Path) -> Option<&Path> {
    path.ancestors()
        .find(|dir| dir.join("MODULE.bazel").is_file())
}

/// Accept a tracked link to a tracked .rt file. Never give tar permission
/// to follow links or search the destination for siblings.
fn tracked_rattle_file(root: &Path, entry: &Path) -> Option<PathBuf> {
    let checkout = root.ancestors().find(|dir| dir.join(".git").exists())?;
    let target = entry.canonicalize().ok()?;
    if !target.is_file() || target.extension()? != "rt" {
        return None;
    }
    let relative = target.strip_prefix(checkout).ok()?;
    if relative
        .components()
        .any(|p| p.as_os_str().as_encoded_bytes().starts_with(b"."))
    {
        return None;
    }
    let result = std::process::Command::new("git")
        .current_dir(checkout)
        .args([
            "--literal-pathspecs",
            "-c",
            "core.fsmonitor=false",
            "ls-files",
            "--error-unmatch",
            "--",
        ])
        .arg(entry.strip_prefix(checkout).ok()?)
        .arg(relative)
        .output()
        .ok()?;
    result.status.success().then_some(target)
}

pub(crate) fn direct_files(root: &Path, entry: &Path) -> Result<DirectFiles, String> {
    sources(root, entry, None)
}

/// Opt-in graph discovery must also keep a module in its own workspace.
pub(super) fn crate_files(root: &Path, entry: &Path) -> Result<DirectFiles, String> {
    let workspace = workspace_of(root).ok_or("expected a Rattle workspace with MODULE.bazel")?;
    sources(root, entry, Some(workspace))
}

fn sources(root: &Path, entry: &Path, workspace: Option<&Path>) -> Result<DirectFiles, String> {
    let relative = entry
        .strip_prefix(root)
        .map_err(|_| format!("{} is outside {}", entry.display(), root.display()))?;
    let mut current = root.to_owned();
    let mut linked_entry = None;
    for part in relative.components() {
        current.push(part.as_os_str());
        if current.is_symlink() {
            if workspace.is_some()
                || (current != root.join("src/main.rt") && current != root.join("src/lib.rt"))
            {
                return Err(format!(
                    "{} is a symlink. Use Bazel for linked Rattle sources.",
                    current.display()
                ));
            }
            let target = tracked_rattle_file(root, &current).ok_or_else(|| format!(
                "{} is a symlink. Use a regular entry file or track both the entry file and its .rt target in the same Git checkout.",
                current.display()
            ))?;
            linked_entry = Some(
                std::fs::read_to_string(&target)
                    .map_err(|e| format!("cannot read {}: {e}", target.display()))?,
            );
        }
    }
    let mut sources = Sources {
        root,
        files: BTreeSet::from([relative.to_owned()]),
        visited: HashSet::from([relative.to_owned()]),
        todo: vec![],
        first_link: None,
        workspace,
        modules: HashMap::new(),
    };
    let dir = relative.parent().unwrap_or(Path::new("")).to_owned();
    if let Some(text) = &linked_entry {
        sources.files.remove(relative);
        sources.scan_text(relative, dir, text);
    } else {
        sources.scan(relative, dir)?;
    }
    while let Some((file, dir)) = sources.todo.pop() {
        sources.scan(&file, dir)?;
    }
    if let Some(link) = sources.first_link {
        if workspace.is_some() {
            return Err(format!(
                "{} is a symlink. Only tracked .rt modules inside the same Git checkout and Bazel workspace can be included.",
                link.display()
            ));
        }
        // A plain checkout that links a module the library declares, as Rattle's
        // own does (char.rt -> third_party), leaves it out of the pack, and the
        // compiler then reports only a bare can't-read. Refuse here, with the fix.
        if link.extension().is_some_and(|e| e == "rt") {
            let target = std::fs::read_link(&link)
                .map(|it| format!(" -> {}", it.display()))
                .unwrap_or_default();
            return Err(format!(
                "{}{target} is a symlink, so the packed sources leave it out and the compiler can't read it. Use Bazel for linked Rattle sources, or check the crate through the compiler's own interface step on a dereferenced copy.",
                link.display()
            ));
        }
    }
    Ok(DirectFiles {
        files: sources.files.into_iter().collect(),
        linked_entry,
        modules: sources.modules,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn symbols_in_contracts_preserve_module_discovery() {
        let dir = std::env::temp_dir().join(format!("danger-contract-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).unwrap();
        let entry = dir.join("src/lib.rt");
        std::fs::write(
            &entry,
            r#"
            #![total]
            mod child;
            ghost { from Rattle.demo.specs.Example use Valid };
            pub fn answer() -> u8 ensures { result ≡ 42 → Valid result } { 42 }
            mod more;
            // mod hidden;
            const TEXT: &str = "mod hidden;";
        "#,
        )
        .unwrap();
        for name in ["child", "more", "hidden"] {
            std::fs::write(dir.join(format!("src/{name}.rt")), "").unwrap();
        }
        let files = direct_files(&dir, &entry).unwrap().files;
        assert_eq!(
            files,
            ["src/child.rt", "src/lib.rt", "src/more.rt"].map(PathBuf::from)
        );
        std::fs::remove_dir_all(dir).unwrap();
    }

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
        let got = direct_files(&root, &root.join("main.rs")).unwrap().files;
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
