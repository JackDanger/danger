//! What a build has already done to a file, and what it read, so that an edit repeats only its own work.

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

use super::cfg::Cfg;
use super::json::Json;
use super::rewrite::{Rewriter, Scope};
use crate::cli::quoted;
use crate::daemon::FileStamp;

thread_local! {
    static READ_ANOTHER: Cell<bool> = const { Cell::new(false) };
}

/// A rewrite calls this before it looks at any file but the one that it was given.
pub(super) fn reads_another() {
    READ_ANOTHER.set(true);
}

/// The rewritten text of single files, for units without procedural macros.
pub(super) struct Memo {
    pub dir: PathBuf,
    /// Everything else that decides a rewrite.
    pub seed: String,
}

enum Known {
    Same,
    Text(String),
    /// Its rewrite reads other files, so it depends on more than its own text.
    Depends,
}

impl Memo {
    fn place(&self, place: &Path, text: &str) -> PathBuf {
        let mut hasher = super::UnitHasher::new(&self.seed);
        hasher.update_str(&place.to_string_lossy());
        hasher.update_str(text);
        self.dir.join(hasher.finish())
    }

    fn known(&self, at: &Path) -> Option<Known> {
        let kept = std::fs::read_to_string(at).ok()?;
        let (kind, text) = kept.split_once('\n')?;
        match kind {
            "same" => Some(Known::Same),
            "text" => Some(Known::Text(text.to_owned())),
            "depends" => Some(Known::Depends),
            _ => None,
        }
    }

    fn keep(&self, at: &Path, kind: &str, text: &str) {
        let part = at.with_extension(format!("{}.part", std::process::id()));
        let written = std::fs::create_dir_all(&self.dir).and_then(|()| std::fs::write(&part, format!("{kind}\n{text}")));
        if written.and_then(|()| std::fs::rename(&part, at)).is_err() {
            let _ = std::fs::remove_file(&part);
        }
    }

    /// The rewritten `text` of the file at `place` below `root`, or None if it fails or needs the
    /// text of another file.
    fn one(&self, root: &Path, place: &Path, text: &str, rewriter: &mut Rewriter<'_>) -> Option<String> {
        let at = self.place(place, text);
        match self.known(&at) {
            Some(Known::Same) => return Some(text.to_owned()),
            Some(Known::Text(rewritten)) => return Some(rewritten),
            Some(Known::Depends) => return None,
            None => {}
        }
        READ_ANOTHER.set(false);
        let rewritten = rewriter.file(text, root.join(place).parent().unwrap_or(root)).ok()?;
        if READ_ANOTHER.get() {
            self.keep(&at, "depends", "");
            return None;
        }
        if rewritten == text {
            self.keep(&at, "same", "");
        } else {
            self.keep(&at, "text", &rewritten);
        }
        Some(rewritten)
    }

    /// Rewrites `files`, which are below `root`, and says whether any changed. It gives None, with
    /// every file as it was, if one of them cannot be rewritten by itself.
    pub(super) fn rewrite(&self, root: &Path, files: &[PathBuf], rewriter: &mut Rewriter<'_>) -> Result<Option<bool>, String> {
        let mut changed = Vec::new();
        for file in files {
            let Ok(text) = std::fs::read_to_string(file) else { continue };
            let Some(rewritten) = self.one(root, file.strip_prefix(root).unwrap_or(file), &text, rewriter) else { return Ok(None) };
            if rewritten != text {
                changed.push((file, rewritten));
            }
        }
        for (file, rewritten) in &changed {
            std::fs::write(file, rewritten).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
        }
        Ok(Some(!changed.is_empty()))
    }
}

/// A local crate whose files are each rewritten by themselves, so that an edit of one needs no
/// other.
pub(super) struct Alone {
    pub unit: String,
    /// The crate's root file in its package.
    pub root: PathBuf,
    /// Whether Rattle reads the package itself.
    pub is_direct: bool,
    pub scope: Scope,
    pub memo: Memo,
}

impl Alone {
    /// The place in the package of a file at `path`.
    pub(super) fn place<'a>(&self, path: &'a Path) -> Option<&'a Path> {
        path.strip_prefix(&self.scope.source_dir.as_ref()?.1).ok()
    }

    /// What staging makes of the file at `place` with this text, or None if the whole crate has to
    /// be prepared again.
    pub(super) fn staged(&self, place: &Path, text: &str) -> Option<String> {
        if place == self.root && super::macro_use_crates(text) != self.scope.macro_use {
            return None;
        }
        let plain = place.extension().filter(|e| *e == "dg" && !self.is_direct).and_then(|_| crate::claims::plain(text));
        let text = plain.as_deref().unwrap_or(text);
        let (macros, mut expanders) = (HashMap::new(), HashMap::new());
        let mut rewriter = Rewriter { scope: &self.scope, macros: &macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new() };
        self.memo.one(&self.scope.source_dir.as_ref()?.0, place, text, &mut rewriter)
    }

    pub(super) fn json(&self) -> String {
        let path = |path: &Path| quoted(&path.to_string_lossy());
        let list = |items: &[String]| format!("[{}]", items.iter().map(|item| quoted(item)).collect::<Vec<_>>().join(","));
        let pairs = |items: Vec<(&String, &String)>| format!("[{}]", items.iter().map(|(a, b)| format!("[{},{}]", quoted(a), quoted(b))).collect::<Vec<_>>().join(","));
        let folders = |folders: &Option<(PathBuf, PathBuf)>| folders.as_ref().map_or("null".into(), |(a, b)| format!("[{},{}]", path(a), path(b)));
        let Scope { reach, definitions: _, macro_use, cfg, out_dir, source_dir, env, patched } = &self.scope;
        let Cfg { features, options, valued, debug_assertions, target_arch, target_os, target_vendor } = cfg;
        let externs: Vec<String> = reach.keys().cloned().collect();
        let fields = [
            ("unit", quoted(&self.unit)),
            ("root", path(&self.root)),
            ("is_direct", self.is_direct.to_string()),
            ("memo", path(&self.memo.dir)),
            ("seed", quoted(&self.memo.seed)),
            ("externs", list(&externs)),
            ("macro_use", list(macro_use)),
            ("out_dir", folders(out_dir)),
            ("source_dir", folders(source_dir)),
            ("env", pairs(env.iter().collect())),
            ("patched", patched.as_ref().map_or("null".into(), |package| quoted(package))),
            ("features", list(features)),
            ("options", list(options)),
            ("valued", pairs(valued.iter().map(|(a, b)| (a, b)).collect())),
            ("debug_assertions", debug_assertions.to_string()),
            ("target", list(&[target_arch.clone(), target_os.clone(), target_vendor.clone()])),
        ];
        format!("{{{}}}", fields.iter().map(|(name, value)| format!("{}:{value}", quoted(name))).collect::<Vec<_>>().join(","))
    }

    pub(super) fn read(json: &Json) -> Option<Self> {
        let path = |key: &str| json.get(key).str().map(PathBuf::from);
        let is = |key: &str| match json.get(key) {
            Json::Bool(value) => Some(*value),
            _ => None,
        };
        let pairs = |key: &str| json.get(key).array().iter().map(|pair| <[String; 2]>::try_from(pair.strings()).ok().map(|[a, b]| (a, b))).collect::<Option<Vec<_>>>();
        let folders = |key: &str| <[String; 2]>::try_from(json.get(key).strings()).ok().map(|[a, b]| (PathBuf::from(a), PathBuf::from(b)));
        let [target_arch, target_os, target_vendor] = <[String; 3]>::try_from(json.get("target").strings()).ok()?;
        let cfg = Cfg {
            features: json.get("features").strings(),
            options: json.get("options").strings(),
            valued: pairs("valued")?,
            debug_assertions: is("debug_assertions")?,
            target_arch,
            target_os,
            target_vendor,
        };
        Some(Self {
            unit: json.get("unit").str()?.to_owned(),
            root: path("root")?,
            is_direct: is("is_direct")?,
            scope: Scope {
                reach: json.get("externs").strings().into_iter().map(|name| (name, Vec::new())).collect(),
                definitions: HashMap::new(),
                macro_use: json.get("macro_use").strings(),
                cfg,
                out_dir: folders("out_dir"),
                source_dir: folders("source_dir"),
                env: pairs("env")?.into_iter().collect(),
                patched: json.get("patched").str().map(str::to_owned),
            },
            memo: Memo { dir: path("memo")?, seed: json.get("seed").str()?.to_owned() },
        })
    }
}

/// Files, folders and variables that something was made from, each as it was then.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Inputs {
    paths: BTreeMap<PathBuf, String>,
    variables: BTreeMap<String, String>,
}

impl Inputs {
    /// A folder stands for each file below it.
    pub(super) fn path(&mut self, path: PathBuf) {
        let state = state_of(&path);
        self.paths.insert(path, state);
    }

    pub(super) fn variable(&mut self, name: &str) {
        self.variables.insert(name.to_owned(), value_of(name));
    }

    pub(super) fn hold(&self) -> bool {
        self.variables.iter().all(|(name, value)| value_of(name) == *value) && self.paths.iter().all(|(path, state)| state_of(path) == *state)
    }

    pub(super) fn json(&self) -> String {
        let pairs = |pairs: Vec<(String, &String)>| pairs.iter().map(|(a, b)| format!("[{},{}]", quoted(a), quoted(b))).collect::<Vec<_>>().join(",");
        let paths = self.paths.iter().map(|(p, s)| (p.to_string_lossy().into_owned(), s)).collect();
        format!("{{\"paths\":[{}],\"variables\":[{}]}}", pairs(paths), pairs(self.variables.iter().map(|(n, v)| (n.clone(), v)).collect()))
    }

    pub(super) fn read(json: &Json) -> Option<Self> {
        let pairs = |key: &str| json.get(key).array().iter().map(|pair| <[String; 2]>::try_from(pair.strings()).ok()).collect::<Option<Vec<_>>>();
        Some(Self {
            paths: pairs("paths")?.into_iter().map(|[path, state]| (PathBuf::from(path), state)).collect(),
            variables: pairs("variables")?.into_iter().map(|[name, value]| (name, value)).collect(),
        })
    }
}

/// A digest, since a variable may hold a secret.
fn value_of(name: &str) -> String {
    std::env::var_os(name).map_or("unset".into(), |value| super::host::digest(&[&value.to_string_lossy()]))
}

fn state_of(path: &Path) -> String {
    if !path.is_dir() {
        return FileStamp::of(path).map_or("absent".into(), FileStamp::encode);
    }
    let mut files = Vec::new();
    if super::collect_dir_files(path, path, true, &mut files).is_err() {
        return "unreadable".into();
    }
    files.sort();
    let stamps: Vec<String> = files.iter().map(|(place, file)| format!("{place} {}", FileStamp::of(file).map_or("absent".into(), FileStamp::encode))).collect();
    super::host::digest(&[&stamps.join("\n")])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inputs_hold_until_a_file_below_a_folder_changes() {
        let root = std::env::temp_dir().join(format!("danger-inputs-{}", std::process::id()));
        std::fs::create_dir_all(root.join("c/deep")).unwrap();
        std::fs::write(root.join("c/deep/a.h"), "1").unwrap();
        let mut inputs = Inputs::default();
        inputs.path(root.join("c"));
        inputs.path(root.join("absent"));
        inputs.variable("DANGER_NO_SUCH_VARIABLE");
        let inputs = Inputs::read(&Json::parse(&inputs.json()).unwrap()).unwrap();
        assert!(inputs.hold());
        std::fs::write(root.join("c/deep/b.h"), "2").unwrap();
        assert!(!inputs.hold(), "a new file");
        std::fs::remove_file(root.join("c/deep/b.h")).unwrap();
        assert!(inputs.hold());
        std::fs::write(root.join("absent"), "").unwrap();
        assert!(!inputs.hold(), "a file that was not there");
        std::fs::remove_dir_all(root).unwrap();
    }
}
