//! What a build has already done to a file, and what it read, so that an edit repeats only its own work.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Component, Path, PathBuf};

use super::cfg::Cfg;
use super::host::{MacroCrate, MacroDef, MacroKind};
use super::json::Json;
use super::rewrite::{Rewriter, Scope};
use crate::cli::quoted;
use crate::daemon::FileStamp;

thread_local! {
    static LINKS: RefCell<Links> = RefCell::default();
}

/// A rewrite calls this before it looks at any file but the one that it was given.
pub(super) fn reads_another(path: &Path) {
    LINKS.with_borrow_mut(|links| links.read.insert(plain(path)));
}

/// A rewrite calls this before it does what depends on the files before it: a procedural macro
/// numbers its expansions, can keep state, and can read any file of the package.
pub(super) fn runs_in_order() {
    LINKS.with_borrow_mut(|links| links.in_order = true);
}

/// `path` without `.` and `..`.
fn plain(path: &Path) -> PathBuf {
    let mut plain = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                plain.pop();
            }
            part => plain.push(part),
        }
    }
    plain
}

/// What one rewrite depended on besides its file.
#[derive(Default)]
struct Links {
    read: BTreeSet<PathBuf>,
    in_order: bool,
}

/// What the rewrites of a crate's files depended on besides each one's own text.
#[derive(Clone, Debug, Default, PartialEq)]
pub(super) struct Linked {
    /// The files that have to be rewritten after every edit, in this order.
    pub again: Vec<PathBuf>,
    /// The files whose text is part of another.
    pub read: BTreeSet<PathBuf>,
    /// The files that have text of the build script's `OUT_DIR` in them.
    pub made: BTreeSet<PathBuf>,
    /// Whether no edit can be repeated by itself.
    pub is_tangled: bool,
}

impl Linked {
    /// `root` is the crate's staged folder, and `place` the file's below it. Paths below `root` are
    /// kept without it.
    fn add(&mut self, root: &Path, place: &Path, links: Links, out_dir: Option<&Path>) {
        self.is_tangled |= links.in_order && !links.read.is_empty();
        if links.in_order {
            self.again.push(place.to_owned());
        }
        for path in links.read {
            if !links.in_order && out_dir.is_some_and(|made| path.starts_with(made)) {
                self.made.insert(place.to_owned());
                continue;
            }
            match path.strip_prefix(root) {
                Ok(place) => self.read.insert(place.to_owned()),
                // It leaves the staged folder, so it's not the path of a file that is edited.
                Err(_) if root.parent().is_some_and(|units| path.starts_with(units)) => {
                    self.is_tangled = true;
                    false
                }
                Err(_) => self.read.insert(path),
            };
        }
    }

    fn reads(&self, place: &Path, path: &Path) -> bool {
        self.is_tangled || self.read.contains(place) || self.read.contains(path)
    }

    pub(super) fn json(&self) -> String {
        let paths = |paths: Vec<&PathBuf>| list(&paths.iter().map(|path| path.to_string_lossy().into_owned()).collect::<Vec<_>>());
        format!(
            "{{\"again\":{},\"read\":{},\"made\":{},\"is_tangled\":{}}}",
            paths(self.again.iter().collect()),
            paths(self.read.iter().collect()),
            paths(self.made.iter().collect()),
            self.is_tangled
        )
    }

    pub(super) fn from_json(json: &Json) -> Option<Self> {
        let Json::Bool(is_tangled) = json.get("is_tangled") else { return None };
        let paths = |key: &str| json.get(key).strings().into_iter().map(PathBuf::from);
        Some(Self { again: paths("again").collect(), read: paths("read").collect(), made: paths("made").collect(), is_tangled: *is_tangled })
    }
}

fn list(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|item| quoted(item)).collect::<Vec<_>>().join(","))
}

/// The rewritten text of single files.
pub(super) struct Memo {
    pub dir: PathBuf,
    /// Everything else that decides a rewrite.
    pub seed: String,
}

impl Memo {
    fn place(&self, place: &Path, text: &str) -> PathBuf {
        let mut hasher = super::UnitHasher::new(&self.seed);
        hasher.update_str(&place.to_string_lossy());
        hasher.update_str(text);
        self.dir.join(hasher.finish())
    }

    /// The rewritten text, and the files that it took in, if those are as they were.
    fn known(&self, root: &Path, at: &Path, text: &str) -> Option<(String, BTreeSet<PathBuf>)> {
        let kept = std::fs::read_to_string(at).ok()?;
        let (kind, mut rest) = kept.split_once('\n')?;
        let count: usize = match kind {
            "same" => return Some((text.to_owned(), BTreeSet::new())),
            "text" => 0,
            _ => kind.strip_prefix("read ")?.parse().ok()?,
        };
        let mut read = BTreeSet::new();
        for _ in 0..count {
            let (line, after) = rest.split_once('\n')?;
            let (digest, path) = line.split_once(' ')?;
            // It joins to an absolute path as that path.
            let path = root.join(path);
            if digest_of(&path)? != digest {
                return None;
            }
            read.insert(path);
            rest = after;
        }
        Some((rest.to_owned(), read))
    }

    fn keep(&self, root: &Path, at: &Path, text: &str, rewritten: &str, read: &BTreeSet<PathBuf>) {
        let mut kept = match read.len() {
            0 if rewritten == text => "same\n".to_owned(),
            0 => "text\n".to_owned(),
            count => format!("read {count}\n"),
        };
        for path in read {
            let place = path.strip_prefix(root).unwrap_or(path);
            let (Some(digest), Some(place)) = (digest_of(path), place.to_str().filter(|it| !it.contains('\n'))) else { return };
            kept.push_str(&format!("{digest} {place}\n"));
        }
        if kept != "same\n" {
            kept.push_str(rewritten);
        }
        let part = at.with_extension(format!("{}.part", std::process::id()));
        let written = std::fs::create_dir_all(&self.dir).and_then(|()| std::fs::write(&part, kept));
        if written.and_then(|()| std::fs::rename(&part, at)).is_err() {
            let _ = std::fs::remove_file(&part);
        }
    }
}

fn digest_of(path: &Path) -> Option<String> {
    let mut hasher = super::UnitHasher::new("read");
    hasher.update_str(&std::fs::read_to_string(path).ok()?);
    Some(hasher.finish())
}

/// The rewritten `text` of the file at `place` below `root`, and `linked` gets what else it depends on.
pub(super) fn rewrite(memo: Option<&Memo>, root: &Path, place: &Path, text: &str, rewriter: &mut Rewriter<'_>, linked: &mut Linked) -> Result<String, String> {
    let made = rewriter.scope.out_dir.as_ref().map(|(made, _)| made.as_path());
    let at = memo.map(|memo| (memo, memo.place(place, text)));
    if let Some((known, read)) = at.as_ref().and_then(|(memo, at)| memo.known(root, at, text)) {
        if !read.is_empty() {
            linked.add(root, place, Links { read, in_order: false }, made);
        }
        return Ok(known);
    }
    LINKS.take();
    let rewritten = rewriter.file(text, root.join(place).parent().unwrap_or(root));
    let links = LINKS.take();
    if let (Some((memo, at)), Ok(rewritten)) = (&at, &rewritten) {
        // Only builds write these, so none has changed since the rewrite read it.
        let is_ours = |path: &PathBuf| path.starts_with(root) || made.is_some_and(|made| path.starts_with(made));
        if !links.in_order && links.read.iter().all(is_ours) {
            memo.keep(root, at, text, rewritten, &links.read);
        }
    }
    linked.add(root, place, links, made);
    rewritten
}

/// A local crate whose files can be rewritten one by one, so that an edit of one needs only it and
/// those where a procedural macro runs.
pub(super) struct Alone {
    pub unit: String,
    /// The crate's root file in its package.
    pub root: PathBuf,
    /// Whether Rattle reads the package itself.
    pub is_direct: bool,
    pub scope: Scope,
    pub memo: Memo,
    pub linked: Linked,
    /// The procedural macros in reach.
    pub macros: HashMap<String, MacroCrate>,
    /// The package's files that are not code, if a macro could have read one.
    pub resources: Option<String>,
}

impl Alone {
    /// The place in the package of a file at `path`.
    pub(super) fn place<'a>(&self, path: &'a Path) -> Option<&'a Path> {
        path.strip_prefix(&self.scope.source_dir.as_ref()?.1).ok()
    }

    pub(super) fn resources_hold(&self) -> bool {
        self.resources.is_none() || self.scope.source_dir.as_ref().is_some_and(|(_, package)| resources_of(package) == self.resources)
    }

    /// Whether staging the file at `place` waits for [`Self::staged_again`].
    pub(super) fn is_again(&self, place: &Path) -> bool {
        self.linked.again.iter().any(|again| again == place)
    }

    /// What staging makes of the file at `place` with this text, or None if the whole crate has to
    /// be prepared again.
    pub(super) fn staged(&self, place: &Path, path: &Path, text: &str) -> Option<String> {
        if self.linked.reads(place, path) || (place == self.root && super::macro_use_crates(text) != self.scope.macro_use) {
            return None;
        }
        if self.is_again(place) {
            return Some(text.to_owned());
        }
        let mut linked = Linked::default();
        let rewritten = self.rewriting(|root, rewriter| rewrite(Some(&self.memo), root, place, &plain_code(place, text), rewriter, &mut linked).ok())?;
        self.knows(&linked).then_some(rewritten)
    }

    /// Whether `linked`, of one file that was rewritten again, has nothing new, so that an edit of what
    /// that file read is still found.
    fn knows(&self, linked: &Linked) -> bool {
        // It was read as staged, which is not always as it was when the whole crate was prepared.
        let is_plain = |place: &PathBuf| {
            place.is_absolute()
                || self.scope.source_dir.as_ref().is_some_and(|(staged, package)| {
                    let text = std::fs::read(package.join(place)).ok();
                    text.is_some() && text == std::fs::read(staged.join(place)).ok()
                })
        };
        !linked.is_tangled
            && linked.again.is_empty()
            && linked.made.is_subset(&self.linked.made)
            && linked.read.is_subset(&self.linked.read)
            && linked.read.iter().all(is_plain)
    }

    /// Every file of the build script's `OUT_DIR`, and every one with text of those, as staged. None if
    /// the whole crate has to be prepared again.
    pub(super) fn staged_made(&self) -> Option<Vec<(PathBuf, Vec<u8>)>> {
        let ((staged, package), (made, copy)) = (self.scope.source_dir.as_ref()?, self.scope.out_dir.as_ref()?);
        // A macro may read any file there.
        if self.is_direct || self.linked.is_tangled || !self.linked.again.is_empty() {
            return None;
        }
        let copy = copy.strip_prefix(staged).ok()?;
        let mut files = Vec::new();
        super::collect_dir_files(made, made, true, &mut files).ok()?;
        let mut places: Vec<(PathBuf, PathBuf)> = files.into_iter().map(|(name, file)| (copy.join(name), file)).collect();
        let is_code = |place: &Path| place.extension().is_some_and(|it| it == "rs" || it == "dg");
        for place in self.linked.made.iter().filter(|place| !place.starts_with(copy)) {
            places.push((place.clone(), package.join(place)));
        }
        self.rewriting(|root, rewriter| {
            let mut all = Vec::new();
            for (place, file) in places {
                let bytes = std::fs::read(file).ok()?;
                if !is_code(&place) {
                    all.push((place, bytes));
                    continue;
                }
                let text = String::from_utf8(bytes).ok()?;
                let text = if place.starts_with(copy) { Cow::Borrowed(text.as_str()) } else { plain_code(&place, &text) };
                let mut linked = Linked::default();
                let rewritten = rewrite(Some(&self.memo), root, &place, &text, rewriter, &mut linked).ok()?;
                if !self.knows(&linked) {
                    return None;
                }
                all.push((place, rewritten.into_bytes()));
            }
            Some(all)
        })
    }

    /// Every file where a procedural macro runs, with its staged text, or None if the whole crate has
    /// to be prepared again.
    pub(super) fn staged_again(&self) -> Option<Vec<(&Path, String)>> {
        let package = &self.scope.source_dir.as_ref()?.1;
        self.rewriting(|root, rewriter| {
            let mut staged = Vec::new();
            for place in &self.linked.again {
                let text = std::fs::read_to_string(package.join(place)).ok()?;
                let mut linked = Linked::default();
                staged.push((place.as_path(), rewrite(None, root, place, &plain_code(place, &text), rewriter, &mut linked).ok()?));
                if linked.is_tangled || !linked.read.is_empty() {
                    return None;
                }
            }
            Some(staged)
        })
    }

    fn rewriting<T>(&self, then: impl FnOnce(&Path, &mut Rewriter<'_>) -> Option<T>) -> Option<T> {
        let mut expanders = HashMap::new();
        let mut rewriter = Rewriter { scope: &self.scope, macros: &self.macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new() };
        then(&self.scope.source_dir.as_ref()?.0, &mut rewriter)
    }

    pub(super) fn json(&self) -> String {
        let path = |path: &Path| quoted(&path.to_string_lossy());
        let lists = |lists: Vec<Vec<String>>| format!("[{}]", lists.iter().map(|items| list(items)).collect::<Vec<_>>().join(","));
        let pairs = |items: Vec<(&String, &String)>| lists(items.into_iter().map(|(a, b)| vec![a.clone(), b.clone()]).collect());
        let folders = |folders: &Option<(PathBuf, PathBuf)>| folders.as_ref().map_or("null".into(), |(a, b)| format!("[{},{}]", path(a), path(b)));
        let Scope { reach, definitions: _, macro_use, cfg, out_dir, source_dir, env } = &self.scope;
        let Cfg { features, options, valued, debug_assertions, target_arch, target_os, target_vendor } = cfg;
        let reach = reach.iter().map(|(name, reached)| {
            std::iter::once(name.clone()).chain(reached.iter().flat_map(|(distance, package)| [distance.to_string(), package.clone()])).collect()
        });
        let definitions = self.macros.iter().flat_map(|(package, it)| {
            it.definitions.iter().map(|MacroDef { kind, name, function, helpers }| {
                [package, kind.word(), name, function].map(str::to_owned).into_iter().chain(helpers.iter().cloned()).collect()
            })
        });
        let expanders = self.macros.iter().map(|(package, it)| vec![package.clone(), it.expander.to_string_lossy().into_owned()]);
        let fields = [
            ("unit", quoted(&self.unit)),
            ("root", path(&self.root)),
            ("is_direct", self.is_direct.to_string()),
            ("memo", path(&self.memo.dir)),
            ("seed", quoted(&self.memo.seed)),
            ("linked", self.linked.json()),
            ("resources", self.resources.as_deref().map_or("null".into(), quoted)),
            ("reach", lists(reach.collect())),
            ("expanders", lists(expanders.collect())),
            ("definitions", lists(definitions.collect())),
            ("macro_use", list(macro_use)),
            ("out_dir", folders(out_dir)),
            ("source_dir", folders(source_dir)),
            ("env", pairs(env.iter().collect())),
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
        let mut macros: HashMap<String, MacroCrate> =
            pairs("expanders")?.into_iter().map(|(package, expander)| (package, MacroCrate { definitions: Vec::new(), expander: expander.into() })).collect();
        for definition in json.get("definitions").array() {
            let mut words = definition.strings().into_iter();
            let found = macros.get_mut(&words.next()?)?;
            let (kind, name, function) = (MacroKind::of_word(&words.next()?)?, words.next()?, words.next()?);
            found.definitions.push(MacroDef { kind, name, function, helpers: words.collect() });
        }
        let mut reach = HashMap::new();
        for reached in json.get("reach").array() {
            let words = reached.strings();
            let (name, packages) = words.split_first()?;
            let packages = packages.chunks(2).map(|it| Some((it.first()?.parse().ok()?, it.get(1)?.clone()))).collect::<Option<Vec<_>>>()?;
            reach.insert(name.clone(), packages);
        }
        Some(Self {
            unit: json.get("unit").str()?.to_owned(),
            root: path("root")?,
            is_direct: is("is_direct")?,
            scope: Scope {
                reach,
                definitions: macros.iter().map(|(package, it)| (package.clone(), it.definitions.clone())).collect(),
                macro_use: json.get("macro_use").strings(),
                cfg,
                out_dir: folders("out_dir"),
                source_dir: folders("source_dir"),
                env: pairs("env")?.into_iter().collect(),
            },
            memo: Memo { dir: path("memo")?, seed: json.get("seed").str()?.to_owned() },
            linked: Linked::from_json(json.get("linked"))?,
            macros,
            resources: json.get("resources").str().map(str::to_owned),
        })
    }
}

/// The text that staging starts from.
fn plain_code<'a>(place: &Path, text: &'a str) -> Cow<'a, str> {
    place.extension().filter(|e| *e == "dg").and_then(|_| crate::claims::plain_native(text)).map_or(Cow::Borrowed(text), Cow::Owned)
}

/// The names and stamps of the package's files that are not code.
pub(super) fn resources_of(package: &Path) -> Option<String> {
    let mut files = Vec::new();
    super::collect_dir_files(package, package, true, &mut files).ok()?;
    files.retain(|(_, path)| !super::stage::code(path));
    files.sort();
    Some(stamps_of(&files))
}

fn stamps_of(files: &[(String, PathBuf)]) -> String {
    let stamps: Vec<String> = files.iter().map(|(place, file)| format!("{place} {}", FileStamp::of(file).map_or("absent".into(), FileStamp::encode))).collect();
    super::host::digest(&[&stamps.join("\n")])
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

    pub(super) fn extend(&mut self, other: Self) {
        self.paths.extend(other.paths);
        self.variables.extend(other.variables);
    }

    /// The path as it was before, in this state.
    pub(super) fn path_as(&mut self, path: PathBuf, state: String) {
        self.paths.insert(path, state);
    }

    /// The same inputs as they are now.
    pub(super) fn state(&self, path: &Path) -> Option<&str> {
        self.paths.get(path).map(String::as_str)
    }

    pub(super) fn now(&self) -> Self {
        Self {
            paths: self.paths.keys().map(|path| (path.clone(), state_of(path))).collect(),
            variables: self.variables.keys().map(|name| (name.clone(), value_of(name))).collect(),
        }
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

/// Of a folder, it has the stamp of each file below.
pub(super) fn state_of(path: &Path) -> String {
    if !path.is_dir() {
        return FileStamp::of(path).map_or("absent".into(), FileStamp::encode);
    }
    let mut files = Vec::new();
    if super::collect_dir_files(path, path, true, &mut files).is_err() {
        return "unreadable".into();
    }
    files.sort();
    stamps_of(&files)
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
