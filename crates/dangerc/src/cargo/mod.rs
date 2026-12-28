//! `danger build` of a Cargo package: Cargo resolves dependencies and runs build scripts, the host
//! runs procedural macros, and the fork compiles every crate on the build host.
//! `docs/rust-reach.md`, "Cargo, build scripts and procedural macros", gives the design.

pub mod cfg;
mod direct;
pub(crate) use direct::direct_files;
mod fast;
mod forms;
mod host;
pub(crate) mod json;
mod metadata;
pub(crate) use metadata::target_directory;
mod native;
mod patches;
mod port;
pub(crate) mod rattle;
mod rattle_graph;
pub use native::dispatch;
pub(crate) use native::protect_program_args;
mod rewrite;
pub(crate) use rewrite::unquote;
mod scripts;
mod stage;
mod tokens;

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::ffi::OsStr;
use std::io::{BufRead, BufReader, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use crate::backend::{self, Backend, LIBRARY_SCRIPT};
use cfg::Cfg;
pub use metadata::Selection;
use metadata::{Graph, Package, Target, TargetPlatform};
use rewrite::{Rewriter, Scope, OUT_COPY};

const BUILD_SCRIPT: &str = include_str!("../../../../scripts/cargo-build.sh");
const VERDICT_SCRIPT: &str = include_str!("../../../../scripts/cargo-verdict.sh");
const END_OF_TEXT: &str = "__DANGER_END_OF_TEXT__";

/// What `danger build` was asked to build from a Cargo package.
#[derive(Clone)]
pub struct Request {
    pub manifest: PathBuf,
    pub bin: Option<String>,
    /// Build a `[[bench]]` target of the package.
    pub bench: Option<String>,
    /// Compile the package's library and every crate below it, and link nothing.
    pub lib: bool,
    pub backend: Backend,
    pub target: backend::Target,
    pub release: bool,
    /// Prove the package with Rattle's antt theorem/verdict pipeline before linking.
    pub verdict: bool,
    /// Allow unproved third-party dependency crates as explicit trusted boundaries while
    /// still requiring the root crate itself to pass its antt proof.
    pub trust_deps: bool,
    pub target_cpu: Option<String>,
    pub output: Option<PathBuf>,
    pub selection: Selection,
}

mod check;
pub(crate) mod checkers;
pub(crate) mod models;
pub(crate) mod panic;
pub(crate) use check::{check, prepare_check};

pub(crate) fn module_name(name: &str) -> String {
    let name = name
        .trim()
        .trim_start_matches("crate::")
        .trim_start_matches("src/")
        .trim_end_matches(".dg");
    match name {
        "<root>" | "crate" => String::new(),
        _ => name.replace('/', "::"),
    }
}

/// Every `.dg` module under `package_dir/src`, as `(module_path, file_path)` pairs.
/// `src/foo.dg` -> `"foo"`, `src/foo/mod.dg` -> `"foo"`, `src/a/b.dg` -> `"a::b"`,
/// `src/lib.dg` or `src/main.dg` -> `""`.
pub fn dg_modules(package_dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let src = package_dir.join("src");
    if !src.is_dir() {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    fn walk(src: &Path, dir: &Path, found: &mut Vec<(String, PathBuf)>) -> Result<(), String> {
        let entries =
            std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
            let path = entry.path();
            let kind = entry
                .file_type()
                .map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
            if kind.is_dir() {
                walk(src, &path, found)?;
            } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "dg") {
                let rel = path.strip_prefix(src).unwrap_or(&path);
                let mut parts: Vec<String> = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().to_string())
                    .collect();
                if let Some(last) = parts.last_mut() {
                    if let Some(stem) = last.strip_suffix(".dg") {
                        *last = stem.to_string();
                    }
                }
                if parts.len() == 1 && matches!(parts[0].as_str(), "lib" | "main") {
                    parts.clear();
                } else if parts.last().is_some_and(|last| last == "mod") {
                    parts.pop();
                }
                found.push((parts.join("::"), path));
            }
        }
        Ok(())
    }
    walk(&src, &src, &mut found)?;
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

/// A .dg file can also be plain Rust (e.g. a port with shared sources).
/// Only top-level Danger declarations switch check/test into model mode.
pub fn model_modules(package_dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    discover_models(package_dir, false)
}

fn discover_models(package_dir: &Path, first_only: bool) -> Result<Vec<(String, PathBuf)>, String> {
    let mut models = Vec::new();
    for (name, path) in dg_modules(package_dir)? {
        let text = std::fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let tokens = tokens::Tokens::lex(&text).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut i = 0;
        while i < tokens.len() {
            if matches!(tokens.kind(i), Some(tokens::Kind::Open(_))) {
                i = tokens.partner[i] + 1;
                continue;
            }
            if matches!(
                tokens.spelling(i),
                "proc"
                    | "process"
                    | "model"
                    | "expect"
                    | "invariant"
                    | "property"
                    | "spec"
                    | "monitor"
            ) && matches!(
                tokens.kind(i + 1),
                Some(tokens::Kind::Ident | tokens::Kind::Open(b'{') | tokens::Kind::Punct(b'+'))
            ) && (i == 0
                || !matches!(
                    tokens.spelling(i - 1),
                    "fn" | "mod" | "struct" | "enum" | "union" | "type" | "trait" | "impl" | "use"
                ))
            {
                models.push((name, path));
                if first_only {
                    return Ok(models);
                }
                break;
            }
            i += 1;
        }
    }
    Ok(models)
}

/// Rewrites a crate root so `main()` calls `crate::<module>::__dg_model_main()` instead of its
/// normal entry point, keeping all sibling modules and `crate::` items intact.
fn rewrite_main_for_model(text: &str, module: &str) -> String {
    if module.is_empty() {
        return text.to_string();
    }
    let mut out = text.to_string();
    if let Ok(tokens) = tokens::Tokens::lex(text) {
        let mut depth: usize = 0;
        let mut replace_span: Option<(usize, usize)> = None;
        for i in 0..tokens.len() {
            match tokens.kind(i) {
                Some(tokens::Kind::Open(_)) => depth += 1,
                Some(tokens::Kind::Close(_)) => depth = depth.saturating_sub(1),
                _ => {}
            }
            if depth == 0
                && tokens.is_ident(i, "fn")
                && tokens.is_ident(i + 1, "main")
                && tokens.kind(i + 2) == Some(tokens::Kind::Open(b'('))
            {
                let tok = &tokens.list[i + 1];
                replace_span = Some((tok.start, tok.end));
                break;
            }
        }
        if let Some((start, end)) = replace_span {
            out.replace_range(start..end, "__dg_orig_main");
        }
    }
    out.push_str(&format!(
        "\n#[allow(dead_code)]\nfn main() {{\n    crate::{module}::__dg_model_main();\n}}\n"
    ));
    out
}

/// Promotes private `mod <seg>;` declarations along a nested module path `a::b` to `pub(crate) mod`
/// inside the prepared copy so `crate::a::b::__dg_model_main()` is reachable from the crate root.
fn promote_module_visibility(
    unit_dir: &Path,
    root_folder: &Path,
    module: &str,
) -> Result<(), String> {
    let segments: Vec<_> = module.split("::").filter(|s| !s.is_empty()).collect();
    let mut folder = unit_dir.join(root_folder);
    for window in segments.windows(2) {
        let parent = window[0];
        let child = window[1];
        for ext in ["rs", "rt", "dg"] {
            for file in [
                folder.join(format!("{parent}.{ext}")),
                folder.join(parent).join(format!("mod.{ext}")),
            ] {
                if !file.is_file() {
                    continue;
                }
                let text = std::fs::read_to_string(&file)
                    .map_err(|e| format!("cannot read {}: {e}", file.display()))?;
                if let Some(updated) = expose_model_child(&text, child) {
                    std::fs::write(&file, updated)
                        .map_err(|e| format!("cannot write {}: {e}", file.display()))?;
                }
            }
        }
        folder = folder.join(parent);
    }
    Ok(())
}

/// Change only the staged module declaration. A comment, string or macro
/// body can contain a second copy of the same text. Conditional declarations
/// at file scope all need to be reachable, regardless of the host's cfg.
fn expose_model_child(text: &str, child: &str) -> Option<String> {
    use tokens::Kind;
    let tokens = tokens::Tokens::rattle(text).ok()?;
    let mut edits = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        if matches!(tokens.kind(i), Some(Kind::Open(_))) {
            i = tokens.partner[i] + 1;
            continue;
        }
        if tokens.is_ident(i, "mod")
            && tokens.is_ident(i + 1, child)
            && tokens.is_punct(i + 2, b';')
        {
            let start = tokens.list[i].start;
            if i > 0 && tokens.kind(i - 1) == Some(Kind::Close(b'(')) {
                let open = tokens.partner[i - 1];
                if open > 0 && tokens.is_ident(open - 1, "pub") {
                    if !tokens.is_ident(open + 1, "crate") {
                        edits.push((tokens.list[open].end..tokens.list[i - 1].start, "crate"));
                    }
                    i += 3;
                    continue;
                }
            }
            if i == 0 || !tokens.is_ident(i - 1, "pub") {
                edits.push((start..start, "pub(crate) "));
            }
        }
        i += 1;
    }
    if edits.is_empty() {
        return None;
    }
    let mut result = text.to_owned();
    for (span, replacement) in edits.into_iter().rev() {
        result.replace_range(span, replacement);
    }
    Some(result)
}

/// The manifest that a path names: a `Cargo.toml`, or a folder that has one.
pub fn manifest_of(path: &Path) -> Option<PathBuf> {
    if path.file_name().is_some_and(|name| name == "Cargo.toml") && path.is_file() {
        return Some(path.to_path_buf());
    }
    let inside = path.join("Cargo.toml");
    (path.is_dir() && inside.is_file()).then_some(inside)
}

/// One crate that the fork compiles.
struct Unit {
    /// Its name in the fork's build, unique in the graph.
    name: String,
    package: String,
    target: Target,
    /// Each dependency: what the source calls it, and its unit's name.
    deps: Vec<(String, String)>,
    /// For each name the source calls a dependency by, the package it names.
    dep_packages: Vec<(String, String)>,
}

/// The packages the program's crates come from, each after its dependencies, and the procedural
/// macro packages they use. A procedural macro's own dependencies are the host's, not the program's.
fn target_packages(graph: &Graph, root: &str) -> (Vec<String>, Vec<String>) {
    fn visit(
        graph: &Graph,
        id: &str,
        seen: &mut HashSet<String>,
        order: &mut Vec<String>,
        macros: &mut Vec<String>,
    ) {
        if !seen.insert(id.to_string()) {
            return;
        }
        let is_proc_macro = graph
            .packages
            .get(id)
            .and_then(|package| package.lib.as_ref())
            .is_some_and(|lib| lib.is_proc_macro);
        if is_proc_macro {
            macros.push(id.to_string());
            return;
        }
        for dep in graph.normal_deps(id) {
            visit(graph, &dep.package, seen, order, macros);
        }
        order.push(id.to_string());
    }
    let (mut seen, mut order, mut macros) = (HashSet::new(), Vec::new(), Vec::new());
    visit(graph, root, &mut seen, &mut order, &mut macros);
    (order, macros)
}

/// The procedural macro packages that `start` is or reaches through the program's crates, with
/// their distance.
fn macro_reach(graph: &Graph, start: &str) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut queue = VecDeque::from([(start.to_string(), 0usize)]);
    while let Some((id, distance)) = queue.pop_front() {
        if !seen.insert(id.clone()) {
            continue;
        }
        let is_proc_macro = graph
            .packages
            .get(&id)
            .and_then(|package| package.lib.as_ref())
            .is_some_and(|lib| lib.is_proc_macro);
        if is_proc_macro {
            found.push((distance, id));
            continue;
        }
        for dep in graph.normal_deps(&id) {
            queue.push_back((dep.package, distance + 1));
        }
    }
    found
}

fn identifier(text: &str) -> String {
    text.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// Gives each library a name of its own: its crate name, or with its version when two versions
/// of it are in the program.
fn unit_names(graph: &Graph, packages: &[String]) -> Result<HashMap<String, String>, String> {
    let mut count: HashMap<String, usize> = HashMap::new();
    for id in packages {
        if let Some(lib) = &graph.package(id)?.lib {
            *count.entry(lib.crate_name.clone()).or_default() += 1;
        }
    }
    let mut names = HashMap::new();
    let mut used = HashSet::new();
    for id in packages {
        let package = graph.package(id)?;
        if let Some(lib) = &package.lib {
            let base = if count[&lib.crate_name] > 1 {
                format!("{}_{}", lib.crate_name, identifier(&package.version))
            } else {
                lib.crate_name.clone()
            };
            // A local port and its transitive original may have the same
            // name and version. Keep their directories distinct.
            let mut name = base.clone();
            let mut n = 2;
            while !used.insert(name.clone()) {
                name = format!("{base}_{n}");
                n += 1;
            }
            names.insert(id.clone(), name);
        }
    }
    Ok(names)
}

/// The crates the fork compiles, each after its dependencies; the last is the one asked for.
fn units(graph: &Graph, request: &Request) -> Result<(Vec<Unit>, Vec<String>), String> {
    let root = graph.package(&graph.root)?;
    let (packages, macros) = target_packages(graph, &graph.root);
    let names = unit_names(graph, &packages)?;
    let mut units = Vec::new();
    for id in &packages {
        let package = graph.package(id)?;
        let Some(lib) = package.lib.clone() else {
            continue;
        };
        let mut deps = Vec::new();
        let mut dep_packages = Vec::new();
        for dep in graph.normal_deps(id) {
            dep_packages.push((dep.extern_name.clone(), dep.package.clone()));
            if let Some(name) = names.get(&dep.package) {
                deps.push((dep.extern_name, name.clone()));
            }
        }
        units.push(Unit {
            name: names[id].clone(),
            package: id.clone(),
            target: lib,
            deps,
            dep_packages,
        });
    }
    if request.lib {
        if root.lib.is_none() {
            return Err(format!(
                "{} has no library; build one of its binaries",
                root.name
            ));
        }
        if units.last().map(|unit| &unit.package) != Some(&graph.root) {
            return Err(format!(
                "{}'s library is a procedural macro, which runs on the host, not on Danger",
                root.name
            ));
        }
        return Ok((units, macros));
    }
    let bin = if let Some(name) = &request.bench {
        root.benches
            .iter()
            .find(|bench| &bench.name == name)
            .cloned()
            .ok_or_else(|| format!("{} has no benchmark {name}", root.name))?
    } else {
        match (&request.bin, root.bins.as_slice()) {
            (Some(name), bins) => bins
                .iter()
                .find(|bin| &bin.name == name)
                .cloned()
                .ok_or_else(|| format!("{} has no binary {name}", root.name))?,
            (None, [only]) => only.clone(),
            (None, []) => {
                return Err(format!(
                    "{} has no binary; `--lib` compiles its library",
                    root.name
                ))
            }
            (None, bins) => {
                let listed: Vec<&str> = bins.iter().map(|bin| bin.name.as_str()).collect();
                return Err(format!(
                    "{} has several binaries; pick one with --bin: {}",
                    root.name,
                    listed.join(", ")
                ));
            }
        }
    };
    let mut deps = Vec::new();
    let mut dep_packages = Vec::new();
    for dep in graph.normal_deps(&graph.root) {
        dep_packages.push((dep.extern_name.clone(), dep.package.clone()));
        if let Some(name) = names.get(&dep.package) {
            deps.push((dep.extern_name, name.clone()));
        }
    }
    if let (Some(lib), Some(name)) = (&root.lib, names.get(&graph.root)) {
        deps.push((lib.crate_name.clone(), name.clone()));
        dep_packages.push((lib.crate_name.clone(), graph.root.clone()));
    }
    let taken: HashSet<&String> = names.values().collect();
    let name = if taken.contains(&bin.crate_name) {
        format!("{}_bin", bin.crate_name)
    } else {
        bin.crate_name.clone()
    };
    units.push(Unit {
        name,
        package: graph.root.clone(),
        target: bin,
        deps,
        dep_packages,
    });
    Ok((units, macros))
}

/// The dependencies that a root's `#[macro_use] extern crate` lends to every module.
fn macro_use_crates(text: &str) -> Vec<String> {
    let Ok(tokens) = tokens::Tokens::lex(text) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for index in 0..tokens.len() {
        if tokens.is_punct(index, b'#')
            && tokens.kind(index + 1) == Some(tokens::Kind::Open(b'['))
            && tokens.is_ident(index + 2, "macro_use")
        {
            let mut at = tokens.partner[index + 1] + 1;
            while tokens.is_punct(at, b'#') && tokens.kind(at + 1) == Some(tokens::Kind::Open(b'['))
            {
                at = tokens.partner[at + 1] + 1;
            }
            if tokens.is_ident(at, "pub") {
                at += 1;
            }
            if tokens.is_ident(at, "extern")
                && tokens.is_ident(at + 1, "crate")
                && tokens.kind(at + 2) == Some(tokens::Kind::Ident)
            {
                found.push(tokens.spelling(at + 2).to_string());
            }
        }
    }
    found
}

/// What a package's build script and features make `cfg` see.
fn cfg_of(
    graph: &Graph,
    output: Option<&scripts::Output>,
    id: &str,
    release: bool,
) -> Result<Cfg, String> {
    let platform = graph.platform;
    let mut cfg = Cfg {
        features: graph.node(id).features,
        debug_assertions: !release,
        target_arch: platform.arch.to_string(),
        target_os: platform.os.to_string(),
        target_vendor: platform.vendor.to_string(),
        ..Cfg::default()
    };
    for line in output
        .map(|output| output.cfgs.as_slice())
        .unwrap_or_default()
    {
        match scripts::split_cfg(line)? {
            (name, Some(value)) if name == "feature" => cfg.features.push(value),
            (name, _) if cfg::is_fixed(&name) => {
                return Err(format!("{id}'s build script sets `cfg({line})`, which the target fixes; Danger builds for {}", platform.triple));
            }
            (name, Some(value)) => cfg.valued.push((name, value)),
            (name, None) => cfg.options.push(name),
        }
    }
    match graph.package(id)?.name.as_str() {
        "moxcms" => cfg
            .features
            .retain(|f| !matches!(f.as_str(), "avx" | "avx512" | "sse" | "neon")),
        "zune-jpeg" => cfg
            .features
            .retain(|f| !matches!(f.as_str(), "x86" | "neon" | "portable_simd")),
        _ => {}
    }
    Ok(cfg)
}

/// Every `.rs` file of a prepared crate that may be one of its modules.
/// Reorder `files` so submodules follow the `mod name;` declaration order from `root`, matching
/// `rustc`'s macro-expansion order (required by stateful proc macros such as `enum_dispatch`).
fn order_by_mod_decls(root: &Path, files: &mut Vec<PathBuf>) {
    use std::collections::HashSet;
    let available: HashSet<PathBuf> = files.iter().cloned().collect();
    let mut visited: HashSet<PathBuf> = HashSet::new();
    let mut ordered: Vec<PathBuf> = Vec::with_capacity(files.len());
    fn visit(
        file: &Path,
        available: &HashSet<PathBuf>,
        visited: &mut HashSet<PathBuf>,
        ordered: &mut Vec<PathBuf>,
    ) {
        if !visited.insert(file.to_path_buf()) {
            return;
        }
        if available.contains(file) {
            ordered.push(file.to_path_buf());
        }
        let Ok(text) = std::fs::read_to_string(file) else {
            return;
        };
        let Ok(tokens) = tokens::Tokens::lex(&text) else {
            return;
        };
        let Some(parent) = file.parent() else {
            return;
        };
        let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
        let is_root_or_mod = matches!(stem, "lib" | "main" | "mod");
        let child_dir = if is_root_or_mod {
            parent.to_path_buf()
        } else {
            parent.join(stem)
        };
        let mut i = 0;
        while i < tokens.len() {
            if tokens.is_ident(i, "macro_rules") && tokens.is_punct(i + 1, b'!') {
                let mut at = i + 2;
                if tokens.kind(at) == Some(tokens::Kind::Ident) {
                    at += 1;
                }
                if matches!(tokens.kind(at), Some(tokens::Kind::Open(_))) {
                    i = tokens.partner[at] + 1;
                    continue;
                }
            }
            if tokens.is_ident(i, "mod")
                && tokens.kind(i + 1) == Some(tokens::Kind::Ident)
                && tokens.is_punct(i + 2, b';')
            {
                let name = tokens.spelling(i + 1);
                let direct = child_dir.join(format!("{name}.rs"));
                let nested = child_dir.join(name).join("mod.rs");
                if available.contains(&direct) {
                    visit(&direct, available, visited, ordered);
                } else if available.contains(&nested) {
                    visit(&nested, available, visited, ordered);
                }
                i += 3;
                continue;
            }
            i += 1;
        }
    }
    visit(root, &available, &mut visited, &mut ordered);
    for file in files.iter() {
        if !visited.contains(file) {
            ordered.push(file.clone());
        }
    }
    *files = ordered;
}

fn source_files(dir: &Path, top: bool, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries =
        std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry
            .map_err(|e| format!("cannot read {}: {e}", dir.display()))?
            .path();
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("");
        if top
            && matches!(
                name,
                "tests" | "benches" | "examples" | "build.rs" | "target"
            )
        {
            continue;
        }
        if path.is_dir() {
            source_files(&path, false, found)?;
        } else if name.ends_with(".rs") || name.ends_with(".dg") {
            found.push(path);
        }
    }
    Ok(())
}

fn base64(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut text = String::with_capacity(bytes.len() / 3 * 4 + 80);
    for (index, chunk) in bytes.chunks(3).enumerate() {
        let value = (u32::from(chunk[0]) << 16)
            | (u32::from(*chunk.get(1).unwrap_or(&0)) << 8)
            | u32::from(*chunk.get(2).unwrap_or(&0));
        for position in 0..4 {
            if position <= chunk.len() {
                text.push(ALPHABET[((value >> (18 - 6 * position)) & 63) as usize] as char);
            } else {
                text.push('=');
            }
        }
        if index % 19 == 18 {
            text.push('\n');
        }
    }
    text.push('\n');
    text
}

const UNIT_CACHE_VERSION: &str = "v8";
static CACHE_TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct UnitHasher(u128);

impl UnitHasher {
    fn new(seed: &str) -> Self {
        let mut hasher = Self(0x6c62_272e_07bb_0142_62b8_2175_6295_c58d);
        hasher.update_str(seed);
        hasher
    }

    fn update_raw(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u128::from(byte);
            self.0 = self
                .0
                .wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
        }
    }

    fn update_bytes(&mut self, bytes: &[u8]) {
        self.update_raw(&(bytes.len() as u64).to_le_bytes());
        self.update_raw(bytes);
    }

    fn update_str(&mut self, text: &str) {
        self.update_bytes(text.as_bytes());
    }

    fn finish(self) -> String {
        format!("{:032x}", self.0)
    }
}

fn hash_file(hasher: &mut UnitHasher, path: &Path) -> Result<(), String> {
    let mut file =
        std::fs::File::open(path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let len = file
        .metadata()
        .map_err(|e| format!("cannot inspect {}: {e}", path.display()))?
        .len();
    hasher.update_raw(&len.to_le_bytes());
    let mut buf = [0u8; 16384];
    loop {
        let read = file
            .read(&mut buf)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if read == 0 {
            break;
        }
        hasher.update_raw(&buf[..read]);
    }
    Ok(())
}

fn collect_dir_files(
    root: &Path,
    dir: &Path,
    skip_copy_excluded: bool,
    found: &mut Vec<(String, PathBuf)>,
) -> Result<(), String> {
    let entries =
        std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let kind = entry
            .file_type()
            .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        if kind.is_symlink() {
            continue;
        }
        let name = entry.file_name();
        if skip_copy_excluded
            && matches!(
                name.to_str(),
                Some("target" | ".git" | ".env" | "node_modules")
            )
        {
            continue;
        }
        let path = entry.path();
        if kind.is_dir() {
            if skip_copy_excluded && path.join("CACHEDIR.TAG").is_file() {
                continue;
            }
            collect_dir_files(root, &path, skip_copy_excluded, found)?;
        } else if kind.is_file() {
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            found.push((rel, path));
        }
    }
    Ok(())
}

fn is_binary_build_artifact(rel: &str) -> bool {
    matches!(
        Path::new(rel).extension().and_then(|e| e.to_str()),
        Some("o" | "a" | "so" | "dylib" | "dll" | "lib" | "rlib" | "rmeta" | "d")
    )
}

fn hash_dir_tree(
    hasher: &mut UnitHasher,
    root: &Path,
    skip_copy_excluded: bool,
    fast_binary_stamps: bool,
) -> Result<(), String> {
    let mut files = Vec::new();
    collect_dir_files(root, root, skip_copy_excluded, &mut files)?;
    files.sort_by(|a, b| a.0.cmp(&b.0));
    hasher.update_raw(&(files.len() as u64).to_le_bytes());
    for (rel, path) in files {
        hasher.update_str(&rel);
        if fast_binary_stamps && is_binary_build_artifact(&rel) {
            let stamp = crate::daemon::FileStamp::of(&path)
                .map(crate::daemon::FileStamp::encode)
                .unwrap_or_else(|| "-".into());
            hasher.update_str(&stamp);
        } else {
            hash_file(hasher, &path)?;
        }
    }
    Ok(())
}

fn is_immutable_package(package_id: &str) -> bool {
    !package_id.starts_with("path+")
        && !package_id.contains("(path+")
        && (package_id.starts_with("registry+")
            || package_id.starts_with("git+")
            || package_id.contains("(registry+")
            || package_id.contains("(git+"))
}

fn link_or_copy_dir(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("cannot create {}: {e}", to.display()))?;
    let entries =
        std::fs::read_dir(from).map_err(|e| format!("cannot read {}: {e}", from.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", from.display()))?;
        let kind = entry
            .file_type()
            .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        let src = entry.path();
        let dst = to.join(entry.file_name());
        if kind.is_dir() {
            link_or_copy_dir(&src, &dst)?;
        } else if kind.is_file() && std::fs::hard_link(&src, &dst).is_err() {
            std::fs::copy(&src, &dst).map_err(|e| format!("cannot copy {}: {e}", src.display()))?;
        }
    }
    Ok(())
}

fn read_unit_cache_meta(cache_entry: &Path) -> Option<(usize, bool)> {
    if !cache_entry.join("unit").is_dir() {
        return None;
    }
    let text = std::fs::read_to_string(cache_entry.join(".meta")).ok()?;
    let mut lines = text.lines();
    let expansions = lines.next()?.strip_prefix("expansions=")?.parse().ok()?;
    let rewritten = lines.next()?.strip_prefix("rewritten=")?.parse().ok()?;
    Some((expansions, rewritten))
}

fn save_unit_cache(
    cache_root: &Path,
    cache_entry: &Path,
    unit_dir: &Path,
    expansions: usize,
    rewritten: bool,
) -> Result<(), String> {
    std::fs::create_dir_all(cache_root)
        .map_err(|e| format!("cannot create {}: {e}", cache_root.display()))?;
    let unique = CACHE_TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp = cache_root.join(format!(".tmp-{}-{unique}", std::process::id()));
    if tmp.exists() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    let result = (|| -> Result<(), String> {
        link_or_copy_dir(unit_dir, &tmp.join("unit"))?;
        std::fs::write(
            tmp.join(".meta"),
            format!("expansions={expansions}\nrewritten={rewritten}\n"),
        )
        .map_err(|e| format!("cannot write {}: {e}", tmp.join(".meta").display()))?;
        match std::fs::rename(&tmp, cache_entry) {
            Ok(()) => Ok(()),
            Err(_) if cache_entry.is_dir() => Ok(()),
            Err(e) => Err(format!("cannot publish {}: {e}", cache_entry.display())),
        }
    })();
    if tmp.exists() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    result
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NativeLibKind {
    Static,
    Dylib,
    Framework,
    Unspecified,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NativeLibSpec {
    kind: NativeLibKind,
    name: String,
    verbatim: bool,
}

fn is_safe_lib_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && name != "."
        && name != ".."
        && !name.contains("..")
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
}

fn parse_native_lib(spec: &str) -> Result<NativeLibSpec, String> {
    let spec = spec.trim();
    let (kind, verbatim, name_part) = if let Some((kind_part, rest)) = spec.split_once('=') {
        let mut segments = kind_part.split(':');
        let kind_word = segments.next().unwrap_or("");
        let kind = match kind_word {
            "static" => NativeLibKind::Static,
            "dylib" => NativeLibKind::Dylib,
            "framework" => NativeLibKind::Framework,
            "raw-dylib" => return Err(format!("unsupported Windows native link kind in `{spec}`")),
            other => {
                return Err(format!(
                    "unsupported native library kind `{other}` in `{spec}`"
                ))
            }
        };
        let mut verbatim = false;
        for modifier in segments.flat_map(|seg| seg.split(',')) {
            match modifier {
                "+verbatim" => verbatim = true,
                "-verbatim" => verbatim = false,
                _ => {}
            }
        }
        (kind, verbatim, rest)
    } else {
        (NativeLibKind::Unspecified, false, spec)
    };
    let name = name_part.split(':').next().unwrap_or(name_part).trim();
    if !is_safe_lib_name(name) {
        return Err(format!("unsafe native library name `{spec}`"));
    }
    Ok(NativeLibSpec {
        kind,
        name: name.to_string(),
        verbatim,
    })
}

fn parse_link_search_path(spec: &str) -> Option<PathBuf> {
    let spec = spec.trim();
    if spec.is_empty() {
        return None;
    }
    if let Some((kind, path)) = spec.split_once('=') {
        match kind {
            "native" | "all" | "dependency" | "crate" => {
                (!path.is_empty()).then(|| PathBuf::from(path))
            }
            "framework" => None,
            _ => Some(PathBuf::from(spec)),
        }
    } else {
        Some(PathBuf::from(spec))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArchiveFormat {
    Elf(Option<&'static str>),
    MachO,
    Unknown,
}

fn inspect_object_header(payload: &[u8]) -> ArchiveFormat {
    if payload.len() >= 20 && &payload[0..4] == b"\x7fELF" {
        let machine = match payload[5] {
            1 => u16::from_le_bytes([payload[18], payload[19]]),
            2 => u16::from_be_bytes([payload[18], payload[19]]),
            _ => return ArchiveFormat::Elf(None),
        };
        let arch = match machine {
            0x003e => Some("x86_64"),
            0x00b7 => Some("aarch64"),
            _ => None,
        };
        return ArchiveFormat::Elf(arch);
    }
    if payload.len() >= 4 {
        let magic = [payload[0], payload[1], payload[2], payload[3]];
        if matches!(
            magic,
            [0xcf, 0xfa, 0xed, 0xfe]
                | [0xfe, 0xed, 0xfa, 0xcf]
                | [0xce, 0xfa, 0xed, 0xfe]
                | [0xfe, 0xed, 0xfa, 0xce]
                | [0xca, 0xfe, 0xba, 0xbe]
                | [0xbe, 0xba, 0xfe, 0xca]
                | [0xca, 0xfe, 0xba, 0xbf]
                | [0xbf, 0xba, 0xfe, 0xca]
        ) {
            return ArchiveFormat::MachO;
        }
    }
    ArchiveFormat::Unknown
}

fn inspect_archive_format(bytes: &[u8]) -> ArchiveFormat {
    let direct = inspect_object_header(bytes);
    if direct != ArchiveFormat::Unknown {
        return direct;
    }
    if bytes.len() < 8 || &bytes[0..8] != b"!<arch>\n" {
        return ArchiveFormat::Unknown;
    }
    let mut offset = 8usize;
    while offset + 60 <= bytes.len() {
        let header = &bytes[offset..offset + 60];
        if &header[58..60] != b"`\n" {
            break;
        }
        let name_field = std::str::from_utf8(&header[0..16]).unwrap_or("").trim_end();
        let Ok(size) = std::str::from_utf8(&header[48..58])
            .unwrap_or("")
            .trim()
            .parse::<usize>()
        else {
            break;
        };
        let data_start = offset + 60;
        let data_end = data_start.saturating_add(size).min(bytes.len());
        let member = &bytes[data_start..data_end];
        offset = data_end.saturating_add(size & 1);
        let payload = if let Some(rest) = name_field.strip_prefix("#1/") {
            let Ok(ext_len) = rest.trim().parse::<usize>() else {
                continue;
            };
            if ext_len > member.len() {
                continue;
            }
            let real_name = std::str::from_utf8(&member[..ext_len])
                .unwrap_or("")
                .trim_end_matches('\0');
            if real_name.starts_with("__.SYMDEF") {
                continue;
            }
            &member[ext_len..]
        } else if matches!(name_field, "/" | "//" | "/SYM64/")
            || name_field.starts_with("__.SYMDEF")
        {
            continue;
        } else {
            member
        };
        let found = inspect_object_header(payload);
        if found != ArchiveFormat::Unknown {
            return found;
        }
    }
    ArchiveFormat::Unknown
}

fn validate_native_archive(
    package_name: &str,
    archive_path: &Path,
    target: TargetPlatform,
    host_os: &str,
    host_arch: &str,
    is_local_host: bool,
) -> Result<(), String> {
    let bytes = std::fs::read(archive_path)
        .map_err(|e| format!("cannot read native archive {}: {e}", archive_path.display()))?;
    let format = inspect_archive_format(&bytes);
    if target.os == "linux" {
        match format {
            ArchiveFormat::MachO => {
                return Err(format!(
                    "{package_name}'s native archive {} is a macOS Mach-O library, not a Linux {} ELF archive. \
                     Native C/asm dependencies for `--backend llvm` must be built natively on the Linux target host (or use `danger build --cargo`).",
                    archive_path.display(),
                    target.arch
                ));
            }
            ArchiveFormat::Elf(Some(arch)) if arch != target.arch => {
                return Err(format!(
                    "{package_name}'s native archive {} was built for {arch}, not {}. \
                     Native C/asm dependencies for `--backend llvm` must match the target architecture (or use `danger build --cargo`).",
                    archive_path.display(),
                    target.arch
                ));
            }
            ArchiveFormat::Unknown
                if host_os != target.os || (!is_local_host && host_arch != target.arch) =>
            {
                return Err(format!(
                    "{package_name}'s native archive {} was built on {host_os}/{host_arch} and cannot be linked on {}/{}. \
                     Build native C/asm dependencies natively on the target host (or use `danger build --cargo`).",
                    archive_path.display(),
                    target.os,
                    target.arch
                ));
            }
            ArchiveFormat::Elf(_) | ArchiveFormat::Unknown => {}
        }
    }
    Ok(())
}

struct HostInfo<'a> {
    os: &'a str,
    arch: &'a str,
    is_local: bool,
}

fn stage_native_links(
    prepared_dir: &Path,
    units: &[Unit],
    graph: &Graph,
    outputs: &HashMap<String, scripts::Output>,
    host: HostInfo<'_>,
) -> Result<Vec<String>, String> {
    let platform = graph.platform;
    let mut global_paths: Vec<PathBuf> = Vec::new();
    for unit in units {
        if let Some(output) = outputs.get(&unit.package) {
            for spec in &output.linked_paths {
                if let Some(path) = parse_link_search_path(spec) {
                    if !global_paths.contains(&path) {
                        global_paths.push(path);
                    }
                }
            }
            if let Some(out_dir) = &output.out_dir {
                if !global_paths.contains(out_dir) {
                    global_paths.push(out_dir.clone());
                }
            }
        }
    }

    let native_dir = prepared_dir.join("native");
    let mut staged_names: HashMap<String, PathBuf> = HashMap::new();
    let mut args: Vec<String> = Vec::new();
    let mut seen_args: HashSet<String> = HashSet::new();

    for unit in units {
        let Some(output) = outputs
            .get(&unit.package)
            .filter(|o| !o.linked_libs.is_empty())
        else {
            continue;
        };
        let package = graph.package(&unit.package)?;
        let mut search_paths: Vec<PathBuf> = output
            .linked_paths
            .iter()
            .filter_map(|spec| parse_link_search_path(spec))
            .collect();
        if let Some(out_dir) = &output.out_dir {
            if !search_paths.contains(out_dir) {
                search_paths.push(out_dir.clone());
            }
        }
        for path in &global_paths {
            if !search_paths.contains(path) {
                search_paths.push(path.clone());
            }
        }

        for raw_lib in &output.linked_libs {
            let parsed = parse_native_lib(raw_lib)?;
            if parsed.kind == NativeLibKind::Framework && platform.os != "macos" {
                return Err(format!(
                    "{}'s build script links macOS framework `{}` which cannot be linked into a {} executable. Use `danger build --cargo`.",
                    package.name, parsed.name, platform.triple
                ));
            }
            let mut found_archive = None;
            if matches!(
                parsed.kind,
                NativeLibKind::Static | NativeLibKind::Unspecified
            ) {
                let archive_file = if parsed.verbatim {
                    parsed.name.clone()
                } else {
                    format!("lib{}.a", parsed.name)
                };
                for search_dir in &search_paths {
                    let candidate = search_dir.join(&archive_file);
                    if candidate.is_file() {
                        found_archive = Some((archive_file, candidate));
                        break;
                    }
                }
            }
            if let Some((archive_file, source_path)) = found_archive {
                validate_native_archive(
                    &package.name,
                    &source_path,
                    platform,
                    host.os,
                    host.arch,
                    host.is_local,
                )?;
                std::fs::create_dir_all(&native_dir)
                    .map_err(|e| format!("cannot create {}: {e}", native_dir.display()))?;
                let canonical = source_path
                    .canonicalize()
                    .unwrap_or_else(|_| source_path.clone());
                let staged_name = match staged_names.get(&archive_file) {
                    Some(existing) if existing == &canonical => archive_file.clone(),
                    None => {
                        staged_names.insert(archive_file.clone(), canonical);
                        archive_file.clone()
                    }
                    Some(_) => {
                        let mut candidate = format!("{}-{archive_file}", unit.name);
                        let mut n = 2usize;
                        while staged_names
                            .get(&candidate)
                            .is_some_and(|existing| existing != &canonical)
                        {
                            candidate = format!("{}-{n}-{archive_file}", unit.name);
                            n += 1;
                        }
                        staged_names.entry(candidate.clone()).or_insert(canonical);
                        candidate
                    }
                };
                let dest = native_dir.join(&staged_name);
                if !dest.exists() {
                    std::fs::copy(&source_path, &dest)
                        .map_err(|e| format!("cannot copy {}: {e}", source_path.display()))?;
                }
                let entry = format!("@DIR@/native/{staged_name}");
                if seen_args.insert(entry.clone()) {
                    args.push(entry);
                }
            } else {
                let flag = if parsed.verbatim {
                    format!("-l:{}", parsed.name)
                } else {
                    format!("-l{}", parsed.name)
                };
                if seen_args.insert(flag.clone()) {
                    args.push(flag);
                }
            }
        }
    }

    if !args.is_empty() {
        std::fs::write(
            prepared_dir.join("native-links.txt"),
            args.join("\n") + "\n",
        )
        .map_err(|e| format!("cannot write native-links.txt: {e}"))?;
    }
    Ok(args)
}

struct Prepared {
    dir: PathBuf,
    origins: HashMap<String, PathBuf>,
    program: String,
    expansions: usize,
    // Cargo may rewrite a source file. Rattle stages exact copies, whose
    // scratch directory is removed after the command.
    transformed: bool,
    /// Local crates with no proc-macros, no OUT_DIR, and no source rewrites
    /// that can be read directly from their workspace directory by Rattle.
    direct_units: HashSet<String>,
}

struct PrepareOptions<'a> {
    release: bool,
    model_check: Option<&'a str>,
    allow_native_links: bool,
    is_local_host: bool,
}

#[derive(Default)]
struct PrepareStats {
    cached: usize,
}

struct UnitCacheInput<'a> {
    unit: &'a Unit,
    package: &'a Package,
    relative: &'a Path,
    scope: &'a Scope,
    macros: &'a HashMap<String, host::MacroCrate>,
    out_dir: Option<&'a Path>,
    model_check: Option<&'a str>,
    staged_dir: Option<&'a Path>,
}

fn unit_cache_key(
    input: &UnitCacheInput<'_>,
    expander_hashes: &mut HashMap<String, String>,
) -> Result<String, String> {
    let unit = input.unit;
    let package = input.package;
    let relative = input.relative;
    let scope = input.scope;
    let macros = input.macros;
    let out_dir = input.out_dir;
    let model_check = input.model_check;
    let exe_stamp = crate::daemon::current_exe_stamp();
    let seed = host::digest(&[
        UNIT_CACHE_VERSION,
        exe_stamp,
        &unit.name,
        &package.id,
        &unit.target.edition,
        model_check.unwrap_or(""),
    ]);
    let mut hasher = UnitHasher::new(&seed);
    hasher.update_str(UNIT_CACHE_VERSION);
    hasher.update_str(exe_stamp);
    hasher.update_str(&unit.name);
    hasher.update_str(&package.id);
    hasher.update_str(&relative.to_string_lossy());
    hasher.update_str(&unit.target.edition);
    hasher.update_str(model_check.unwrap_or(""));

    hasher.update_raw(&[u8::from(scope.cfg.debug_assertions)]);
    hasher.update_str(&scope.cfg.target_arch);
    hasher.update_str(&scope.cfg.target_os);
    hasher.update_str(&scope.cfg.target_vendor);

    let mut features = scope.cfg.features.clone();
    features.sort();
    hasher.update_raw(&(features.len() as u64).to_le_bytes());
    for feature in &features {
        hasher.update_str(feature);
    }
    let mut cfg_options = scope.cfg.options.clone();
    cfg_options.sort();
    hasher.update_raw(&(cfg_options.len() as u64).to_le_bytes());
    for option in &cfg_options {
        hasher.update_str(option);
    }
    let mut valued = scope.cfg.valued.clone();
    valued.sort();
    hasher.update_raw(&(valued.len() as u64).to_le_bytes());
    for (k, v) in &valued {
        hasher.update_str(k);
        hasher.update_str(v);
    }

    hasher.update_raw(&(scope.macro_use.len() as u64).to_le_bytes());
    for crate_name in &scope.macro_use {
        hasher.update_str(crate_name);
    }

    let mut reach: BTreeMap<&str, &[(usize, String)]> = BTreeMap::new();
    for (extern_name, reached) in &scope.reach {
        reach.insert(extern_name.as_str(), reached.as_slice());
    }
    let mut reached_macros: BTreeMap<&str, ()> = BTreeMap::new();
    hasher.update_raw(&(reach.len() as u64).to_le_bytes());
    for (extern_name, entries) in reach {
        hasher.update_str(extern_name);
        hasher.update_raw(&(entries.len() as u64).to_le_bytes());
        for (distance, macro_pkg) in entries {
            hasher.update_raw(&(*distance as u64).to_le_bytes());
            hasher.update_str(macro_pkg);
            reached_macros.insert(macro_pkg.as_str(), ());
        }
    }

    hasher.update_raw(&(reached_macros.len() as u64).to_le_bytes());
    for macro_pkg in reached_macros.keys() {
        hasher.update_str(macro_pkg);
        if let Some(found) = macros.get(*macro_pkg) {
            hasher.update_str("present");
            hasher.update_raw(&(found.definitions.len() as u64).to_le_bytes());
            for def in &found.definitions {
                hasher.update_str(def.kind.word());
                hasher.update_str(&def.name);
                hasher.update_str(&def.function);
                hasher.update_raw(&(def.helpers.len() as u64).to_le_bytes());
                for helper in &def.helpers {
                    hasher.update_str(helper);
                }
            }
            let expander_key = match expander_hashes.get(*macro_pkg) {
                Some(cached) => cached.clone(),
                None => {
                    let mut exp_hasher = UnitHasher::new("expander");
                    exp_hasher.update_str(&found.expander.to_string_lossy());
                    if found.expander.is_file() {
                        hash_file(&mut exp_hasher, &found.expander)?;
                    } else {
                        exp_hasher.update_str("missing");
                    }
                    let digest = exp_hasher.finish();
                    expander_hashes.insert((*macro_pkg).to_string(), digest.clone());
                    digest
                }
            };
            hasher.update_str(&expander_key);
        } else {
            hasher.update_str("absent");
        }
    }

    match out_dir {
        Some(dir) if dir.is_dir() => {
            hasher.update_str("out_dir");
            hash_dir_tree(&mut hasher, dir, true, true)?;
        }
        Some(_) => hasher.update_str("out_dir_missing"),
        None => hasher.update_str("no_out_dir"),
    }

    match input.staged_dir {
        Some(staged_dir) => {
            hasher.update_str("staged");
            hash_dir_tree(&mut hasher, staged_dir, true, false)?;
        }
        None => {
            hasher.update_str("immutable");
            hasher.update_str(&package.dir.to_string_lossy());
        }
    }

    Ok(hasher.finish())
}

/// Writes each unit's source, its procedural macros expanded, with `crates.tsv` and
/// `options.txt`, into `work/prepared`.
fn prepare(
    graph: &Graph,
    release: bool,
    work: &Path,
    units: &[Unit],
    outputs: &HashMap<String, scripts::Output>,
    macros: &HashMap<String, host::MacroCrate>,
    model_check: Option<&str>,
) -> Result<Prepared, String> {
    let options = PrepareOptions {
        release,
        model_check,
        allow_native_links: false,
        is_local_host: backend::BuildHost::is_local(),
    };
    let (prepared, _) = prepare_units(graph, work, units, outputs, macros, &options)?;
    Ok(prepared)
}

fn prepare_units(
    graph: &Graph,
    work: &Path,
    units: &[Unit],
    outputs: &HashMap<String, scripts::Output>,
    macros: &HashMap<String, host::MacroCrate>,
    prep: &PrepareOptions<'_>,
) -> Result<(Prepared, PrepareStats), String> {
    let dir = work.join("prepared");
    let keys_dir = dir.join(".keys");
    let _ = std::fs::create_dir_all(&keys_dir);
    let cache_root = work.join("unit-cache");
    let cache_enabled = std::env::var_os("DANGER_UNIT_CACHE").as_deref() != Some(OsStr::new("off"));
    let mut active_units = HashSet::new();
    let mut crates = String::new();
    let mut options: Vec<String> = Vec::new();
    let mut expanders = HashMap::new();
    let mut expander_hashes = HashMap::new();
    let mut reach_cache: HashMap<String, Vec<(usize, String)>> = HashMap::new();
    let mut origins = HashMap::new();
    let mut direct_units = HashSet::new();
    let mut expansions = 0;
    let mut stats = PrepareStats::default();
    let mut patched = BTreeMap::new();
    let last_index = units.len().saturating_sub(1);
    for (unit_index, unit) in units.iter().enumerate() {
        active_units.insert(unit.name.clone());
        let package: &Package = graph.package(&unit.package)?;
        let copy = dir.join("units").join(&unit.name);
        origins.insert(unit.name.clone(), package.dir.clone());
        let relative = unit
            .target
            .root
            .strip_prefix(&package.dir)
            .map_err(|_| {
                format!(
                    "{}'s root {} is outside its folder",
                    package.name,
                    unit.target.root.display()
                )
            })?
            .to_path_buf();
        let root_folder = relative.parent().map(Path::to_path_buf).unwrap_or_default();
        let output = outputs.get(&unit.package);
        if !prep.allow_native_links {
            if let Some(output) = output.filter(|output| !output.linked_libs.is_empty()) {
                return Err(format!(
                    "{}'s build script links native code ({}). Use `danger build --backend llvm --unproved`, `danger build --backend rattle` (x86_64), or `danger build --cargo` for native dependencies. \
                     For proved builds, supply a Rust implementation in [package.metadata.danger.rattle.dependencies].",
                    package.name,
                    output.linked_libs.join(", ")
                ));
            }
        }

        let immutable = is_immutable_package(&package.id);
        let coverage = patches::coverage(package, immutable);
        if let Some(coverage) = coverage {
            patched.insert(format!("{} {}", package.name, package.version), coverage);
        }
        let mut scope = Scope {
            cfg: cfg_of(graph, output, &unit.package, prep.release)?,
            out_dir: None,
            patched: coverage.map(|_| package.name.clone()),
            ..Scope::default()
        };
        for (extern_name, dep_package) in &unit.dep_packages {
            let reached = reach_cache
                .entry(dep_package.clone())
                .or_insert_with(|| macro_reach(graph, dep_package))
                .clone();
            scope.reach.insert(extern_name.clone(), reached);
        }
        for reached in scope.reach.values() {
            for (_, macro_package) in reached {
                if let Some(found) = macros.get(macro_package) {
                    scope
                        .definitions
                        .insert(macro_package.clone(), found.definitions.clone());
                }
            }
        }
        let root_text = std::fs::read_to_string(&unit.target.root)
            .map_err(|e| format!("cannot read {}: {e}", unit.target.root.display()))?;
        scope.macro_use = macro_use_crates(&root_text);

        let unit_model_check = (unit_index == last_index)
            .then_some(prep.model_check)
            .flatten();
        let mut unit_rewrote_any = false;
        if !cache_enabled {
            if copy.exists() {
                let _ = std::fs::remove_dir_all(&copy);
            }
            let _ = std::fs::remove_file(keys_dir.join(&unit.name));
            stage::package(&package.dir, &copy, &unit.target.root, work)?;
        }

        let (cache_key, cache_entry) = if cache_enabled {
            let key = unit_cache_key(
                &UnitCacheInput {
                    unit,
                    package,
                    relative: &relative,
                    scope: &scope,
                    macros,
                    out_dir: output.and_then(|o| o.out_dir.as_deref()),
                    model_check: unit_model_check,
                    staged_dir: (!immutable).then_some(package.dir.as_path()),
                },
                &mut expander_hashes,
            )?;
            let entry = cache_root.join(format!("{}-{key}", unit.name));
            (Some(key), Some(entry))
        } else {
            (None, None)
        };

        if let Some((cached_expansions, rewritten)) =
            cache_entry.as_deref().and_then(read_unit_cache_meta)
        {
            let stamp = keys_dir.join(&unit.name);
            let already_staged = copy.exists()
                && cache_key
                    .as_deref()
                    .is_some_and(|k| std::fs::read_to_string(&stamp).ok().as_deref() == Some(k));
            if !already_staged {
                if copy.exists() {
                    let _ = std::fs::remove_dir_all(&copy);
                }
                link_or_copy_dir(&cache_entry.as_ref().unwrap().join("unit"), &copy)?;
                if let Some(k) = &cache_key {
                    let _ = std::fs::write(&stamp, k);
                }
            }
            expansions += cached_expansions;
            // include! and type-form rewrites need staging even when
            // no procedural macro ran.
            unit_rewrote_any = rewritten;
            stats.cached += 1;
        } else {
            if cache_enabled {
                if copy.exists() {
                    let _ = std::fs::remove_dir_all(&copy);
                }
                let _ = std::fs::remove_file(keys_dir.join(&unit.name));
                stage::package(&package.dir, &copy, &unit.target.root, work)?;
            }
            let out_copy = copy.join(&root_folder).join(OUT_COPY);
            scope.out_dir = match output.and_then(|output| output.out_dir.clone()) {
                Some(original) => {
                    host::copy_package(&original, &out_copy)?;
                    Some((original, out_copy))
                }
                None => None,
            };

            scope.source_dir = Some((copy.clone(), package.dir.clone()));
            if let Some(output) = output {
                for (k, v) in &output.env {
                    scope.env.insert(k.clone(), v.clone());
                }
            }
            let mut rewriter = Rewriter {
                scope: &scope,
                macros,
                expanders: &mut expanders,
                expansions: 0,
                emitted_macro_stubs: HashSet::new(),
            };
            let mut files = Vec::new();
            source_files(&copy, true, &mut files)?;
            files.sort();
            order_by_mod_decls(&copy.join(&relative), &mut files);
            let mut clean = true;
            for file in files {
                let Ok(text) = std::fs::read_to_string(&file) else {
                    continue;
                };
                let folder = file.parent().map(Path::to_path_buf).unwrap_or_default();
                match rewriter.file(&text, &folder) {
                    Ok(rewritten) if rewritten != text => {
                        unit_rewrote_any = true;
                        std::fs::write(&file, rewritten)
                            .map_err(|e| format!("cannot write {}: {e}", file.display()))?;
                    }
                    Ok(_) => {}
                    Err(message)
                        if message.starts_with("the expander")
                            || message.starts_with("cannot start the expander") =>
                    {
                        return Err(message)
                    }
                    Err(message) => {
                        clean = false;
                        eprintln!("danger: {} is left as it is: {message}", file.display());
                    }
                }
            }
            let unit_expansions = rewriter.expansions;
            expansions += unit_expansions;

            if let Some(module) = unit_model_check {
                unit_rewrote_any = true;
                let copy_root = copy.join(&relative);
                let current = std::fs::read_to_string(&copy_root)
                    .map_err(|e| format!("cannot read {}: {e}", copy_root.display()))?;
                let rewritten = rewrite_main_for_model(&current, module);
                std::fs::write(&copy_root, rewritten)
                    .map_err(|e| format!("cannot write {}: {e}", copy_root.display()))?;
                promote_module_visibility(&copy, &root_folder, module)?;
            }

            if clean {
                if let Some(entry) = &cache_entry {
                    save_unit_cache(&cache_root, entry, &copy, unit_expansions, unit_rewrote_any)?;
                    if let Some(k) = &cache_key {
                        let _ = std::fs::write(keys_dir.join(&unit.name), k);
                    }
                }
            }
        }

        if !immutable
            && scope.definitions.is_empty()
            && output.is_none_or(|o| o.out_dir.is_none())
            && !unit_rewrote_any
            && unit_model_check.is_none()
        {
            direct_units.insert(unit.name.clone());
        }

        let name = &unit.name;
        let below: Vec<&str> = unit.deps.iter().map(|(_, dep)| dep.as_str()).collect();
        let root_path = Path::new("units").join(name).join(&relative);
        crates.push_str(&format!(
            "{name}\t{}\t{}\n",
            root_path.display(),
            if below.is_empty() {
                "-".to_string()
            } else {
                below.join(",")
            }
        ));

        let mut add = |option: &str, value: String| {
            options.push(option.to_string());
            options.push(value);
        };
        add("--edition", format!("{name}/{}", unit.target.edition));
        for feature in &scope.cfg.features {
            add("--feature", format!("{name}/{feature}"));
        }
        for option in &scope.cfg.options {
            add("--cfg", format!("{name}/{option}"));
        }
        for (option, value) in &scope.cfg.valued {
            add("--cfg", format!("{name}/{option}=\"{value}\""));
        }
        for (extern_name, dep) in &unit.deps {
            if extern_name != dep {
                add("--extern", format!("{name}/{extern_name}={dep}"));
            }
        }
        let manifest_dir = format!("@DIR@/units/{name}");
        let mut env = host::package_env(package, &unit.target.crate_name, Path::new(&manifest_dir));
        if output.is_some_and(|output| output.out_dir.is_some()) {
            env.push((
                "OUT_DIR".to_string(),
                format!(
                    "{manifest_dir}/{}",
                    Path::new(&root_folder).join(OUT_COPY).display()
                ),
            ));
        }
        env.extend(output.map(|output| output.env.clone()).unwrap_or_default());
        for (key, value) in env {
            if !value.contains('\n') {
                add("--env", format!("{name}/{key}={value}"));
            }
        }
        if prep.release {
            add("--no-debug-assertions", name.clone());
        }
    }
    if let Ok(entries) = std::fs::read_dir(dir.join("units")) {
        for entry in entries.flatten() {
            if let Some(name) = entry.file_name().to_str() {
                if !active_units.contains(name) {
                    let _ = std::fs::remove_dir_all(entry.path());
                    let _ = std::fs::remove_file(keys_dir.join(name));
                }
            }
        }
    }
    if prep.allow_native_links {
        stage_native_links(
            &dir,
            units,
            graph,
            outputs,
            HostInfo {
                os: std::env::consts::OS,
                arch: std::env::consts::ARCH,
                is_local: prep.is_local_host,
            },
        )?;
    }
    for line in &options {
        if line.contains('\n') {
            return Err(format!("an option holds a line break: {line}"));
        }
    }
    std::fs::write(dir.join("crates.tsv"), crates)
        .map_err(|e| format!("cannot write crates.tsv: {e}"))?;
    std::fs::write(dir.join("options.txt"), options.join("\n") + "\n")
        .map_err(|e| format!("cannot write options.txt: {e}"))?;
    let program = units
        .last()
        .map(|unit| unit.name.clone())
        .ok_or("the package has no crate to build")?;
    if let Some(notice) = patches::notice(&patched) {
        eprintln!("{notice}");
    }
    Ok((
        Prepared {
            dir,
            origins,
            program,
            expansions,
            transformed: true,
            direct_units,
        },
        stats,
    ))
}

/// Pack the staged sources once. Keeping the compressed stream in memory
/// avoids a second cache copy and the matching disk read for every command.
fn archive(prepared: &Prepared) -> Result<String, String> {
    let mut tar = Command::new("tar");
    #[cfg(target_os = "macos")]
    tar.env("COPYFILE_DISABLE", "1");
    tar.env("GZIP", "-1");
    let mut members = vec!["units", "crates.tsv", "options.txt"];
    if prepared.dir.join("native-links.txt").is_file() {
        members.push("native-links.txt");
    }
    if prepared.dir.join("native").is_dir() {
        members.push("native");
    }
    let output = tar
        .arg("-C")
        .arg(&prepared.dir)
        .args(["-czf", "-"])
        .args(&members)
        .stdin(Stdio::null())
        .output()
        .map_err(|e| format!("cannot run tar: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "tar could not pack {}: {}",
            prepared.dir.display(),
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(base64(&output.stdout))
}

/// Send a topologically sorted crate graph to the chosen build host.
fn on_build_host(
    host: backend::BuildHost,
    prepared: &Prepared,
    request: &Request,
    panics: panic::Panics,
) -> Result<backend::RemoteBuild, String> {
    let mut flags = format!(
        " --backend {} --target {}{}",
        request.backend.name(),
        request.target.name(),
        panics.flag()
    );
    if request.release {
        flags.push_str(" --release");
    }
    if request.lib {
        flags.push_str(" --check");
    }
    if request.verdict && request.trust_deps {
        flags.push_str(" --trust-deps");
    }
    if let Some(cpu) = &request.target_cpu {
        if !cpu
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
        {
            return Err(format!("no target CPU {cpu}"));
        }
        flags.push_str(&format!(" --target-cpu {cpu}"));
    }
    let program = &prepared.program;
    let (runner_name, runner_body) = if request.verdict {
        ("cargo-verdict.sh", VERDICT_SCRIPT)
    } else {
        ("cargo-build.sh", BUILD_SCRIPT)
    };
    let direct_local =
        backend::BuildHost::is_local() && !request.verdict && panics != panic::Panics::UnwindAll;
    let stage_block = if direct_local {
        let src = backend::shell_quote(&prepared.dir.to_string_lossy());
        format!(
            "trap 'rm -f \"$dir/units\" \"$dir/crates.tsv\" \"$dir/options.txt\" \"$dir/native\" \"$dir/native-links.txt\"; find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
             ln -s {src}/units \"$dir/units\"\n\
             ln -s {src}/crates.tsv \"$dir/crates.tsv\"\n\
             ln -s {src}/options.txt \"$dir/options.txt\"\n\
             [ ! -f {src}/native-links.txt ] || ln -s {src}/native-links.txt \"$dir/native-links.txt\"\n\
             [ ! -d {src}/native ] || ln -s {src}/native \"$dir/native\"\n"
        )
    } else {
        format!(
            "trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
             base64 -d > \"$dir/crates.tar.gz\" <<'{END_OF_TEXT}'\n{}{END_OF_TEXT}\n\
             tar -C \"$dir\" -xzf \"$dir/crates.tar.gz\"\n",
            archive(prepared)?
        )
    };
    let script = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-{program}.XXXXXX\")\n\
         {stage_block}\
         cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/{runner_name}\" <<'{END_OF_TEXT}'\n{runner_body}{END_OF_TEXT}\n\
         bash \"$dir/{runner_name}\"{flags} \"$dir\" \"$dir/{program}.out\" >&2\n"
    );
    Ok(backend::RemoteBuild {
        host: host.with_packages(
            &format!("cargo-{program}"),
            prepared.transformed.then(|| prepared.dir.clone()),
            prepared.origins.clone(),
        ),
        script,
        output: format!("{program}.out"),
        description: format!("{} build of {program}", request.backend.name()),
        target: request.target,
    })
}

/// The small subset of rustc-backed builds that request a specific output
/// file or target CPU. Keep Cargo's artifact location and configuration.
fn with_cargo(request: &Request) -> Result<Option<PathBuf>, String> {
    let package_dir = request.manifest.parent().unwrap_or(Path::new("."));
    if !dg_modules(package_dir)?.is_empty() {
        metadata::ensure_shared_roots(&request.manifest)?;
    }
    let mut command = Command::new("cargo");
    command
        .arg(if request.target_cpu.is_some() {
            "rustc"
        } else {
            "build"
        })
        .args([
            "--message-format=json-render-diagnostics",
            "--manifest-path",
        ])
        .arg(&request.manifest)
        .args(request.selection.arguments())
        .stdout(Stdio::piped());
    if request.release {
        command.arg("--release");
    }
    if let Some(bin) = &request.bin {
        command.args(["--bin", bin]);
    }
    if request.lib {
        command.arg("--lib");
    }
    if let Some(cpu) = &request.target_cpu {
        command.args(["--", "-C"]).arg(format!("target-cpu={cpu}"));
    }
    let mut child = command
        .spawn()
        .map_err(|e| format!("cannot run cargo: {e}"))?;
    let stdout = child.stdout.take().ok_or("cargo has no standard output")?;
    let mut binaries = Vec::new();
    for line in BufReader::new(stdout).lines() {
        let line = line.map_err(|e| format!("cannot read cargo's output: {e}"))?;
        if let Ok(message) = json::Json::parse(&line) {
            if message.get("reason").str() == Some("compiler-artifact")
                && message
                    .get("target")
                    .get("kind")
                    .strings()
                    .iter()
                    .any(|kind| kind == "bin")
            {
                if let Some(path) = message.get("executable").str() {
                    binaries.push(PathBuf::from(path));
                }
            }
        }
    }
    let status = child.wait().map_err(|e| format!("cargo failed: {e}"))?;
    if !status.success() {
        return Err(
            "Cargo could not compile the project. See the compiler diagnostics above.".into(),
        );
    }
    if request.lib {
        return Ok(None);
    }
    if binaries.len() > 1 {
        return Err("Cargo produced multiple executables. Select one with --bin NAME.".into());
    }
    let binary = binaries.pop().ok_or("Cargo produced no executable. Select a binary with --bin NAME or build the library with --lib.")?;
    let Some(output) = &request.output else {
        return Ok(Some(binary));
    };
    if let Some(dir) = output.parent() {
        std::fs::create_dir_all(dir)
            .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    if binary.canonicalize().ok() != output.canonicalize().ok() {
        backend::copy_executable(&binary, output)?;
    }
    Ok(Some(output.clone()))
}

pub enum Product {
    Library,
    Executable(PathBuf),
    Multiple(Vec<PathBuf>),
    Ran(ExitCode),
}

pub fn watch(request: &Request, verbose: bool) -> Result<(), String> {
    if crate::cli::CargoGuide::manifest(&request.manifest).is_virtual_root() {
        let targets =
            metadata::workspace_targets(&request.manifest, request.bin.as_deref(), request.lib)?;
        if targets.len() == 1 {
            let mut single = request.clone();
            single.manifest = targets[0].manifest.clone();
            if !single.lib && single.bin.is_none() && !targets[0].has_bin && targets[0].has_lib {
                single.lib = true;
            }
            return watch(&single, verbose);
        }
        let choices = targets
            .iter()
            .map(|t| format!("  danger fast -p {} --watch", t.name))
            .collect::<Vec<_>>()
            .join("\n");
        return Err(format!(
            "{} is a virtual workspace with {} default members. Specify one package for --watch:\n{choices}",
            request.manifest.display(),
            targets.len()
        ));
    }
    if !request.lib && request.bin.is_none() && metadata::is_lib_only(&request.manifest) {
        let mut lib_request = request.clone();
        lib_request.lib = true;
        return watch(&lib_request, verbose);
    }
    let host = backend::BuildHost::choose()?;
    let (work, _lock) = crate::home::project_cache(&request.manifest)?;
    fast::watch_local_rattle(request, &host, &work, verbose)
}

pub fn build(
    request: &Request,
    run_on_host: Option<&[String]>,
    verbose: bool,
) -> Result<Product, String> {
    // Fail before resolving a workspace or running any build scripts.
    if request.backend == Backend::Rustc {
        return Ok(with_cargo(request)?.map_or(Product::Library, Product::Executable));
    }
    build_native(request, run_on_host, verbose).map_err(|err| {
        if request.backend == Backend::Llvm {
            let mut cmd = vec![
                "danger".to_owned(),
                "build".to_owned(),
                "--backend".to_owned(),
                "rustc".to_owned(),
            ];
            if request.release {
                cmd.push("--release".to_owned());
            }
            if request.lib {
                cmd.push("--lib".to_owned());
            }
            format!("{err}\n\nTo fall back to rustc, run:\n  {}", cmd.join(" "))
        } else {
            err
        }
    })
}

fn build_native(
    request: &Request,
    run_on_host: Option<&[String]>,
    verbose: bool,
) -> Result<Product, String> {
    if crate::cli::CargoGuide::manifest(&request.manifest).is_virtual_root() {
        let targets =
            metadata::workspace_targets(&request.manifest, request.bin.as_deref(), request.lib)?;
        if targets.len() > 1 && (run_on_host.is_some() || request.output.is_some()) {
            let flag = if run_on_host.is_some() {
                "--on-host"
            } else {
                "--output"
            };
            let choices = targets
                .iter()
                .map(|t| format!("  -p {}", t.name))
                .collect::<Vec<_>>()
                .join("\n");
            return Err(format!(
                "{flag} requires a single package, but {} is a virtual workspace with {} members:\n{choices}",
                request.manifest.display(),
                targets.len()
            ));
        }
        let total = targets.len();
        let mut executables = Vec::new();
        for (idx, target) in targets.into_iter().enumerate() {
            if total > 1 {
                eprintln!(
                    "danger: building workspace member `{}` ({}/{total})",
                    target.name,
                    idx + 1
                );
            }
            let mut member = request.clone();
            member.manifest = target.manifest;
            if !member.lib && member.bin.is_none() && !target.has_bin && target.has_lib {
                member.lib = true;
            }
            match build_native(&member, run_on_host, verbose)? {
                Product::Library => {}
                Product::Executable(path) => executables.push(path),
                Product::Multiple(paths) => executables.extend(paths),
                Product::Ran(code) => return Ok(Product::Ran(code)),
            }
        }
        return Ok(match executables.len() {
            0 => Product::Library,
            1 => Product::Executable(executables.pop().unwrap()),
            _ => Product::Multiple(executables),
        });
    }
    let host = backend::BuildHost::choose()?;
    // mir-llvm emits Linux ELF even when clang is running on a Mac.
    let native_local = request.backend != Backend::Llvm && backend::BuildHost::is_local();
    let platform = TargetPlatform::for_build(request.target, native_local);
    let started = Instant::now();
    let (work, _lock) = crate::home::project_cache(&request.manifest)?;
    if run_on_host.is_none() {
        if let Some(product) = fast::try_local_rattle(request, &host, &work, verbose)? {
            return Ok(product);
        }
    }
    let mut graph = Graph::load(&request.manifest, &work, &request.selection, platform)?;
    let root_pkg = graph.package(&graph.root)?;
    let effective_lib = request.lib
        || (request.bin.is_none() && root_pkg.bins.is_empty() && root_pkg.lib.is_some());
    let mut effective_request = request.clone();
    effective_request.lib = effective_lib;
    let request = &effective_request;
    let has_dg = !dg_modules(&root_pkg.dir)?.is_empty();
    if verbose {
        eprintln!(
            "danger: cargo metadata {:.2} s, {} packages",
            started.elapsed().as_secs_f64(),
            graph.packages.len()
        );
    }
    let (units_initial, _) = units(&graph, request)?;
    let panics = panic::resolve(&graph, &units_initial, request)?;
    let started = Instant::now();
    let bin_name = if request.lib {
        None
    } else {
        units_initial.last().map(|unit| unit.target.name.clone())
    };
    let report = scripts::run(
        &graph,
        &work,
        &request.selection,
        bin_name.as_deref(),
        request.release,
        has_dg,
    )?;
    graph.narrow_to_artifacts(&report.artifacts);
    let outputs = report.outputs;
    let (units, macros) = units(&graph, request)?;
    if verbose {
        eprintln!(
            "danger: build scripts {:.1} s, {} ran",
            started.elapsed().as_secs_f64(),
            outputs.len()
        );
    }
    let started = Instant::now();
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let prep = PrepareOptions {
        release: request.release,
        model_check: None,
        allow_native_links: !request.verdict
            && (request.backend == Backend::Llvm
                || (request.backend == Backend::Rattle
                    && request.target == backend::Target::X86_64)),
        is_local_host: backend::BuildHost::is_local(),
    };
    let (prepared, stats) = prepare_units(&graph, &work, &units, &outputs, &crates, &prep)?;
    if verbose {
        eprintln!(
            "danger: {} procedural macro crates, {} expansions, {} crates prepared ({} cached) {:.1} s",
            crates.len(),
            prepared.expansions,
            units.len(),
            stats.cached,
            started.elapsed().as_secs_f64()
        );
    }
    let started = Instant::now();
    let remote = on_build_host(host, &prepared, request, panics)?;
    if let Some(args) = run_on_host {
        drop(_lock);
        return remote.execute(args).map(Product::Ran);
    }
    let built = remote.download(request.lib)?;
    // Only the build host knows whether --trust-deps consumed an unproved
    // dependency. It reports the proof scope for both downloads and --on-host.
    if !request.verdict || verbose {
        let proof = if request.verdict { "" } else { " (unproved)" };
        eprintln!(
            "danger: {}{proof} back end {:.1} s",
            request.backend.name(),
            started.elapsed().as_secs_f64()
        );
    }
    if request.lib {
        return Ok(Product::Library);
    }
    let output = request.output.clone().unwrap_or_else(|| {
        let release = if request.release { "-release" } else { "" };
        work.join(format!(
            "{}-{}{release}",
            prepared.program,
            request.backend.name()
        ))
    });
    if let Some(dir) = output.parent() {
        std::fs::create_dir_all(dir)
            .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    backend::write_executable(&output, &built)?;
    Ok(Product::Executable(output))
}

#[cfg(test)]
mod tests {
    use super::{base64, macro_use_crates, rewrite_main_for_model};

    #[test]
    fn encodes_as_base64_does() {
        assert_eq!(base64(b""), "\n");
        assert_eq!(base64(b"f"), "Zg==\n");
        assert_eq!(base64(b"fo"), "Zm8=\n");
        assert_eq!(base64(b"foobar"), "Zm9vYmFy\n");
    }

    #[test]
    fn finds_macro_use_crates() {
        let root = "#[macro_use]\nextern crate serde_derive;\n#[macro_use] #[allow(unused)] pub extern crate log;\nextern crate other;";
        assert_eq!(macro_use_crates(root), vec!["serde_derive", "log"]);
    }

    #[test]
    fn exposes_only_staged_model_declarations() {
        let text = r#"// mod wake;
const MSG: &str = "pub mod wake;";
macro_rules! example { () => { mod wake; } }
#[cfg(test)] pub(super) mod wake;
#[cfg(not(test))] mod /* model */ wake ;
mod unrelated;"#;
        let expected = text
            .replace("pub(super)", "pub(crate)")
            .replace("] mod /*", "] pub(crate) mod /*");
        assert_eq!(
            super::expose_model_child(text, "wake"),
            Some(expected.clone())
        );
        assert_eq!(super::expose_model_child(&expected, "wake"), None);
        assert_eq!(super::expose_model_child("pub mod wake;", "wake"), None);
    }

    #[test]
    fn nested_models_cross_rust_rattle_and_danger_parents() {
        use std::fs;
        let dir = std::env::temp_dir().join(format!("danger-parents-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let src = dir.join("src/outer");
        fs::create_dir_all(src.join("inner")).unwrap();
        let files = [
            (dir.join("src/outer.rs"), "inner"),
            (src.join("inner/mod.rt"), "parallel"),
            (src.join("inner/parallel.dg"), "wake"),
        ];
        for (file, child) in &files {
            fs::write(file, format!("mod {child};")).unwrap();
        }
        super::promote_module_visibility(
            &dir,
            std::path::Path::new("src"),
            "outer::inner::parallel::wake",
        )
        .unwrap();
        for (file, child) in &files {
            assert_eq!(
                fs::read_to_string(file).unwrap(),
                format!("pub(crate) mod {child};")
            );
        }
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn rewrites_root_main_for_dg_model_check() {
        let bin = "mod counter;\nfn main() {\n    println!(\"{}\", counter::get());\n}\n";
        let out = rewrite_main_for_model(bin, "counter");
        assert!(out.contains("fn __dg_orig_main()"));
        assert!(out.contains("fn main() {\n    crate::counter::__dg_model_main();\n}"));

        let lib = "pub mod ring;\n";
        let out_lib = rewrite_main_for_model(lib, "ring");
        assert!(!out_lib.contains("__dg_orig_main"));
        assert!(out_lib.contains("crate::ring::__dg_model_main();"));
    }

    fn make_ar_archive(member_name: &str, payload: &[u8]) -> Vec<u8> {
        let mut bytes = b"!<arch>\n".to_vec();
        let header = format!(
            "{member_name:<16}0           0     0     100644  {:<10}`\n",
            payload.len()
        );
        assert_eq!(header.len(), 60);
        bytes.extend_from_slice(header.as_bytes());
        bytes.extend_from_slice(payload);
        if payload.len() % 2 == 1 {
            bytes.push(b'\n');
        }
        bytes
    }

    fn make_elf_header(machine: u16) -> Vec<u8> {
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2; // 64-bit
        elf[5] = 1; // little-endian
        elf[18..20].copy_from_slice(&machine.to_le_bytes());
        elf
    }

    fn make_test_graph(
        pkg_id: &str,
        pkg_dir: &std::path::Path,
        crate_name: &str,
    ) -> (super::Graph, Vec<super::Unit>) {
        use std::collections::{BTreeMap, HashMap};
        let root_file = pkg_dir.join("src/lib.rs");
        let target = super::Target {
            name: crate_name.to_string(),
            crate_name: crate_name.to_string(),
            root: root_file,
            edition: "2021".to_string(),
            is_proc_macro: false,
        };
        let package = super::Package {
            id: pkg_id.to_string(),
            name: crate_name.to_string(),
            version: "0.1.0".to_string(),
            dir: pkg_dir.to_path_buf(),
            lib: Some(target.clone()),
            bins: Vec::new(),
            benches: Vec::new(),
            has_build_script: false,
            authors: Vec::new(),
            description: String::new(),
            homepage: String::new(),
            repository: String::new(),
            license: String::new(),
            rust_version: String::new(),
        };
        let mut packages = BTreeMap::new();
        packages.insert(pkg_id.to_string(), package);
        let mut nodes = HashMap::new();
        nodes.insert(pkg_id.to_string(), super::metadata::Node::default());
        let graph = super::Graph {
            platform: super::TargetPlatform::X86_64_LINUX,
            packages,
            nodes,
            root: pkg_id.to_string(),
            manifest: pkg_dir.join("Cargo.toml"),
            workspace_root: pkg_dir.to_path_buf(),
            panic: None,
        };
        let units = vec![super::Unit {
            name: crate_name.to_string(),
            package: pkg_id.to_string(),
            target,
            deps: Vec::new(),
            dep_packages: Vec::new(),
        }];
        (graph, units)
    }

    #[test]
    fn unit_cache_hits_and_invalidates_on_source_and_cfg_changes() {
        use std::collections::HashMap;
        use std::fs;
        let root = std::env::temp_dir().join(format!("danger-unit-cache-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let pkg_dir = root.join("demo");
        let work = root.join("work");
        let out_dir = root.join("out");
        fs::create_dir_all(pkg_dir.join("src")).unwrap();
        fs::create_dir_all(&work).unwrap();
        fs::create_dir_all(&out_dir).unwrap();
        fs::write(pkg_dir.join("src/part.in"), "pub fn val() -> i32 { 7 }\n").unwrap();
        fs::write(pkg_dir.join("src/lib.rs"), "include!(\"part.in\");\n").unwrap();
        fs::write(out_dir.join("gen.txt"), "one").unwrap();

        let pkg_id = format!("path+file://{}#demo@0.1.0", pkg_dir.display());
        let (graph, units) = make_test_graph(&pkg_id, &pkg_dir, "demo");
        let mut outputs = HashMap::new();
        outputs.insert(
            pkg_id.clone(),
            super::scripts::Output {
                cfgs: vec!["mode=\"a\"".to_string()],
                out_dir: Some(out_dir.clone()),
                ..Default::default()
            },
        );
        let macros = HashMap::new();
        let prep = super::PrepareOptions {
            release: false,
            model_check: None,
            allow_native_links: false,
            is_local_host: true,
        };

        // Run 1: miss, populates cache and splices include!
        let (prepared1, stats1) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(stats1.cached, 0);
        let expanded1 = fs::read_to_string(prepared1.dir.join("units/demo/src/lib.rs")).unwrap();
        assert!(
            expanded1.contains("pub fn val() -> i32 { 7 }"),
            "got: {expanded1}"
        );

        // Mark cached unit file with a sentinel to prove Run 2 skips Rewriter.
        let cache_entries: Vec<_> = fs::read_dir(work.join("unit-cache"))
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        assert_eq!(cache_entries.len(), 1);
        let cached_lib = cache_entries[0].join("unit/src/lib.rs");
        fs::write(&cached_lib, "// FROM_UNIT_CACHE\n").unwrap();

        // Run 2: hit, restores sentinel directly without re-expanding.
        let (prepared2, stats2) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(stats2.cached, 1);
        assert_eq!(
            fs::read_to_string(prepared2.dir.join("units/demo/src/lib.rs")).unwrap(),
            "// FROM_UNIT_CACHE\n"
        );

        // Run 3: edit source -> invalidates cache and re-expands.
        fs::write(pkg_dir.join("src/part.in"), "pub fn val() -> i32 { 99 }\n").unwrap();
        let (prepared3, stats3) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(stats3.cached, 0);
        let expanded3 = fs::read_to_string(prepared3.dir.join("units/demo/src/lib.rs")).unwrap();
        assert!(expanded3.contains("99"), "got: {expanded3}");

        // Run 4: change cfg -> invalidates cache.
        outputs.get_mut(&pkg_id).unwrap().cfgs = vec!["mode=\"b\"".to_string()];
        let (_, stats4) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(stats4.cached, 0);

        // Run 5: change OUT_DIR contents -> invalidates cache.
        fs::write(out_dir.join("gen.txt"), "two").unwrap();
        let (_, stats5) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(stats5.cached, 0);

        // Run 6: identical inputs again -> hit.
        let (_, stats6) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(stats6.cached, 1);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn immutable_registry_unit_cache_hits_and_invalidates_on_out_dir() {
        use std::collections::HashMap;
        use std::fs;
        let root = std::env::temp_dir().join(format!("danger-reg-cache-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let pkg_dir = root.join("serde");
        let work = root.join("work");
        let out_dir = root.join("out");
        fs::create_dir_all(pkg_dir.join("src")).unwrap();
        fs::create_dir_all(&work).unwrap();
        fs::create_dir_all(&out_dir).unwrap();
        fs::write(pkg_dir.join("src/lib.rs"), "pub fn ser() -> u8 { 1 }\n").unwrap();
        fs::write(out_dir.join("cfg.rs"), "const X: u8 = 1;\n").unwrap();

        let pkg_id =
            "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.215".to_string();
        assert!(super::is_immutable_package(&pkg_id));
        let (graph, units) = make_test_graph(&pkg_id, &pkg_dir, "serde");
        let mut outputs = HashMap::new();
        outputs.insert(
            pkg_id,
            super::scripts::Output {
                out_dir: Some(out_dir.clone()),
                ..Default::default()
            },
        );
        let macros = HashMap::new();
        let prep = super::PrepareOptions {
            release: false,
            model_check: None,
            allow_native_links: false,
            is_local_host: true,
        };

        let (_, s1) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(s1.cached, 0);

        let (_, s2) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(s2.cached, 1);

        // Changing OUT_DIR invalidates even an immutable registry package.
        fs::write(out_dir.join("cfg.rs"), "const X: u8 = 2;\n").unwrap();
        let (_, s3) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
        assert_eq!(s3.cached, 0);

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn parses_native_lib_specs_and_link_search_paths() {
        use super::{parse_link_search_path, parse_native_lib, NativeLibKind};
        use std::path::PathBuf;

        let a = parse_native_lib("static=foo").unwrap();
        assert_eq!(a.kind, NativeLibKind::Static);
        assert_eq!(a.name, "foo");
        assert!(!a.verbatim);

        let b = parse_native_lib("static:+bundle,-verbatim=bar").unwrap();
        assert_eq!(b.kind, NativeLibKind::Static);
        assert_eq!(b.name, "bar");
        assert!(!b.verbatim);

        let c = parse_native_lib("static:+verbatim=libqux.a").unwrap();
        assert_eq!(c.kind, NativeLibKind::Static);
        assert_eq!(c.name, "libqux.a");
        assert!(c.verbatim);

        let d = parse_native_lib("dylib=z").unwrap();
        assert_eq!(d.kind, NativeLibKind::Dylib);
        assert_eq!(d.name, "z");

        let e = parse_native_lib("m").unwrap();
        assert_eq!(e.kind, NativeLibKind::Unspecified);
        assert_eq!(e.name, "m");

        assert!(parse_native_lib("foo;rm -rf /").is_err());
        assert!(parse_native_lib("-Wl,--evil").is_err());
        assert!(parse_native_lib("static=../secret").is_err());
        assert!(parse_native_lib("raw-dylib=kernel32").is_err());

        assert_eq!(
            parse_link_search_path("native=/opt/lib"),
            Some(PathBuf::from("/opt/lib"))
        );
        assert_eq!(
            parse_link_search_path("all=/usr/local/lib"),
            Some(PathBuf::from("/usr/local/lib"))
        );
        assert_eq!(
            parse_link_search_path("dependency=/tmp/deps"),
            Some(PathBuf::from("/tmp/deps"))
        );
        assert_eq!(
            parse_link_search_path("crate=/tmp/crate"),
            Some(PathBuf::from("/tmp/crate"))
        );
        assert_eq!(
            parse_link_search_path("framework=/System/Library/Frameworks"),
            None
        );
        assert_eq!(
            parse_link_search_path("/plain/path"),
            Some(PathBuf::from("/plain/path"))
        );
    }

    #[test]
    fn stages_native_archives_and_writes_native_links_txt() {
        use std::collections::HashMap;
        use std::fs;
        let root = std::env::temp_dir().join(format!("danger-native-links-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let pkg_dir = root.join("clib");
        let work = root.join("work");
        let native_out = root.join("native-out");
        fs::create_dir_all(pkg_dir.join("src")).unwrap();
        fs::create_dir_all(&work).unwrap();
        fs::create_dir_all(&native_out).unwrap();
        fs::write(pkg_dir.join("src/lib.rs"), "pub fn ok() {}\n").unwrap();

        let elf_archive = make_ar_archive("foo.o/", &make_elf_header(0x003e));
        fs::write(native_out.join("libfoo.a"), &elf_archive).unwrap();

        let pkg_id = format!("path+file://{}#clib@0.1.0", pkg_dir.display());
        let (graph, units) = make_test_graph(&pkg_id, &pkg_dir, "clib");
        let mut outputs = HashMap::new();
        outputs.insert(
            pkg_id,
            super::scripts::Output {
                linked_libs: vec!["static:+bundle=foo".to_string(), "dylib=z".to_string()],
                linked_paths: vec![format!("native={}", native_out.display())],
                ..Default::default()
            },
        );
        let macros = HashMap::new();

        // Disallowed backend rejects with helpful hint mentioning --backend llvm --unproved.
        let disallowed = super::PrepareOptions {
            release: false,
            model_check: None,
            allow_native_links: false,
            is_local_host: true,
        };
        let err = super::prepare_units(&graph, &work, &units, &outputs, &macros, &disallowed)
            .err()
            .expect("should reject when allow_native_links is false");
        assert!(err.contains("--backend llvm --unproved"), "got: {err}");
        assert!(err.contains("--cargo"), "got: {err}");

        // Allowed backend stages libfoo.a and writes native-links.txt.
        let allowed = super::PrepareOptions {
            release: false,
            model_check: None,
            allow_native_links: true,
            is_local_host: true,
        };
        let (prepared, _) =
            super::prepare_units(&graph, &work, &units, &outputs, &macros, &allowed).unwrap();
        assert!(prepared.dir.join("native/libfoo.a").is_file());
        let links = fs::read_to_string(prepared.dir.join("native-links.txt")).unwrap();
        assert_eq!(links, "@DIR@/native/libfoo.a\n-lz\n");

        // Archive includes native-links.txt and native/libfoo.a.
        assert!(!super::archive(&prepared).unwrap().is_empty());

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn refuses_cross_host_and_wrong_format_native_archives() {
        use std::fs;
        let root = std::env::temp_dir().join(format!("danger-cross-native-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();

        // Mach-O archive built on macOS must be refused for Linux x86_64.
        let mut macho_obj = vec![0u8; 32];
        macho_obj[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
        let macho_a = root.join("libmacho.a");
        fs::write(&macho_a, make_ar_archive("bar.o", &macho_obj)).unwrap();
        let err = super::validate_native_archive(
            "demo",
            &macho_a,
            super::TargetPlatform::X86_64_LINUX,
            "macos",
            "aarch64",
            false,
        )
        .unwrap_err();
        assert!(err.contains("Mach-O"), "got: {err}");

        // Wrong-architecture ELF archive (aarch64 for x86_64) must be refused.
        let arm_elf_a = root.join("libarm.a");
        fs::write(
            &arm_elf_a,
            make_ar_archive("arm.o/", &make_elf_header(0x00b7)),
        )
        .unwrap();
        let err = super::validate_native_archive(
            "demo",
            &arm_elf_a,
            super::TargetPlatform::X86_64_LINUX,
            "linux",
            "aarch64",
            false,
        )
        .unwrap_err();
        assert!(
            err.contains("aarch64") && err.contains("x86_64"),
            "got: {err}"
        );

        // Unknown-format archive on remote cross-OS host must be refused.
        let unknown_a = root.join("libunknown.a");
        fs::write(&unknown_a, b"not-an-elf").unwrap();
        let err = super::validate_native_archive(
            "demo",
            &unknown_a,
            super::TargetPlatform::X86_64_LINUX,
            "macos",
            "aarch64",
            false,
        )
        .unwrap_err();
        assert!(err.contains("macos/aarch64"), "got: {err}");

        // Matching x86_64 ELF archive is accepted.
        let x86_elf_a = root.join("libok.a");
        fs::write(
            &x86_elf_a,
            make_ar_archive("ok.o/", &make_elf_header(0x003e)),
        )
        .unwrap();
        super::validate_native_archive(
            "demo",
            &x86_elf_a,
            super::TargetPlatform::X86_64_LINUX,
            "linux",
            "x86_64",
            true,
        )
        .unwrap();

        let _ = fs::remove_dir_all(&root);
    }
}
