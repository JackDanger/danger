//! `danger build` of a Cargo package: Cargo resolves dependencies and runs build scripts, the host
//! runs procedural macros, and the fork compiles every crate on the build host.
//! `docs/rust-reach.md`, "Cargo, build scripts and procedural macros", gives the design.

pub mod cfg;
mod direct;
pub(crate) use direct::direct_files;
mod host;
mod json;
mod metadata;
pub(crate) use metadata::target_directory;
mod native;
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

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::Instant;

use crate::backend::{self, Backend, LIBRARY_SCRIPT};
use cfg::Cfg;
use metadata::{Graph, Package, Target, TargetPlatform};
pub use metadata::Selection;
use rewrite::{Rewriter, Scope, OUT_COPY};

const BUILD_SCRIPT: &str = include_str!("../../../../scripts/cargo-build.sh");
const VERDICT_SCRIPT: &str = include_str!("../../../../scripts/cargo-verdict.sh");
const END_OF_TEXT: &str = "__DANGER_END_OF_TEXT__";

/// What `danger build` was asked to build from a Cargo package.
pub struct Request {
    pub manifest: PathBuf,
    pub bin: Option<String>,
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
pub(crate) use check::{check, prepare_check};

pub(crate) fn module_name(name: &str) -> String {
    let name = name.trim().trim_start_matches("crate::").trim_start_matches("src/").trim_end_matches(".dg");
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
        let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
            let path = entry.path();
            let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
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
        let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let tokens = tokens::Tokens::lex(&text).map_err(|e| format!("{}: {e}", path.display()))?;
        let mut i = 0;
        while i < tokens.len() {
            if matches!(tokens.kind(i), Some(tokens::Kind::Open(_))) {
                i = tokens.partner[i] + 1;
                continue;
            }
            if matches!(tokens.spelling(i), "proc" | "process" | "model" | "expect" | "invariant" | "property" | "spec" | "monitor")
                && matches!(tokens.kind(i + 1), Some(tokens::Kind::Ident | tokens::Kind::Open(b'{') | tokens::Kind::Punct(b'+')))
                && (i == 0 || !matches!(tokens.spelling(i - 1), "fn" | "mod" | "struct" | "enum" | "union" | "type" | "trait" | "impl" | "use"))
            {
                models.push((name, path));
                if first_only { return Ok(models) }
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
    out.push_str(&format!("\n#[allow(dead_code)]\nfn main() {{\n    crate::{module}::__dg_model_main();\n}}\n"));
    out
}

/// Promotes private `mod <seg>;` declarations along a nested module path `a::b` to `pub(crate) mod`
/// inside the prepared copy so `crate::a::b::__dg_model_main()` is reachable from the crate root.
fn promote_module_visibility(unit_dir: &Path, root_folder: &Path, module: &str) -> Result<(), String> {
    let segments: Vec<_> = module.split("::").filter(|s| !s.is_empty()).collect();
    let mut folder = unit_dir.join(root_folder);
    for window in segments.windows(2) {
        let parent = window[0];
        let child = window[1];
        for ext in ["rs", "rt", "dg"] {
            for file in [folder.join(format!("{parent}.{ext}")), folder.join(parent).join(format!("mod.{ext}"))] {
                if !file.is_file() {
                    continue;
                }
                let text = std::fs::read_to_string(&file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
                if let Some(updated) = expose_model_child(&text, child) {
                    std::fs::write(&file, updated).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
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
        if tokens.is_ident(i, "mod") && tokens.is_ident(i + 1, child) && tokens.is_punct(i + 2, b';') {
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
    fn visit(graph: &Graph, id: &str, seen: &mut HashSet<String>, order: &mut Vec<String>, macros: &mut Vec<String>) {
        if !seen.insert(id.to_string()) {
            return;
        }
        let is_proc_macro = graph.packages.get(id).and_then(|package| package.lib.as_ref()).is_some_and(|lib| lib.is_proc_macro);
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
        let is_proc_macro = graph.packages.get(&id).and_then(|package| package.lib.as_ref()).is_some_and(|lib| lib.is_proc_macro);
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
    text.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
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
            let base = if count[&lib.crate_name] > 1 { format!("{}_{}", lib.crate_name, identifier(&package.version)) } else { lib.crate_name.clone() };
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
        let Some(lib) = package.lib.clone() else { continue };
        let mut deps = Vec::new();
        let mut dep_packages = Vec::new();
        for dep in graph.normal_deps(id) {
            dep_packages.push((dep.extern_name.clone(), dep.package.clone()));
            if let Some(name) = names.get(&dep.package) {
                deps.push((dep.extern_name, name.clone()));
            }
        }
        units.push(Unit { name: names[id].clone(), package: id.clone(), target: lib, deps, dep_packages });
    }
    if request.lib {
        if root.lib.is_none() {
            return Err(format!("{} has no library; build one of its binaries", root.name));
        }
        if units.last().map(|unit| &unit.package) != Some(&graph.root) {
            return Err(format!("{}'s library is a procedural macro, which runs on the host, not on Danger", root.name));
        }
        return Ok((units, macros));
    }
    let bin = match (&request.bin, root.bins.as_slice()) {
        (Some(name), bins) => bins.iter().find(|bin| &bin.name == name).cloned().ok_or_else(|| format!("{} has no binary {name}", root.name))?,
        (None, [only]) => only.clone(),
        (None, []) => return Err(format!("{} has no binary; `--lib` compiles its library", root.name)),
        (None, bins) => {
            let listed: Vec<&str> = bins.iter().map(|bin| bin.name.as_str()).collect();
            return Err(format!("{} has several binaries; pick one with --bin: {}", root.name, listed.join(", ")));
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
    let name = if taken.contains(&bin.crate_name) { format!("{}_bin", bin.crate_name) } else { bin.crate_name.clone() };
    units.push(Unit { name, package: graph.root.clone(), target: bin, deps, dep_packages });
    Ok((units, macros))
}

/// The dependencies that a root's `#[macro_use] extern crate` lends to every module.
fn macro_use_crates(text: &str) -> Vec<String> {
    let Ok(tokens) = tokens::Tokens::lex(text) else { return Vec::new() };
    let mut found = Vec::new();
    for index in 0..tokens.len() {
        if tokens.is_punct(index, b'#') && tokens.kind(index + 1) == Some(tokens::Kind::Open(b'[')) && tokens.is_ident(index + 2, "macro_use") {
            let mut at = tokens.partner[index + 1] + 1;
            while tokens.is_punct(at, b'#') && tokens.kind(at + 1) == Some(tokens::Kind::Open(b'[')) {
                at = tokens.partner[at + 1] + 1;
            }
            if tokens.is_ident(at, "pub") {
                at += 1;
            }
            if tokens.is_ident(at, "extern") && tokens.is_ident(at + 1, "crate") && tokens.kind(at + 2) == Some(tokens::Kind::Ident) {
                found.push(tokens.spelling(at + 2).to_string());
            }
        }
    }
    found
}

/// What a package's build script and features make `cfg` see.
fn cfg_of(graph: &Graph, output: Option<&scripts::Output>, id: &str, release: bool) -> Result<Cfg, String> {
    let platform = graph.platform;
    let mut cfg = Cfg {
        features: graph.node(id).features,
        debug_assertions: !release,
        target_arch: platform.arch.to_string(),
        target_os: platform.os.to_string(),
        target_vendor: platform.vendor.to_string(),
        ..Cfg::default()
    };
    for line in output.map(|output| output.cfgs.as_slice()).unwrap_or_default() {
        match scripts::split_cfg(line)? {
            (name, Some(value)) if name == "feature" => cfg.features.push(value),
            (name, _) if cfg::is_fixed(&name) => {
                return Err(format!("{id}'s build script sets `cfg({line})`, which the target fixes; Danger builds for {}", platform.triple));
            }
            (name, Some(value)) => cfg.valued.push((name, value)),
            (name, None) => cfg.options.push(name),
        }
    }
    Ok(cfg)
}

/// Every `.rs` file of a prepared crate that may be one of its modules.
fn source_files(dir: &Path, top: bool, found: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?.path();
        let name = path.file_name().and_then(|name| name.to_str()).unwrap_or("");
        if top && matches!(name, "tests" | "benches" | "examples" | "build.rs" | "target") {
            continue;
        }
        if path.is_dir() {
            source_files(&path, false, found)?;
        } else if name.ends_with(".rs") {
            found.push(path);
        }
    }
    Ok(())
}

fn base64(bytes: &[u8]) -> String {
    const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut text = String::with_capacity(bytes.len() / 3 * 4 + 80);
    for (index, chunk) in bytes.chunks(3).enumerate() {
        let value = (u32::from(chunk[0]) << 16) | (u32::from(*chunk.get(1).unwrap_or(&0)) << 8) | u32::from(*chunk.get(2).unwrap_or(&0));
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

struct Prepared {
    dir: PathBuf,
    origins: HashMap<String, PathBuf>,
    program: String,
    expansions: usize,
    // Cargo may rewrite a source file. Rattle stages exact copies, whose
    // scratch directory is removed after the command.
    transformed: bool,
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
    let dir = work.join("prepared");
    if dir.exists() {
        let _ = std::fs::remove_dir_all(&dir);
    }
    let mut crates = String::new();
    let mut options: Vec<String> = Vec::new();
    let mut expanders = HashMap::new();
    let mut origins = HashMap::new();
    let mut expansions = 0;
    let last_index = units.len().saturating_sub(1);
    for (unit_index, unit) in units.iter().enumerate() {
        let package: &Package = graph.package(&unit.package)?;
        let copy = dir.join("units").join(&unit.name);
        origins.insert(unit.name.clone(), package.dir.clone());
        stage::package(&package.dir, &copy, &unit.target.root, work)?;
        let relative = unit.target.root.strip_prefix(&package.dir).map_err(|_| format!("{}'s root {} is outside its folder", package.name, unit.target.root.display()))?.to_path_buf();
        let root_folder = relative.parent().map(Path::to_path_buf).unwrap_or_default();
        let output = outputs.get(&unit.package);
        if let Some(output) = output.filter(|output| !output.linked_libs.is_empty()) {
            return Err(format!(
                "{}'s build script links native code ({}). Use `danger build --cargo` for native dependencies. \
                 For Rattle or LLVM, supply a Rust implementation in [package.metadata.danger.rattle.dependencies].",
                package.name,
                output.linked_libs.join(", ")
            ));
        }
        let out_copy = copy.join(&root_folder).join(OUT_COPY);
        let out_dir = match output.and_then(|output| output.out_dir.clone()) {
            Some(original) => {
                host::copy_package(&original, &out_copy)?;
                Some((original, out_copy.clone()))
            }
            None => None,
        };
        let mut scope = Scope { cfg: cfg_of(graph, output, &unit.package, release)?, out_dir, ..Scope::default() };
        for (extern_name, dep_package) in &unit.dep_packages {
            scope.reach.insert(extern_name.clone(), macro_reach(graph, dep_package));
        }
        for reached in scope.reach.values() {
            for (_, macro_package) in reached {
                if let Some(found) = macros.get(macro_package) {
                    scope.definitions.insert(macro_package.clone(), found.definitions.clone());
                }
            }
        }
        let root_text = std::fs::read_to_string(&unit.target.root).map_err(|e| format!("cannot read {}: {e}", unit.target.root.display()))?;
        scope.macro_use = macro_use_crates(&root_text);

        let mut rewriter = Rewriter { scope: &scope, macros, expanders: &mut expanders, expansions: 0 };
        let mut files = Vec::new();
        source_files(&copy, true, &mut files)?;
        for file in files {
            let Ok(text) = std::fs::read_to_string(&file) else { continue };
            let folder = file.parent().map(Path::to_path_buf).unwrap_or_default();
            match rewriter.file(&text, &folder) {
                Ok(rewritten) if rewritten != text => std::fs::write(&file, rewritten).map_err(|e| format!("cannot write {}: {e}", file.display()))?,
                Ok(_) => {}
                Err(message) if message.starts_with("the expander") || message.starts_with("cannot start the expander") => return Err(message),
                Err(message) => eprintln!("danger: {} is left as it is: {message}", file.display()),
            }
        }
        expansions += rewriter.expansions;

        if unit_index == last_index {
            if let Some(module) = model_check {
                let copy_root = copy.join(&relative);
                let current = std::fs::read_to_string(&copy_root).map_err(|e| format!("cannot read {}: {e}", copy_root.display()))?;
                let rewritten = rewrite_main_for_model(&current, module);
                std::fs::write(&copy_root, rewritten).map_err(|e| format!("cannot write {}: {e}", copy_root.display()))?;
                promote_module_visibility(&copy, &root_folder, module)?;
            }
        }

        let name = &unit.name;
        let below: Vec<&str> = unit.deps.iter().map(|(_, dep)| dep.as_str()).collect();
        let root_path = Path::new("units").join(name).join(&relative);
        crates.push_str(&format!("{name}\t{}\t{}\n", root_path.display(), if below.is_empty() { "-".to_string() } else { below.join(",") }));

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
            env.push(("OUT_DIR".to_string(), format!("{manifest_dir}/{}", Path::new(&root_folder).join(OUT_COPY).display())));
        }
        env.extend(output.map(|output| output.env.clone()).unwrap_or_default());
        for (key, value) in env {
            if !value.contains('\n') {
                add("--env", format!("{name}/{key}={value}"));
            }
        }
        if release {
            add("--no-debug-assertions", name.clone());
        }
    }
    for line in &options {
        if line.contains('\n') {
            return Err(format!("an option holds a line break: {line}"));
        }
    }
    std::fs::write(dir.join("crates.tsv"), crates).map_err(|e| format!("cannot write crates.tsv: {e}"))?;
    std::fs::write(dir.join("options.txt"), options.join("\n") + "\n").map_err(|e| format!("cannot write options.txt: {e}"))?;
    let program = units.last().map(|unit| unit.name.clone()).ok_or("the package has no crate to build")?;
    Ok(Prepared { dir, origins, program, expansions, transformed: true })
}

/// Pack the staged sources once. Keeping the compressed stream in memory
/// avoids a second cache copy and the matching disk read for every command.
fn archive(prepared: &Prepared) -> Result<String, String> {
    let mut tar = Command::new("tar");
    #[cfg(target_os = "macos")]
    tar.env("COPYFILE_DISABLE", "1");
    let output = tar.arg("-C").arg(&prepared.dir).args(["-czf", "-", "units", "crates.tsv", "options.txt"])
        .stdin(Stdio::null()).output().map_err(|e| format!("cannot run tar: {e}"))?;
    if !output.status.success() {
        return Err(format!("tar could not pack {}: {}", prepared.dir.display(), String::from_utf8_lossy(&output.stderr).trim()));
    }
    Ok(base64(&output.stdout))
}

/// Send a topologically sorted crate graph to the chosen build host.
fn on_build_host(host: backend::BuildHost, prepared: &Prepared, request: &Request) -> Result<backend::RemoteBuild, String> {
    let mut flags = format!(" --backend {} --target {}", request.backend.name(), request.target.name());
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
        if !cpu.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.')) {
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
    let script = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-{program}.XXXXXX\")\n\
         trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
         base64 -d > \"$dir/crates.tar.gz\" <<'{END_OF_TEXT}'\n{}{END_OF_TEXT}\n\
         tar -C \"$dir\" -xzf \"$dir/crates.tar.gz\"\n\
         cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/{runner_name}\" <<'{END_OF_TEXT}'\n{runner_body}{END_OF_TEXT}\n\
         bash \"$dir/{runner_name}\"{flags} \"$dir\" \"$dir/{program}.out\" >&2\n",
        archive(prepared)?
    );
    Ok(backend::RemoteBuild {
        host: host.with_packages(&format!("cargo-{program}"), prepared.transformed.then(|| prepared.dir.clone()), prepared.origins.clone()),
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
    command.arg(if request.target_cpu.is_some() { "rustc" } else { "build" })
        .args(["--message-format=json-render-diagnostics", "--manifest-path"])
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
    let mut child = command.spawn().map_err(|e| format!("cannot run cargo: {e}"))?;
    let stdout = child.stdout.take().ok_or("cargo has no standard output")?;
    let mut binaries = Vec::new();
    for line in BufReader::new(stdout).lines() {
        let line = line.map_err(|e| format!("cannot read cargo's output: {e}"))?;
        if let Ok(message) = json::Json::parse(&line) {
            if message.get("reason").str() == Some("compiler-artifact") && message.get("target").get("kind").strings().iter().any(|kind| kind == "bin") {
                if let Some(path) = message.get("executable").str() {
                    binaries.push(PathBuf::from(path));
                }
            }
        }
    }
    let status = child.wait().map_err(|e| format!("cargo failed: {e}"))?;
    if !status.success() {
        return Err("Cargo could not compile the project. See the compiler diagnostics above.".into());
    }
    if request.lib {
        return Ok(None);
    }
    if binaries.len() > 1 {
        return Err("Cargo produced multiple executables. Select one with --bin NAME.".into());
    }
    let binary = binaries.pop().ok_or("Cargo produced no executable. Select a binary with --bin NAME or build the library with --lib.")?;
    let Some(output) = &request.output else { return Ok(Some(binary)); };
    if let Some(dir) = output.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    if binary.canonicalize().ok() != output.canonicalize().ok() {
        backend::copy_executable(&binary, output)?;
    }
    Ok(Some(output.clone()))
}

pub enum Product {
    Library,
    Executable(PathBuf),
    Ran(ExitCode),
}

pub fn build(request: &Request, run_on_host: Option<&[String]>, verbose: bool) -> Result<Product, String> {
    // Fail before resolving a workspace or running any build scripts.
    if request.backend == Backend::Rustc {
        return Ok(with_cargo(request)?.map_or(Product::Library, Product::Executable));
    }
    let host = backend::BuildHost::choose()?;
    // mir-llvm emits Linux ELF even when clang is running on a Mac.
    let native_local = request.backend != Backend::Llvm && backend::BuildHost::is_local();
    let platform = TargetPlatform::for_build(request.target, native_local);
    let started = Instant::now();
    let (work, _lock) = crate::home::project_cache(&request.manifest)?;
    let graph = Graph::load(&request.manifest, &work, &request.selection, platform)?;
    let root_pkg = graph.package(&graph.root)?;
    let has_dg = !dg_modules(&root_pkg.dir)?.is_empty();
    if verbose { eprintln!("danger: cargo metadata {:.2} s, {} packages", started.elapsed().as_secs_f64(), graph.packages.len()); }
    let (units, macros) = units(&graph, request)?;
    let started = Instant::now();
    let bin_name = if request.lib { None } else { units.last().map(|unit| unit.target.name.clone()) };
    let outputs = scripts::run(&graph, &work, &request.selection, bin_name.as_deref(), request.release, has_dg)?;
    if verbose { eprintln!("danger: build scripts {:.1} s, {} ran", started.elapsed().as_secs_f64(), outputs.len()); }
    let started = Instant::now();
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let prepared = prepare(&graph, request.release, &work, &units, &outputs, &crates, None)?;
    if verbose {
    eprintln!(
        "danger: {} procedural macro crates, {} expansions, {} crates prepared {:.1} s",
        crates.len(),
        prepared.expansions,
        units.len(),
        started.elapsed().as_secs_f64()
    );
    }
    let started = Instant::now();
    let remote = on_build_host(host, &prepared, request)?;
    if let Some(args) = run_on_host {
        drop(_lock);
        return remote.execute(args).map(Product::Ran);
    }
    let built = remote.download(request.lib)?;
    // Only the build host knows whether --trust-deps consumed an unproved
    // dependency. It reports the proof scope for both downloads and --on-host.
    if !request.verdict || verbose {
        let proof = if request.verdict { "" } else { " (unproved)" };
        eprintln!("danger: {}{proof} back end {:.1} s", request.backend.name(), started.elapsed().as_secs_f64());
    }
    if request.lib { return Ok(Product::Library); }
    let output = request.output.clone().unwrap_or_else(|| {
        let release = if request.release { "-release" } else { "" };
        work.join(format!("{}-{}{release}", prepared.program, request.backend.name()))
    });
    if let Some(dir) = output.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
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
        let expected = text.replace("pub(super)", "pub(crate)").replace("] mod /*", "] pub(crate) mod /*");
        assert_eq!(super::expose_model_child(text, "wake"), Some(expected.clone()));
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
        super::promote_module_visibility(&dir, std::path::Path::new("src"), "outer::inner::parallel::wake").unwrap();
        for (file, child) in &files {
            assert_eq!(fs::read_to_string(file).unwrap(), format!("pub(crate) mod {child};"));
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
}
