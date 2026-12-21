//! `danger build` of a Cargo package: Cargo resolves, vendors and runs build scripts, the host
//! runs procedural macros, and the fork compiles every crate on the build host.
//! `docs/rust-reach.md`, "Cargo, build scripts and procedural macros", gives the design.

pub mod cfg;
mod host;
mod json;
mod metadata;
mod native;
pub use native::dispatch;
mod rewrite;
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
use metadata::{Graph, Package, Target};
pub use metadata::Selection;
use rewrite::{Rewriter, Scope, OUT_COPY};

const BUILD_SCRIPT: &str = include_str!("../../../../scripts/cargo-build.sh");
const VERDICT_SCRIPT: &str = include_str!("../../../../scripts/cargo-verdict.sh");
const CHECK_SCRIPT: &str = include_str!("../../../../scripts/cargo-check.sh");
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

/// What `danger check` / `danger test` was asked to model-check inside a Cargo package.
pub struct CheckRequest {
    pub manifest: PathBuf,
    pub module: Option<String>,
    pub model: Option<String>,
    pub explore_rust: bool,
    pub spec: Option<String>,
    pub variants: Vec<String>,
    pub fine: bool,
    pub bin: Option<String>,
    pub lib: bool,
    pub selection: Selection,
    pub passthrough: Vec<String>,
    /// When true, stream the explorer's output directly to stdout/stderr.
    pub stream: bool,
}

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
            if entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?.is_symlink() {
                continue;
            }
            if path.is_dir() {
                walk(src, &path, found)?;
            } else if path.extension().is_some_and(|ext| ext == "dg") {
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
fn promote_module_visibility(unit_dir: &Path, root_folder: &Path, module: &str) {
    let segments: Vec<&str> = module.split("::").filter(|s| !s.is_empty()).collect();
    if segments.len() < 2 {
        return;
    }
    let mut folder = unit_dir.join(root_folder);
    for window in segments.windows(2) {
        let parent = window[0];
        let child = window[1];
        let candidates = [folder.join(format!("{parent}.rs")), folder.join(parent).join("mod.rs")];
        for file in candidates {
            if let Ok(text) = std::fs::read_to_string(&file) {
                let needle = format!("mod {child};");
                let pub_needle = format!("pub mod {child};");
                let pub_crate = format!("pub(crate) mod {child};");
                if text.contains(&needle) && !text.contains(&pub_needle) && !text.contains(&pub_crate) {
                    let updated = text.replacen(&needle, &pub_crate, 1);
                    let _ = std::fs::write(&file, updated);
                }
            }
        }
        folder = folder.join(parent);
    }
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
    for id in packages {
        let package = graph.package(id)?;
        if let Some(lib) = &package.lib {
            let name = if count[&lib.crate_name] > 1 { format!("{}_{}", lib.crate_name, identifier(&package.version)) } else { lib.crate_name.clone() };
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
    let mut cfg = Cfg { features: graph.node(id).features, debug_assertions: !release, ..Cfg::default() };
    for line in output.map(|output| output.cfgs.as_slice()).unwrap_or_default() {
        match scripts::split_cfg(line)? {
            (name, Some(value)) if name == "feature" => cfg.features.push(value),
            (name, _) if cfg::is_fixed(&name) => {
                return Err(format!("{id}'s build script sets `cfg({line})`, which the target fixes; Danger builds for x86-64 Linux"));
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
    program: String,
    expansions: usize,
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
    model_check: Option<(&str, &[String], Option<&str>)>,
) -> Result<Prepared, String> {
    let dir = work.join("prepared");
    if dir.exists() {
        let _ = std::fs::remove_dir_all(&dir);
    }
    let mut crates = String::new();
    let mut options: Vec<String> = Vec::new();
    let mut expanders = HashMap::new();
    let mut expansions = 0;
    let last_index = units.len().saturating_sub(1);
    for (unit_index, unit) in units.iter().enumerate() {
        let package: &Package = graph.package(&unit.package)?;
        let copy = dir.join("units").join(&unit.name);
        stage::package(&package.dir, &copy, &unit.target.root, work)?;
        let relative = unit.target.root.strip_prefix(&package.dir).map_err(|_| format!("{}'s root {} is outside its folder", package.name, unit.target.root.display()))?.to_path_buf();
        let root_folder = relative.parent().map(Path::to_path_buf).unwrap_or_default();
        let output = outputs.get(&unit.package);
        if let Some(output) = output.filter(|output| !output.linked_libs.is_empty()) {
            return Err(format!(
                "{}'s build script links native code ({}), and Danger's back ends link none",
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
            if let Some((module, variants, spec)) = model_check {
                let copy_root = copy.join(&relative);
                let current = std::fs::read_to_string(&copy_root).map_err(|e| format!("cannot read {}: {e}", copy_root.display()))?;
                let rewritten = rewrite_main_for_model(&current, module);
                std::fs::write(&copy_root, rewritten).map_err(|e| format!("cannot write {}: {e}", copy_root.display()))?;
                promote_module_visibility(&copy, &root_folder, module);
                for variant in variants {
                    options.push("--feature".to_string());
                    options.push(format!("{}/{variant}", unit.name));
                }
                if let Some(spec) = spec {
                    options.push("--feature".to_string());
                    options.push(format!("{}/danger_spec_{spec}", unit.name));
                }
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
    Ok(Prepared { dir, program, expansions })
}

/// Sends the prepared crates to the build host, builds them there, and returns what the build
/// wrote to its standard output: the executable, or `compiled` for `--lib`.
fn on_build_host(host: backend::BuildHost, prepared: &Prepared, request: &Request, work: &Path) -> Result<backend::RemoteBuild, String> {
    let archive = work.join("crates.tar.gz");
    let status = Command::new("tar")
        .arg("-C")
        .arg(&prepared.dir)
        .arg("-czf")
        .arg(&archive)
        .args(["units", "crates.tsv", "options.txt"])
        .status()
        .map_err(|e| format!("cannot run tar: {e}"))?;
    if !status.success() {
        return Err(format!("tar could not pack {}", prepared.dir.display()));
    }
    let bytes = std::fs::read(&archive).map_err(|e| format!("cannot read {}: {e}", archive.display()))?;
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
        base64(&bytes)
    );
    Ok(backend::RemoteBuild {
        host,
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
    // Fail before vendoring a workspace or running any build scripts.
    if request.backend == Backend::Rustc {
        return Ok(with_cargo(request)?.map_or(Product::Library, Product::Executable));
    }
    let host = backend::BuildHost::choose()?;
    let started = Instant::now();
    let (work, _lock) = crate::home::project_cache(&request.manifest)?;
    let graph = Graph::load(&request.manifest, &work, &request.selection)?;
    let root_pkg = graph.package(&graph.root)?;
    let has_dg = !dg_modules(&root_pkg.dir)?.is_empty();
    if verbose { eprintln!("danger: cargo vendor and metadata {:.1} s, {} packages", started.elapsed().as_secs_f64(), graph.packages.len()); }
    let (units, macros) = units(&graph, request)?;
    let started = Instant::now();
    let bin_name = if request.lib { None } else { units.last().map(|unit| unit.target.name.clone()) };
    let outputs = scripts::run(&graph, &work, &request.selection, bin_name.as_deref(), request.release, has_dg)?;
    if verbose { eprintln!("danger: build scripts (cargo check) {:.1} s, {} ran", started.elapsed().as_secs_f64(), outputs.len()); }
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
    let remote = on_build_host(host, &prepared, request, &work)?;
    if let Some(args) = run_on_host {
        drop(_lock);
        return remote.execute(args).map(Product::Ran);
    }
    let built = remote.download(request.lib)?;
    let proof = if request.verdict { "with a verdict" } else { "unproved" };
    eprintln!("danger: {} ({proof}) back end {:.1} s", request.backend.name(), started.elapsed().as_secs_f64());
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

fn shell_quote(word: &str) -> String {
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

/// Model-checks one `.dg` module inside a Cargo package on the build host.
pub fn check(request: &CheckRequest) -> Result<backend::ExploreOutput, String> {
    let started = Instant::now();
    let package_dir = request.manifest.parent().map(Path::to_path_buf).unwrap_or_default();
    let modules = model_modules(&package_dir)?;
    let rust = modules.is_empty();
    if rust && (request.module.is_some() || request.model.is_some() || request.spec.is_some() || !request.variants.is_empty()) {
        return Err(format!("{} contains no .dg models under src/. Pass a .dg file or select a package with -p NAME.", request.manifest.display()));
    }
    if rust && !request.explore_rust {
        return Err("no .dg models found. Add --explorer mir to explore a Rust binary, or --cargo for a Rust type check.".into());
    }
    if rust && request.lib {
        return Err("the MIR explorer needs an entry point. Select an executable with --bin NAME.".into());
    }
    let root_name = request.manifest.display();
    let chosen_module = match &request.module {
        Some(wanted) => {
            let normalized = module_name(wanted);
            if modules.iter().any(|(name, _)| name == &normalized) {
                normalized
            } else {
                let listed: Vec<&str> = modules.iter().map(|(n, _)| if n.is_empty() { "<root>" } else { n.as_str() }).collect();
                return Err(format!(
                    "{} has no .dg module `{wanted}`; found: {}",
                    root_name,
                    listed.join(", ")
                ));
            }
        }
        None if rust => String::new(),
        None if modules.len() == 1 => modules[0].0.clone(),
        None => {
            let listed: Vec<&str> = modules.iter().map(|(n, _)| if n.is_empty() { "<root>" } else { n.as_str() }).collect();
            return Err(format!(
                "{} has several .dg modules ({}); pick one with `--module NAME`, or run `danger test {}` to check all of them",
                root_name,
                listed.join(", "),
                request.manifest.display()
            ));
        }
    };

    let mut variants = request.variants.clone();
    if !rust && (!variants.is_empty() || request.model.is_some() || request.spec.is_some()) {
        let (_, path) = modules.iter().find(|(name, _)| name == &chosen_module).ok_or("missing model file")?;
        let source = crate::Source::load(path)?;
        source.known_variants(&variants)?;
        if let Some(model) = &request.model {
            if !source.program.models.iter().any(|m| m.name.as_ref() == Some(model)) {
                return Err(format!("{}: no `model {model}`", path.display()));
            }
            variants.push(model.clone());
        }
        if let Some(spec) = &request.spec {
            if !source.program.specs.iter().any(|s| s.name == *spec) {
                return Err(format!("{}: no `spec {spec}`", path.display()));
            }
        }
    }
    let host = backend::BuildHost::choose()?;
    let (work, _lock) = crate::home::project_cache(&request.manifest)?;
    let graph = Graph::load(&request.manifest, &work, &request.selection)?;
    let root_pkg = graph.package(&graph.root)?;
    // Pick which target owns the module: explicit --lib/--bin, or prefer the target whose root
    // mentions the top-level module segment, falling back to lib if present else the sole bin.
    let top_segment = chosen_module.split("::").next().unwrap_or("");
    let target_mentions = |target: &Target| -> bool {
        if top_segment.is_empty() {
            return target.root.extension().is_some_and(|e| e == "dg");
        }
        std::fs::read_to_string(&target.root)
            .ok()
            .is_some_and(|text| text.contains(&format!("mod {top_segment};")) || text.contains(&format!("mod {top_segment} ")))
    };
    let (use_lib, use_bin) = if rust {
        (false, request.bin.clone())
    } else if request.lib {
        (true, None)
    } else if let Some(bin) = &request.bin {
        (false, Some(bin.clone()))
    } else if root_pkg.lib.as_ref().is_some_and(target_mentions) {
        (true, None)
    } else if let Some(bin) = root_pkg.bins.iter().find(|b| target_mentions(b)) {
        (false, Some(bin.name.clone()))
    } else if root_pkg.lib.is_some() {
        (true, None)
    } else if root_pkg.bins.len() == 1 {
        (false, Some(root_pkg.bins[0].name.clone()))
    } else {
        return Err(format!(
            "{} has multiple targets; pass --lib or --bin NAME to select where `{chosen_module}` lives",
            root_pkg.name
        ));
    };

    let dummy_build = Request {
        manifest: request.manifest.clone(),
        bin: use_bin.clone(),
        lib: use_lib,
        backend: Backend::Llvm,
        target: backend::Target::X86_64,
        release: false,
        verdict: false,
        trust_deps: false,
        target_cpu: None,
        output: None,
        selection: request.selection.clone(),
    };
    let (units, macros) = units(&graph, &dummy_build)?;
    let bin_name = if use_lib { None } else { units.last().map(|unit| unit.target.name.clone()) };
    let outputs = scripts::run(&graph, &work, &request.selection, bin_name.as_deref(), false, !rust)?;
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let prepared = prepare(
        &graph,
        false,
        &work,
        &units,
        &outputs,
        &crates,
        (!rust).then_some((chosen_module.as_str(), variants.as_slice(), request.spec.as_deref())),
    )?;
    if request.stream {
        let label = if chosen_module.is_empty() { root_pkg.name.as_str() } else { chosen_module.as_str() };
        eprintln!(
            "danger: checking `{label}` ({} crates prepared in {:.1} s)",
            units.len(),
            started.elapsed().as_secs_f64()
        );
    }

    let archive = work.join("crates.tar.gz");
    let status = Command::new("tar")
        .arg("-C")
        .arg(&prepared.dir)
        .arg("-czf")
        .arg(&archive)
        .args(["units", "crates.tsv", "options.txt"])
        .status()
        .map_err(|e| format!("cannot run tar: {e}"))?;
    if !status.success() {
        return Err(format!("tar could not pack {}", prepared.dir.display()));
    }
    let bytes = std::fs::read(&archive).map_err(|e| format!("cannot read {}: {e}", archive.display()))?;
    let rust_flag = if rust { " --rust" } else { "" };
    let fine_flag = if request.fine { " --fine" } else { "" };
    let extra_args: String = request.passthrough.iter().map(|a| format!(" {}", shell_quote(a))).collect();
    let program = &prepared.program;
    let script = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-check-{program}.XXXXXX\")\n\
         trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
         base64 -d > \"$dir/crates.tar.gz\" <<'{END_OF_TEXT}'\n{}{END_OF_TEXT}\n\
         tar -C \"$dir\" -xzf \"$dir/crates.tar.gz\"\n\
         cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/cargo-check.sh\" <<'{END_OF_TEXT}'\n{CHECK_SCRIPT}{END_OF_TEXT}\n\
         bash \"$dir/cargo-check.sh\"{rust_flag}{fine_flag} \"$dir\" --{extra_args}\n",
        base64(&bytes)
    );
    let output = host.run(script, if request.stream { backend::Capture::Stream } else { backend::Capture::Both })?;
    Ok(output.into())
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
