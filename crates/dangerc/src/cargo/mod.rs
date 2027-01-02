//! `danger build` of a Cargo package: Cargo resolves dependencies and runs build scripts, the host
//! runs procedural macros, and the fork compiles every crate on the build host.
//! `docs/rust-reach.md`, "Cargo, build scripts and procedural macros", gives the design.

pub mod cfg;
pub use tokens::Tokens;
pub(crate) mod contracts;
mod direct;
mod discover;
pub(crate) use discover::module_name;
pub use discover::{dg_modules, is_model, manifest_of, model_modules};
use discover::{discover_models, promote_module_visibility, rewrite_main_for_model};
#[cfg(test)]
use discover::expose_model_child;
mod native_links;
use native_links::{stage_native_links, HostInfo};
#[cfg(test)]
use native_links::{parse_link_search_path, parse_native_lib, validate_native_archive, NativeLibKind};
mod unit_cache;
use unit_cache::{
    collect_dir_files, is_immutable_package, link_or_copy_dir, read_unit_cache_meta,
    save_unit_cache, unit_cache_key, UnitCacheInput, UnitHasher,
};
pub(crate) use direct::direct_files;
mod fast;
mod files;
mod forms;
mod host;
mod image;
mod listing;
pub(crate) mod json;
mod metadata;
pub(crate) use metadata::target_directory;
mod native;
mod port;
pub(crate) mod rattle;
mod rattle_graph;
pub use native::dispatch;
pub(crate) use native::protect_program_args;
mod rerun;
mod reuse;
mod rewrite;
pub(crate) use rewrite::unquote;
mod scripts;
mod stage;
mod tokens;

use std::collections::{HashMap, HashSet, VecDeque};
use std::ffi::OsStr;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::Instant;

use crate::backend::{self, Backend, IMAGE_SCRIPT, LIBRARY_SCRIPT};
use cfg::Cfg;
use metadata::{Graph, Package, Target, TargetPlatform};
pub use metadata::Selection;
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
    /// Memory-model machine for LLVM lowering and verdict provenance (`acquire-release` or `weak`).
    pub machine: backend::Machine,
    /// Allow unproved third-party dependency crates as explicit trusted boundaries while
    /// still requiring the root crate itself to pass its antt proof.
    pub trust_deps: bool,
    pub target_cpu: Option<String>,
    pub output: Option<PathBuf>,
    pub selection: Selection,
}

mod check;
pub(crate) mod checkers;
pub(crate) mod panic;
pub(crate) mod models;
pub(crate) use check::{check, prepare_check};

/// One crate that the fork compiles.
pub(super) struct Unit {
    /// Its name in the fork's build, unique in the graph.
    pub(super) name: String,
    pub(super) package: String,
    pub(super) target: Target,
    /// Each dependency: what the source calls it, and its unit's name.
    pub(super) deps: Vec<(String, String)>,
    /// For each name the source calls a dependency by, the package it names.
    pub(super) dep_packages: Vec<(String, String)>,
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
    let bin = if let Some(name) = &request.bench {
        root.benches
            .iter()
            .find(|bench| &bench.name == name)
            .cloned()
            .ok_or_else(|| format!("{} has no benchmark {name}", root.name))?
    } else {
        match (&request.bin, root.bins.as_slice()) {
            (Some(name), bins) => bins.iter().find(|bin| &bin.name == name).cloned().ok_or_else(|| format!("{} has no binary {name}", root.name))?,
            (None, [only]) => only.clone(),
            (None, []) => return Err(format!("{} has no binary; `--lib` compiles its library", root.name)),
            (None, bins) => {
                let listed: Vec<&str> = bins.iter().map(|bin| bin.name.as_str()).collect();
                return Err(format!("{} has several binaries; pick one with --bin: {}", root.name, listed.join(", ")));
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
    match graph.package(id)?.name.as_str() {
        "moxcms" => cfg.features.retain(|f| !matches!(f.as_str(), "avx" | "avx512" | "sse" | "neon")),
        "zune-jpeg" => cfg.features.retain(|f| !matches!(f.as_str(), "x86" | "neon" | "portable_simd")),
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
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let path = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?.path();
        let name = path.file_name().and_then(|name| name.to_str()).unwrap_or("");
        if top && matches!(name, "tests" | "benches" | "examples" | "build.rs" | "target") {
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
    /// Local crates with no proc-macros, no OUT_DIR, and no source rewrites
    /// that can be read directly from their workspace directory by Rattle.
    direct_units: HashSet<String>,
    /// How to rewrite one file of each local crate that no procedural macro reaches.
    alone: Vec<files::Alone>,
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
    let mut alone = Vec::new();
    let mut expansions = 0;
    let mut stats = PrepareStats::default();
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
            .map_err(|_| format!("{}'s root {} is outside its folder", package.name, unit.target.root.display()))?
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
        let mut scope = Scope {
            cfg: cfg_of(graph, output, &unit.package, prep.release)?,
            out_dir: None,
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
                    scope.definitions.insert(macro_package.clone(), found.definitions.clone());
                }
            }
        }
        let root_text = std::fs::read_to_string(&unit.target.root)
            .map_err(|e| format!("cannot read {}: {e}", unit.target.root.display()))?;
        scope.macro_use = macro_use_crates(&root_text);
        let out_copy = copy.join(&root_folder).join(OUT_COPY);
        scope.out_dir = output.and_then(|output| output.out_dir.clone()).map(|original| (original, out_copy.clone()));
        scope.source_dir = Some((copy.clone(), package.dir.clone()));
        scope.env.extend(output.map(|output| output.env.clone()).unwrap_or_default());

        let unit_model_check = (unit_index == last_index).then_some(prep.model_check).flatten();
        let mut unit_rewrote_any = false;
        if !cache_enabled {
            if copy.exists() {
                let _ = std::fs::remove_dir_all(&copy);
            }
            let _ = std::fs::remove_file(keys_dir.join(&unit.name));
            unit_rewrote_any |= stage::package(&package.dir, &copy, &unit.target.root, work, unit_model_check.is_none())?;
        }

        let (cache_key, cache_entry, seed) = if cache_enabled {
            let (key, seed) = unit_cache_key(
                &UnitCacheInput {
                    unit,
                    package,
                    relative: &relative,
                    scope: &scope,
                    macros,
                    out_dir: output.and_then(|o| o.out_dir.as_deref()),
                    model_check: unit_model_check,
                    staged_dir: (!immutable).then_some((package.dir.as_path(), work)),
                },
                &mut expander_hashes,
            )?;
            let entry = cache_root.join(format!("{}-{key}", unit.name));
            (Some(key), Some(entry), Some(seed))
        } else {
            (None, None, None)
        };

        let has_macros = scope.reach.values().any(|reached| !reached.is_empty());
        let memo = seed.filter(|_| !immutable || !has_macros).map(|seed| files::Memo { dir: work.join("file-cache"), seed });
        let mut linked = files::Linked::default();
        let mut clean = true;
        if let Some((cached_expansions, rewritten, cached_linked)) = cache_entry.as_deref().and_then(read_unit_cache_meta) {
            let stamp = keys_dir.join(&unit.name);
            let already_staged = copy.exists()
                && cache_key.as_deref().is_some_and(|k| std::fs::read_to_string(&stamp).ok().as_deref() == Some(k));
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
            linked = cached_linked;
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
                unit_rewrote_any |= stage::package(&package.dir, &copy, &unit.target.root, work, unit_model_check.is_none())?;
            }
            if let Some((original, out_copy)) = &scope.out_dir {
                host::copy_package(original, out_copy)?;
            }
            let expansion_cache_dir = work.join("file-cache");
            let expansion_cache = (!immutable && scope.out_dir.is_none()).then_some(expansion_cache_dir.as_path());
            let mut rewriter = Rewriter { scope: &scope, macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new(), expansion_cache };
            let mut files = Vec::new();
            source_files(&copy, true, &mut files)?;
            files.sort();
            order_by_mod_decls(&copy.join(&relative), &mut files);
            for file in files {
                let Ok(text) = std::fs::read_to_string(&file) else { continue };
                match files::rewrite(memo.as_ref(), &copy, file.strip_prefix(&copy).unwrap_or(&file), &text, &mut rewriter, &mut linked) {
                    Ok(rewritten) if rewritten != text => {
                        unit_rewrote_any = true;
                        std::fs::write(&file, rewritten).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
                    }
                    Ok(_) => {}
                    Err(message) if message.starts_with("the expander") || message.starts_with("cannot start the expander") => return Err(message),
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
                let current = std::fs::read_to_string(&copy_root).map_err(|e| format!("cannot read {}: {e}", copy_root.display()))?;
                let rewritten = rewrite_main_for_model(&current, module);
                std::fs::write(&copy_root, rewritten).map_err(|e| format!("cannot write {}: {e}", copy_root.display()))?;
                promote_module_visibility(&copy, &root_folder, module)?;
            }

            if clean {
                if let Some(entry) = &cache_entry {
                    save_unit_cache(&cache_root, entry, &copy, unit_expansions, unit_rewrote_any, &linked)?;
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
        if let Some(memo) = memo.filter(|_| !immutable && unit_model_check.is_none() && clean) {
            let macros = scope.definitions.keys().filter_map(|package| Some((package.clone(), macros.get(package)?.clone()))).collect();
            let is_direct = direct_units.contains(&unit.name);
            alone.push(files::Alone { unit: unit.name.clone(), root: relative.clone(), is_direct, scope: scope.clone(), memo, linked, macros });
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
        if prep.release {
            add("--no-debug-assertions", name.clone());
        }
    }
    let mut proc_macros: Vec<(&String, &host::MacroCrate)> = macros
        .iter()
        .filter(|(_, mc)| mc.definitions.iter().any(|def| matches!(def.kind, host::MacroKind::Bang | host::MacroKind::Derive)))
        .collect();
    proc_macros.sort_by_key(|(package, _)| package.as_str());
    for (package, mc) in proc_macros {
        let key = host::digest(&[package]);
        options.push("--proc-macro".to_string());
        options.push(format!("{key}={}", mc.expander.display()));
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
    std::fs::write(dir.join("crates.tsv"), crates).map_err(|e| format!("cannot write crates.tsv: {e}"))?;
    std::fs::write(dir.join("options.txt"), options.join("\n") + "\n").map_err(|e| format!("cannot write options.txt: {e}"))?;
    let program = units.last().map(|unit| unit.name.clone()).ok_or("the package has no crate to build")?;
    Ok((Prepared { dir, origins, program, expansions, transformed: true, direct_units, alone }, stats))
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
    let output = tar.arg("-C").arg(&prepared.dir).args(["-czf", "-"]).args(&members)
        .stdin(Stdio::null()).output().map_err(|e| format!("cannot run tar: {e}"))?;
    if !output.status.success() {
        return Err(format!("tar could not pack {}: {}", prepared.dir.display(), String::from_utf8_lossy(&output.stderr).trim()));
    }
    Ok(base64(&output.stdout))
}

/// Send a topologically sorted crate graph to the chosen build host.
fn on_build_host(host: backend::BuildHost, prepared: &Prepared, request: &Request, panics: panic::Panics, save_image: Option<&Path>) -> Result<backend::RemoteBuild, String> {
    let mut flags = format!(" --backend {} --target {}{}", request.backend.name(), request.target.name(), panics.flag());
    if request.release {
        flags.push_str(" --release");
    }
    if request.lib {
        flags.push_str(" --check");
    }
    if request.verdict && request.trust_deps {
        flags.push_str(" --trust-deps");
    }
    if request.machine == backend::Machine::Weak {
        flags.push_str(" --machine weak");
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
    let direct_local = backend::BuildHost::is_local() && !request.verdict && panics != panic::Panics::UnwindAll;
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
    let save_image_env = match save_image {
        Some(path) => format!("DANGER_SAVE_IMAGE={} ", backend::shell_quote(&path.to_string_lossy())),
        None => String::new(),
    };
    let script = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-{program}.XXXXXX\")\n\
         {stage_block}\
         cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/link-image.sh\" <<'{END_OF_TEXT}'\n{IMAGE_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/{runner_name}\" <<'{END_OF_TEXT}'\n{runner_body}{END_OF_TEXT}\n\
         {save_image_env}bash \"$dir/{runner_name}\"{flags} \"$dir\" \"$dir/{program}.out\" >&2\n"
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
    Multiple(Vec<PathBuf>),
    Ran(ExitCode),
}

pub fn watch(request: &Request, verbose: bool) -> Result<(), String> {
    if crate::cli::CargoGuide::manifest(&request.manifest).is_virtual_root() {
        let targets = metadata::workspace_targets(&request.manifest, request.bin.as_deref(), request.lib)?;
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

pub fn build(request: &Request, run_on_host: Option<&[String]>, verbose: bool) -> Result<Product, String> {
    // Fail before resolving a workspace or running any build scripts.
    if request.backend == Backend::Rustc {
        return Ok(with_cargo(request)?.map_or(Product::Library, Product::Executable));
    }
    build_native(request, run_on_host, verbose).map_err(|err| {
        if request.backend == Backend::Llvm {
            let mut cmd = vec!["danger".to_owned(), "build".to_owned(), "--backend".to_owned(), "rustc".to_owned()];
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

fn build_native(request: &Request, run_on_host: Option<&[String]>, verbose: bool) -> Result<Product, String> {
    if crate::cli::CargoGuide::manifest(&request.manifest).is_virtual_root() {
        let targets = metadata::workspace_targets(&request.manifest, request.bin.as_deref(), request.lib)?;
        if targets.len() > 1 && (run_on_host.is_some() || request.output.is_some()) {
            let flag = if run_on_host.is_some() { "--on-host" } else { "--output" };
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
                eprintln!("danger: building workspace member `{}` ({}/{total})", target.name, idx + 1);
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
    let macos_arm64_llvm = request.backend == Backend::Llvm
        && backend::BuildHost::is_local()
        && cfg!(target_os = "macos")
        && request.target == backend::Target::Aarch64;
    if request.backend == Backend::Llvm
        && backend::BuildHost::is_local()
        && cfg!(target_os = "macos")
        && !macos_arm64_llvm
        && !tool_on_path("ld.lld")
    {
        return Err(
            "`--backend llvm` for non-ARM64 targets emits Linux ELF executables and requires `ld.lld` (and Linux cross-C toolchains) on PATH, \
             which was not found on this macOS host.\n  \
             For native macOS arm64 binaries, use `danger build --release` (or `--target aarch64`).\n  \
             For Linux LLVM builds, set `DANGER_BUILD_HOST` to a Linux build host."
                .to_string(),
        );
    }
    let native_local = backend::BuildHost::is_local()
        && (request.backend != Backend::Llvm || macos_arm64_llvm);
    let platform = TargetPlatform::for_build(request.target, native_local);
    let started = Instant::now();
    let (work, _lock) = crate::home::project_cache(&request.manifest)?;
    let mut save_image = None;
    if run_on_host.is_none() {
        match fast::try_local_rattle(request, &host, &work, verbose)? {
            fast::Outcome::Built(product) => return Ok(product),
            fast::Outcome::NeedHostedImage(path) => save_image = Some(path),
            fast::Outcome::Fallback => {}
        }
    }
    let mut graph = Graph::load(&request.manifest, &work, &request.selection, platform)?;
    let root_pkg = graph.package(&graph.root)?;
    let effective_lib = request.lib || (request.bin.is_none() && root_pkg.bins.is_empty() && root_pkg.lib.is_some());
    let mut effective_request = request.clone();
    effective_request.lib = effective_lib;
    let request = &effective_request;
    let has_dg = !dg_modules(&root_pkg.dir)?.is_empty();
    if verbose { eprintln!("danger: cargo metadata {:.2} s, {} packages", started.elapsed().as_secs_f64(), graph.packages.len()); }
    let (units_initial, _) = units(&graph, request)?;
    let panics = panic::resolve(&graph, &units_initial, request)?;
    let started = Instant::now();
    let bin_name = if request.lib { None } else { units_initial.last().map(|unit| unit.target.name.clone()) };
    let (report, _) = scripts::remembered(&graph, &work, &request.selection, bin_name.as_deref(), request.release, has_dg, None)?;
    graph.narrow_to_artifacts(&report.artifacts);
    let mut outputs = report.outputs;
    if save_image.is_some() {
        scripts::link_libc(&mut outputs, &graph.root);
    }
    let (units, macros) = units(&graph, request)?;
    if verbose { eprintln!("danger: build scripts {:.1} s, {} ran", started.elapsed().as_secs_f64(), outputs.len()); }
    let started = Instant::now();
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let prep = PrepareOptions {
        release: request.release,
        model_check: None,
        allow_native_links: !request.verdict
            && (request.backend == Backend::Llvm
                || (request.backend == Backend::Rattle
                    && request.target == backend::Target::X86_64
                    && panics == panic::Panics::Abort)),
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
    let remote = on_build_host(host, &prepared, request, panics, save_image.as_deref())?;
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
    if request.verdict && request.target == backend::Target::Aarch64 {
        let validation = if matches!(request.backend, backend::Backend::Rattle | backend::Backend::RattleO3) {
            let contract = crate::arm64_validate::OrderingContract::verified_rattle_arm64();
            crate::arm64_validate::validate_verdict_binary_with_relink(
                &built,
                None,
                &contract,
                &[],
            )?
        } else {
            crate::arm64_validate::validate_verdict_output(
                &built,
                &output,
                request.machine == backend::Machine::Weak,
            )?
        };
        if verbose {
            eprintln!(
                "danger: arm64-validate ok ({}, {} instructions, verdict {}, relink={})",
                validation.report.format.as_str(),
                validation.report.instruction_count,
                &validation.report.verdict_digest[..16],
                validation
                    .relink_deterministic()
                    .map_or("unchecked", |ok| if ok { "deterministic" } else { "mismatch" }),
            );
        }
    }
    if let Some(dir) = output.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    backend::write_executable(&output, &built)?;
    Ok(Product::Executable(output))
}

fn tool_on_path(name: &str) -> bool {
    let Some(paths) = std::env::var_os("PATH") else {
        return false;
    };
    std::env::split_paths(&paths).any(|dir| {
        let candidate = dir.join(name);
        if !candidate.is_file() {
            return false;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            candidate.metadata().is_ok_and(|m| m.permissions().mode() & 0o111 != 0)
        }
        #[cfg(not(unix))]
        {
            true
        }
    })
}


#[cfg(test)]
mod tests;
