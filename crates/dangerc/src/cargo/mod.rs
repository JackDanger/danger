//! `danger build` of a Cargo package: Cargo resolves, vendors and runs build scripts, the host
//! runs procedural macros, and the fork compiles every crate on the build host.
//! `docs/rust-reach.md`, "Cargo, build scripts and procedural macros", gives the design.

pub mod cfg;
mod host;
mod json;
mod metadata;
mod rewrite;
mod scripts;
mod tokens;

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use crate::backend::{self, Backend};
use cfg::Cfg;
use metadata::{Graph, Package, Target};
pub use metadata::Selection;
use rewrite::{Rewriter, Scope, OUT_COPY};

const BUILD_SCRIPT: &str = include_str!("../../../../scripts/cargo-build.sh");
const END_OF_TEXT: &str = "__DANGER_END_OF_TEXT__";

/// What `danger build` was asked to build from a Cargo package.
pub struct Request {
    pub manifest: PathBuf,
    pub bin: Option<String>,
    /// Compile the package's library and every crate below it, and link nothing.
    pub lib: bool,
    pub backend: Backend,
    pub release: bool,
    pub target_cpu: Option<String>,
    pub output: Option<PathBuf>,
    pub selection: Selection,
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
fn prepare(graph: &Graph, request: &Request, work: &Path, units: &[Unit], outputs: &HashMap<String, scripts::Output>, programs: &HashMap<String, PathBuf>, definitions: &HashMap<String, Vec<host::MacroDef>>) -> Result<Prepared, String> {
    let dir = work.join("prepared");
    let mut crates = String::new();
    let mut options: Vec<String> = Vec::new();
    let mut expanders = HashMap::new();
    let mut expansions = 0;
    for unit in units {
        let package: &Package = graph.package(&unit.package)?;
        let copy = dir.join("units").join(&unit.name);
        host::copy_package(&package.dir, &copy)?;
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
        let mut scope = Scope { cfg: cfg_of(graph, output, &unit.package, request.release)?, out_dir, ..Scope::default() };
        for (extern_name, dep_package) in &unit.dep_packages {
            scope.reach.insert(extern_name.clone(), macro_reach(graph, dep_package));
        }
        for reached in scope.reach.values() {
            for (_, macro_package) in reached {
                if let Some(found) = definitions.get(macro_package) {
                    scope.definitions.insert(macro_package.clone(), found.clone());
                }
            }
        }
        let root_text = std::fs::read_to_string(&unit.target.root).map_err(|e| format!("cannot read {}: {e}", unit.target.root.display()))?;
        scope.macro_use = macro_use_crates(&root_text);

        let mut rewriter = Rewriter { scope: &scope, programs, expanders: &mut expanders, expansions: 0 };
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
        if request.release {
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
fn on_build_host(prepared: &Prepared, request: &Request, work: &Path) -> Result<Vec<u8>, String> {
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
    let mut flags = format!(" --backend {}", request.backend.name());
    if request.release {
        flags.push_str(" --release");
    }
    if request.lib {
        flags.push_str(" --check");
    }
    if let Some(cpu) = &request.target_cpu {
        if !cpu.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.')) {
            return Err(format!("no target CPU {cpu}"));
        }
        flags.push_str(&format!(" --target-cpu {cpu}"));
    }
    let program = &prepared.program;
    let script = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-{program}.XXXXXX\")\n\
         trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
         base64 -d > \"$dir/crates.tar.gz\" <<'{END_OF_TEXT}'\n{}{END_OF_TEXT}\n\
         tar -C \"$dir\" -xzf \"$dir/crates.tar.gz\"\n\
         cat > \"$dir/cargo-build.sh\" <<'{END_OF_TEXT}'\n{BUILD_SCRIPT}{END_OF_TEXT}\n\
         bash \"$dir/cargo-build.sh\"{flags} \"$dir\" \"$dir/{program}.out\" >&2\n\
         cat \"$dir/{program}.out\"\n",
        base64(&bytes)
    );
    let host = backend::BuildHost::choose()?;
    let mut shell = Command::new("sh")
        .arg("-c")
        .arg(&host.shell)
        .envs(host.environment.clone())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot start the build shell `{}`: {e}", host.shell))?;
    let mut input = shell.stdin.take().ok_or("the build shell has no standard input")?;
    let writer = std::thread::spawn(move || input.write_all(script.as_bytes()));
    let output = shell.wait_with_output().map_err(|e| format!("the build shell `{}` failed: {e}", host.shell))?;
    writer.join().map_err(|_| "sending the build failed".to_string())?.map_err(|e| format!("cannot send the build to `{}`: {e}", host.shell))?;
    if !output.status.success() || output.stdout.is_empty() {
        return Err(format!(
            "the {} build of {program} failed {}. The messages above are the toolchain's.\n  {}",
            request.backend.name(),
            host.place,
            host.advice
        ));
    }
    Ok(output.stdout)
}

/// `cargo build`, for the rustc back end: the baseline the others are compared with.
fn with_cargo(graph: &Graph, request: &Request, work: &Path) -> Result<PathBuf, String> {
    let mut command = Command::new("cargo");
    command
        .args(["build", "--message-format=json-render-diagnostics", "--offline", "--locked", "--manifest-path"])
        .arg(&graph.manifest)
        .arg("--config")
        .arg(&graph.config)
        .arg("--target-dir")
        .arg(work.join("rustc"))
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
    let mut child = command.spawn().map_err(|e| format!("cannot run cargo build: {e}"))?;
    let stdout = child.stdout.take().ok_or("cargo build has no standard output")?;
    let mut executable = None;
    for line in BufReader::new(stdout).lines() {
        let line = line.map_err(|e| format!("cannot read cargo build's output: {e}"))?;
        if let Ok(message) = json::Json::parse(&line) {
            if message.get("reason").str() == Some("compiler-artifact") && message.get("package_id").str() == Some(graph.root.as_str()) {
                if let Some(path) = message.get("executable").str() {
                    executable = Some(PathBuf::from(path));
                }
            }
        }
    }
    let status = child.wait().map_err(|e| format!("cargo build failed: {e}"))?;
    if !status.success() {
        return Err("cargo build failed".to_string());
    }
    if request.lib {
        return Ok(work.join("rustc"));
    }
    executable.ok_or_else(|| "cargo build wrote no executable".to_string())
}

/// Builds the package, and returns the executable's path, or for `--lib`, `None`.
pub fn build(request: &Request) -> Result<Option<PathBuf>, String> {
    let started = Instant::now();
    let package_dir = request.manifest.parent().map(Path::to_path_buf).unwrap_or_default();
    let work = package_dir.join("target").join("danger-cargo");
    let graph = Graph::load(&request.manifest, &work, &request.selection)?;
    eprintln!("danger: cargo vendor and metadata {:.1} s, {} packages", started.elapsed().as_secs_f64(), graph.packages.len());
    if request.backend == Backend::Rustc {
        let built = with_cargo(&graph, request, &work)?;
        return Ok((!request.lib).then_some(built));
    }
    let (units, macros) = units(&graph, request)?;
    let started = Instant::now();
    let bin_name = if request.lib { None } else { units.last().map(|unit| unit.target.name.clone()) };
    let outputs = scripts::run(&graph, &work, &request.selection, bin_name.as_deref(), request.release)?;
    eprintln!("danger: build scripts (cargo check) {:.1} s, {} ran", started.elapsed().as_secs_f64(), outputs.len());
    let started = Instant::now();
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let programs: HashMap<String, PathBuf> = crates.iter().map(|(id, found)| (id.clone(), found.expander.clone())).collect();
    let definitions: HashMap<String, Vec<host::MacroDef>> = crates.iter().map(|(id, found)| (id.clone(), found.definitions.clone())).collect();
    let prepared = prepare(&graph, request, &work, &units, &outputs, &programs, &definitions)?;
    eprintln!(
        "danger: {} procedural macro crates, {} expansions, {} crates prepared {:.1} s",
        crates.len(),
        prepared.expansions,
        units.len(),
        started.elapsed().as_secs_f64()
    );
    let started = Instant::now();
    let built = on_build_host(&prepared, request, &work)?;
    eprintln!("danger: {} back end {:.1} s", request.backend.name(), started.elapsed().as_secs_f64());
    if request.lib {
        if built != b"compiled\n" {
            return Err("the build host did not say the crates compiled".to_string());
        }
        return Ok(None);
    }
    let output = request.output.clone().unwrap_or_else(|| {
        let release = if request.release { "-release" } else { "" };
        work.join(format!("{}-{}{release}", prepared.program, request.backend.name()))
    });
    if let Some(dir) = output.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    backend::write_executable(&output, &built)?;
    Ok(Some(output))
}

#[cfg(test)]
mod tests {
    use super::{base64, macro_use_crates};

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
}
