//! Build scripts, compiled and run by Cargo itself. `cargo check` builds and runs every build
//! script of the graph with the environment Cargo gives it, `DEP_*` metadata, `OUT_DIR` and the
//! profile included, and reports what each printed as a `build-script-executed` message. Danger
//! keeps those reports, so a script's `cargo:` lines mean what they mean under Cargo.

use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::mpsc;

use super::files::{Inputs, state_of};
use super::json::Json;
use super::metadata::{Graph, Selection};
use super::rerun::{Run, Script, runs_in};
use super::tokens::Tokens;
use super::unit_cache::contents_of;
use crate::cli::quoted;

fn host_target_triple() -> Option<String> {
    let output = Command::new("rustc").arg("-vV").output().ok()?;
    if !output.status.success() {
        return None;
    }
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| line.strip_prefix("host: ").map(|s| s.trim().to_string()))
}

fn has_rustc_target(triple: &str) -> bool {
    let Ok(output) = Command::new("rustc")
        .args(["--print", "target-libdir", "--target", triple])
        .output()
    else {
        return false;
    };
    if !output.status.success() {
        return false;
    }
    let dir = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    dir.is_dir()
        && std::fs::read_dir(&dir)
            .ok()
            .is_some_and(|mut entries| entries.any(|entry| {
                entry.ok().is_some_and(|e| {
                    e.file_name()
                        .to_str()
                        .is_some_and(|n| n.starts_with("libcore-") && n.ends_with(".rlib"))
                })
            }))
}

/// What one build script printed.
#[derive(Clone, Debug, Default)]
pub struct Output {
    /// Each `cargo:rustc-cfg`, as `name` or `name="value"`.
    pub cfgs: Vec<String>,
    /// Each `cargo:rustc-env`.
    pub env: Vec<(String, String)>,
    pub out_dir: Option<PathBuf>,
    /// Each `cargo:rustc-link-lib`.
    pub linked_libs: Vec<String>,
    pub linked_paths: Vec<String>,
}

/// Results of `cargo check`: build-script outputs and per-package compiled artifact features.
#[derive(Clone, Debug, Default)]
pub struct Report {
    pub outputs: HashMap<String, Output>,
    pub artifacts: HashMap<String, Vec<String>>,
    /// The local scripts that ran now.
    runs: Vec<Run>,
}

fn danger_target_arch(triple: &str) -> Option<&'static str> {
    let arch = triple.split('-').next()?;
    if arch == "x86_64" {
        Some("x86_64")
    } else if arch == "aarch64" {
        Some("aarch64")
    } else if arch.starts_with("riscv64") {
        Some("riscv64")
    } else {
        None
    }
}

/// When a cross build reaches C code with no cross C toolchain, cc-rs's failure
/// names a tool the PATH lacks and tells the driver nothing about why it looked.
/// Point at the ways out. Emits nothing for native builds or foreign errors.
fn cross_cc_hint(errors: &str, host_triple: Option<&str>, platform_triple: &str) -> String {
    if host_triple == Some(platform_triple) {
        return String::new();
    }
    if !(errors.contains("Compiler family detection failed") || errors.contains("failed to find tool \"")) {
        return String::new();
    }
    if let Some(host) = host_triple {
        if host.contains("-apple-darwin") && platform_triple.contains("-linux-") {
            return format!(
                "The dependency crate compiled C for the Linux target `{platform_triple}` and no cross C toolchain is in the PATH. \
                 For a native macOS build use `--backend rattle-o3` (or `--backend rustc`), or build Linux LLVM on a Linux host with `DANGER_BUILD_HOST`.\n"
            );
        }
    }
    let native = match host_triple {
        Some(host) if host.contains("-linux-") && platform_triple.contains("-linux-") => {
            match danger_target_arch(host) {
                Some(arch) if Some(arch) != danger_target_arch(platform_triple) => {
                    format!(" or build for this machine with `--target {arch}`")
                }
                _ => String::new(),
            }
        }
        _ => String::new(),
    };
    format!("The dependency crate compiled C for the cross target `{platform_triple}` and no cross C toolchain is in the PATH. Install the target's cross C toolchain{native}.\n")
}

/// A report, and the file with its inputs and what the scripts did, unless they cannot all be known.
type Remembered = (Report, Option<(PathBuf, Said)>);

/// `remembered` on a thread of its own, while Cargo has only the root package left to check.
pub struct Checking {
    expected: Report,
    words: mpsc::Receiver<Word>,
}

enum Word {
    Early(Report),
    Done(Result<Remembered, String>),
}

impl Checking {
    /// Waits for Cargo. The first value says whether the report is the one that `begin` gave.
    pub fn finish(self) -> Result<(bool, Remembered), String> {
        let done = finished(&self.words)?;
        Ok((done.0.tells_the_same(&self.expected), done))
    }
}

fn finished(words: &mpsc::Receiver<Word>) -> Result<Remembered, String> {
    loop {
        match words.recv() {
            Ok(Word::Early(_)) => {}
            Ok(Word::Done(result)) => return result,
            Err(_) => return Err("the thread that runs cargo check has died".into()),
        }
    }
}

/// The same as `remembered`, but it gives the report as soon as every build script and dependency is
/// done, together with the check of the root package that still runs. That check has to finish before
/// anyone hears that the build succeeded.
pub fn begin(
    graph: &Graph,
    work: &Path,
    selection: &Selection,
    bin: Option<&str>,
    release: bool,
    allow_root_error: bool,
) -> Result<(Remembered, Option<Checking>), String> {
    let (tell, words) = mpsc::channel();
    let (graph, work, selection, bin) = (graph.clone(), work.to_owned(), selection.clone(), bin.map(str::to_owned));
    std::thread::spawn(move || {
        let early = |report| {
            let _ = tell.send(Word::Early(report));
        };
        let done = remembered(&graph, &work, &selection, bin.as_deref(), release, allow_root_error, Some(&early));
        let _ = tell.send(Word::Done(done));
    });
    match words.recv() {
        Ok(Word::Early(report)) => Ok(((report.clone(), None), Some(Checking { expected: report, words }))),
        Ok(Word::Done(result)) => Ok((result?, None)),
        Err(_) => Err("the thread that runs cargo check has died".into()),
    }
}

/// The report once only the root package is left, with the features that Cargo resolved for it.
fn all_but_root(graph: &Graph, outputs: &HashMap<String, Output>, artifacts: &HashMap<String, Vec<String>>) -> Option<Report> {
    let is_done = |package: &super::metadata::Package| {
        artifacts.contains_key(&package.id) && (package.build_script.is_none() || outputs.contains_key(&package.id))
    };
    let root = graph.packages.get(&graph.root)?;
    if root.build_script.is_some() && !outputs.contains_key(&root.id) || !graph.packages.values().all(|it| it.id == root.id || is_done(it)) {
        return None;
    }
    let mut artifacts = artifacts.clone();
    artifacts.entry(root.id.clone()).or_insert_with(|| graph.nodes.get(&root.id).map(|node| node.features.clone()).unwrap_or_default());
    Some(Report { outputs: outputs.clone(), artifacts, runs: Vec::new() })
}

/// The same as `run`, without Cargo while nothing changed that a build script reads. It also gives
/// the file that says what those inputs are, for `said_now`, unless they cannot all be known.
pub fn remembered(
    graph: &Graph,
    work: &Path,
    selection: &Selection,
    bin: Option<&str>,
    release: bool,
    allow_root_error: bool,
    early: Option<&dyn Fn(Report)>,
) -> Result<Remembered, String> {
    let mut parts = vec![
        crate::daemon::current_exe_stamp().to_string(),
        format!("{:?} {bin:?} {release} {allow_root_error} {}", graph.manifest, graph.platform.triple),
        selection.arguments().join("\n"),
    ];
    for id in graph.packages.keys() {
        let mut features = graph.nodes.get(id).map(|node| node.features.clone()).unwrap_or_default();
        features.sort();
        parts.push(format!("{id} {}", features.join(",")));
    }
    let mut variables: Vec<String> = std::env::vars_os()
        .filter(|(name, _)| ["CARGO", "RUST"].iter().any(|start| name.to_string_lossy().starts_with(start)))
        .map(|(name, value)| format!("{name:?}={value:?}"))
        .collect();
    variables.sort();
    parts.extend(variables);
    let key = crate::cli::toolchain::sha256_bytes(parts.join("\0").as_bytes());
    let path = work.join(format!("scripts-{}.json", &key[..24]));
    let before = Kept::read(&path);
    if let Some(kept) = Kept::current(&path, work) {
        let said = kept.said();
        return Ok((kept.report, Some((path, said))));
    }
    let _ = std::fs::remove_file(&path);
    let started = std::time::SystemTime::now();
    let states: HashMap<&str, String> = local_scripts(graph).map(|package| (package.id.as_str(), state_of(&package.dir))).collect();
    let mut report = run(graph, work, selection, bin, release, allow_root_error, early)?;
    // Cargo tells of no run where it needed none.
    report.runs.extend(before.into_iter().flat_map(|kept| kept.scripts).map(|script| script.run));
    let Some((inputs, scripts)) = inputs(graph, &report, started, &states) else { return Ok((report, None)) };
    let kept = Kept { report, inputs, scripts };
    let (is_written, said) = (kept.write(&path), kept.said());
    Ok((kept.report, is_written.then_some((path, said))))
}

fn local_scripts(graph: &Graph) -> impl Iterator<Item = &super::metadata::Package> {
    graph.packages.values().filter(|package| package.build_script.is_some() && !super::is_immutable_package(&package.id))
}

/// Links the package with libc, as rustc links each program.
pub fn link_libc(outputs: &mut HashMap<String, Output>, package: &str) {
    let libraries = &mut outputs.entry(package.to_owned()).or_default().linked_libs;
    if !libraries.iter().any(|library| library == "c") {
        libraries.push("c".into());
    }
}

/// What the scripts of a report did, to compare with what a plan was made from.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Said {
    /// A digest of all but what is in the folders of `made`.
    pub report: String,
    /// The `OUT_DIR` of each local script, with a digest of what is there.
    pub made: BTreeMap<PathBuf, String>,
}

/// What the scripts of the report that `remembered` kept at `path` do now. None if Cargo has to say.
pub fn said_now(path: &Path, work: &Path) -> Option<Said> {
    Kept::current(path, work).map(|kept| kept.said())
}

#[derive(Default)]
struct Kept {
    report: Report,
    inputs: Inputs,
    /// The local ones, which run here again after a change.
    scripts: Vec<Script>,
}

impl Kept {
    /// The one at `path`, with what each script does now that has to run again. If only Cargo can tell,
    /// it is forgotten, so that no script runs for this twice.
    fn current(path: &Path, work: &Path) -> Option<Self> {
        let mut kept = Self::read(path)?;
        if !kept.inputs.hold() {
            return None;
        }
        let before: Vec<Inputs> = kept.scripts.iter().map(|script| script.inputs.clone()).collect();
        if kept.renew(work).is_none() {
            let _ = std::fs::remove_file(path);
            return None;
        }
        // Without this they only run again.
        let is_same = kept.scripts.iter().zip(&before).all(|(script, inputs)| script.inputs == *inputs);
        (is_same || kept.write(path)).then_some(kept)
    }

    fn renew(&mut self, work: &Path) -> Option<()> {
        for script in &mut self.scripts {
            let mut outputs = self.report.outputs.values_mut().filter(|output| output.out_dir.as_ref() == Some(&script.out_dir));
            let (Some(output), None) = (outputs.next(), outputs.next()) else { return None };
            output.env = script.renew(&output.env, work)?;
        }
        Some(())
    }

    fn said(&self) -> Said {
        Said {
            // Cargo may also have run the script of a package that isn't local.
            report: super::host::digest(&[&self.report.json(), &self.inputs.json()]),
            made: self.scripts.iter().map(|script| (script.out_dir.clone(), script.made.clone())).collect(),
        }
    }

    fn write(&self, path: &Path) -> bool {
        let scripts: Vec<String> = self.scripts.iter().map(Script::json).collect();
        let text = format!("{{\"inputs\":{},\"report\":{},\"scripts\":[{}]}}", self.inputs.json(), self.report.json(), scripts.join(","));
        let part = path.with_extension(format!("{}.part", std::process::id()));
        std::fs::write(&part, text).and_then(|()| std::fs::rename(&part, path)).is_ok()
    }

    fn read(path: &Path) -> Option<Self> {
        let kept = Json::parse(&std::fs::read_to_string(path).ok()?).ok()?;
        Some(Self {
            report: Report::read(kept.get("report")),
            inputs: Inputs::read(kept.get("inputs"))?,
            scripts: kept.get("scripts").array().iter().map(Script::read).collect::<Option<_>>()?,
        })
    }
}

/// The file in which Cargo keeps what a script printed, given the folder of its run. Cargo 1.101 moved it.
fn printed(run: &Path) -> Option<PathBuf> {
    ["output", "run/stdout"].map(|name| run.join(name)).into_iter().find(|file| file.is_file())
}

/// The files that a script of the package in `folder` is compiled from, or None if that is not plain.
fn sources_of(script: &Path, folder: &Path) -> Option<Vec<PathBuf>> {
    let (mut sources, mut open) = (Vec::new(), vec![script.to_owned()]);
    while let Some(file) = open.pop() {
        let text = std::fs::read_to_string(&file).ok()?;
        let tokens = Tokens::lex(&text).ok()?;
        let is_named = |word: &str| (0..tokens.len()).filter(|at| tokens.is_ident(*at, word) && tokens.is_punct(at + 1, b'!')).count();
        let has_module = (0..tokens.len()).any(|at| tokens.is_ident(at, "mod") && tokens.is_punct(at + 2, b';'));
        let named = super::stage::names(&text);
        if has_module || named.len() != ["include", "include_str", "include_bytes"].map(is_named).iter().sum::<usize>() {
            return None;
        }
        for it in named {
            let path = it.from(folder, file.parent()?);
            if it.is_code() && !sources.contains(&path) && path != file {
                open.push(path);
            } else {
                sources.push(path);
            }
        }
        sources.push(file);
    }
    Some(sources)
}

/// What decides whether Cargo runs a script of `graph` again: what each script printed, or its whole
/// package if it named nothing. `states` has those of the packages from before. None if that cannot be
/// told, or if a file changed since `started`.
fn inputs(graph: &Graph, report: &Report, started: std::time::SystemTime, states: &HashMap<&str, String>) -> Option<(Inputs, Vec<Script>)> {
    let (mut found, mut scripts) = (Inputs::default(), Vec::new());
    for file in super::metadata::cargo_config_files() {
        found.path(file);
    }
    if let Some(home) = std::env::var_os("RUSTUP_HOME").map(PathBuf::from).or_else(|| std::env::home_dir().map(|home| home.join(".rustup"))) {
        found.path(home.join("settings.toml"));
    }
    for folder in graph.manifest.parent()?.ancestors() {
        found.path(folder.join("Cargo.toml"));
        found.path(folder.join("Cargo.lock"));
    }
    let changed_since = |path: &Path| std::fs::metadata(path).and_then(|m| m.modified()).is_ok_and(|at| at >= started);
    for package in graph.packages.values() {
        let is_local = !super::is_immutable_package(&package.id);
        if is_local {
            found.path(package.dir.join("Cargo.toml"));
        }
        let Some(script) = &package.build_script else { continue };
        let uses = graph.nodes.get(&package.id).map(|node| node.deps.as_slice()).unwrap_or_default();
        let mut below: Vec<&str> = uses.iter().filter(|dep| dep.is_build).map(|dep| dep.package.as_str()).collect();
        let mut seen = std::collections::HashSet::new();
        while let Some(id) = below.pop() {
            if !super::is_immutable_package(id) {
                return None;
            }
            if seen.insert(id) {
                below.extend(graph.nodes.get(id).into_iter().flat_map(|node| &node.deps).map(|dep| dep.package.as_str()));
            }
        }
        if is_local {
            for source in sources_of(script, &package.dir)? {
                if changed_since(&source) {
                    return None;
                }
                found.path(source);
            }
        }
        let Some(output) = report.outputs.get(&package.id) else { continue };
        let out_dir = output.out_dir.as_ref()?;
        let printed = printed(out_dir.parent()?)?;
        let printed_text = std::fs::read_to_string(&printed).ok()?;
        found.path(printed.clone());
        let (mut is_told, mut named) = (false, Inputs::default());
        for line in printed_text.lines() {
            let Some((name, value)) = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:")).and_then(|l| l.split_once('=')) else { continue };
            match name {
                "rerun-if-changed" => {
                    let path = package.dir.join(value);
                    if !path.exists() || changed_since(&path) {
                        return None;
                    }
                    if is_local || !path.starts_with(&package.dir) {
                        named.path(path);
                    }
                }
                "rerun-if-env-changed" => named.variable(value),
                _ => continue,
            }
            is_told = true;
        }
        if !is_local {
            found.extend(named);
            continue;
        }
        if !is_told {
            named.path_as(package.dir.clone(), states.get(package.id.as_str())?.clone());
        }
        let is_its_run = |run: &&Run| run.variable("OUT_DIR").is_some_and(|dir| Path::new(dir) == out_dir) && run.program.is_file();
        match report.runs.iter().find(is_its_run) {
            Some(run) => scripts.push(Script {
                folder: package.dir.clone(),
                inputs: named,
                run: run.clone(),
                printed,
                out_dir: out_dir.clone(),
                made: contents_of(out_dir)?,
            }),
            None => found.extend(named),
        }
    }
    Some((found, scripts))
}

/// Runs `cargo check` on the graph's root package, which runs every build script, and returns
/// what each printed, by package, along with the features Cargo actually enabled per package
/// (avoiding workspace-wide feature unification leaks from `cargo metadata`). `bin` limits the
/// check to one binary. When `allow_root_error` is set (for a root package containing `.dg`
/// modules that rustc does not read), a compile error confined to the root crate is ignored once
/// every build script and dependency succeeded. `early` hears the report once only the root is left.
pub fn run(
    graph: &Graph,
    work: &Path,
    selection: &Selection,
    bin: Option<&str>,
    release: bool,
    allow_root_error: bool,
    mut early: Option<&dyn Fn(Report)>,
) -> Result<Report, String> {
    // Keep Cargo's dependency diagnostics, including for mixed .dg roots.
    // A standalone crate without a build script has no inputs to prepare.
    let has_scripts = graph.packages.values().any(|package| package.build_script.is_some());
    if graph.packages.len() == 1 && !has_scripts {
        return Ok(Report::default());
    }
    let mut command = Command::new("cargo");
    command
        .args(["check", "--message-format=json", "--manifest-path"])
        .arg(&graph.manifest)
        .arg("--target-dir")
        .arg(work.join("check"))
        .args(selection.arguments())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let platform = graph.platform;
    let host_triple = host_target_triple();
    let cross = host_triple.as_deref() != Some(platform.triple);
    // Cargo runs build scripts on the host, but their TARGET and CARGO_CFG_*
    // must describe the output. Host cfgs can select the wrong assembly kernel.
    // Ask Cargo even without a local rust-std. A .dg root can need only
    // its build script's output, with no Rust dependency to cross-compile.
    if cross && (has_scripts || has_rustc_target(platform.triple)) {
        command.args(["--target", platform.triple]);
    }
    match bin {
        Some(name) => {
            command.args(["--bin", name]);
        }
        None => {
            command.arg("--lib");
        }
    }
    if release {
        command.arg("--release");
    }
    let tells_runs = local_scripts(graph).next().is_some();
    if tells_runs {
        // The words are read here, so they have no colors, whatever Cargo's settings say.
        command.args(["-vv", "--color", "never"]);
    }
    let mut child = command.spawn().map_err(|e| format!("cannot run cargo check: {e}"))?;
    let stdout = child.stdout.take().ok_or("cargo check has no standard output")?;
    let stderr = child.stderr.take().ok_or("cargo check has no standard error")?;
    let errors = std::thread::spawn(move || {
        let mut text = String::new();
        let _ = std::io::Read::read_to_string(&mut BufReader::new(stderr), &mut text);
        text
    });
    let mut outputs = HashMap::new();
    let mut artifacts: HashMap<String, Vec<String>> = HashMap::new();
    // json-render-diagnostics removes compiler-message records from stdout.
    // Keep the actual package IDs so that only expected mixed-root failures
    // are eligible for the fallback to Rattle.
    let mut root_error = false;
    let mut other_error = false;
    let mut rendered = String::new();
    for line in BufReader::new(stdout).lines() {
        let line = line.map_err(|e| format!("cannot read cargo check's output: {e}"))?;
        let Ok(message) = Json::parse(&line) else { continue };
        match message.get("reason").str() {
            Some("build-script-executed") => {
                outputs.entry(message.get("package_id").text().to_string()).or_insert_with(|| read_output(&message));
            }
            Some("compiler-artifact") => {
                let is_runtime = message.get("target").get("kind").array().iter().any(|kind| {
                    matches!(kind.str(), Some("bin" | "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro"))
                });
                if is_runtime {
                    let pkg_id = message.get("package_id").text().to_string();
                    let entry = artifacts.entry(pkg_id).or_default();
                    for feat in message.get("features").strings() {
                        if !entry.contains(&feat) {
                            entry.push(feat);
                        }
                    }
                }
            }
            Some("compiler-message") => {
                let diagnostic = message.get("message");
                let level = diagnostic.get("level").str();
                if matches!(level, Some("error" | "ice" | "failure-note")) {
                    if let Some(text) = diagnostic.get("rendered").str().or_else(|| diagnostic.get("message").str()) {
                        rendered.push_str(text);
                        if !text.ends_with('\n') { rendered.push('\n'); }
                    }
                }
                if matches!(level, Some("error" | "ice")) {
                    if level == Some("error")
                        && message.get("package_id").str() == Some(graph.root.as_str())
                        && message.get("target").get("kind").array().iter().any(|kind|
                            matches!(kind.str(), Some("bin" | "lib" | "rlib" | "dylib" | "cdylib" | "staticlib")))
                    {
                        root_error = true;
                    } else {
                        other_error = true;
                    }
                }
            }
            _ => {}
        }
        if let Some(tell) = early.filter(|_| !root_error && !other_error) {
            if let Some(report) = all_but_root(graph, &outputs, &artifacts) {
                tell(report);
                early = None;
            }
        }
    }
    let status = child.wait().map_err(|e| format!("cargo check failed: {e}"))?;
    let mut errors = errors.join().unwrap_or_default();
    let runs = if tells_runs { runs_in(&errors) } else { Vec::new() };
    if tells_runs {
        errors = without_details(&errors);
    }
    if !status.success() && !(allow_root_error && root_error && !other_error && status.code() == Some(101)) {
        let install = format!("rustup target add {}", platform.triple);
        let hint = if cross && has_scripts && !rendered.contains(&install)
            && !errors.contains(&install) && !has_rustc_target(platform.triple)
        {
            format!("The Rust target is missing. Install it with `{install}`.\n")
        } else {
            cross_cc_hint(&format!("{rendered}{errors}"), host_triple.as_deref(), platform.triple)
        };
        return Err(format!(
            "Cargo could not prepare this package for Rattle.\n{hint}{rendered}{errors}"
        ));
    }
    Ok(Report { outputs, artifacts, runs })
}

/// Cargo's own words, without what `-vv` adds to them.
fn without_details(told: &str) -> String {
    let is_detail = |line: &&str| ["     Running `", "       Dirty ", "       Fresh ", "["].iter().any(|start| line.starts_with(start));
    told.lines().filter(|line| !is_detail(line)).flat_map(|line| [line, "\n"]).collect()
}

impl Report {
    fn tells_the_same(&self, other: &Self) -> bool {
        let sorted = |report: &Self| {
            let mut report = report.clone();
            report.artifacts.values_mut().for_each(|features| features.sort());
            report.json()
        };
        sorted(self) == sorted(other)
    }

    fn json(&self) -> String {
        let list = |items: &[String]| format!("[{}]", items.iter().map(|item| quoted(item)).collect::<Vec<_>>().join(","));
        // In order, for a digest of this.
        let outputs = self.outputs.iter().collect::<BTreeMap<_, _>>().into_iter().map(|(package, output)| {
            let env: Vec<String> = output.env.iter().map(|(name, value)| format!("[{},{}]", quoted(name), quoted(value))).collect();
            format!(
                "{{\"package_id\":{},\"cfgs\":{},\"env\":[{}],\"out_dir\":{},\"linked_libs\":{},\"linked_paths\":{}}}",
                quoted(package),
                list(&output.cfgs),
                env.join(","),
                output.out_dir.as_ref().map_or("null".into(), |dir| quoted(&dir.to_string_lossy())),
                list(&output.linked_libs),
                list(&output.linked_paths)
            )
        });
        let artifacts = self.artifacts.iter().collect::<BTreeMap<_, _>>().into_iter().map(|(package, features)| format!("{{\"package_id\":{},\"features\":{}}}", quoted(package), list(features)));
        format!("{{\"outputs\":[{}],\"artifacts\":[{}]}}", outputs.collect::<Vec<_>>().join(","), artifacts.collect::<Vec<_>>().join(","))
    }

    fn read(json: &Json) -> Self {
        let id = |item: &Json| item.get("package_id").text().to_owned();
        Self {
            outputs: json.get("outputs").array().iter().map(|item| (id(item), read_output(item))).collect(),
            artifacts: json.get("artifacts").array().iter().map(|item| (id(item), item.get("features").strings())).collect(),
            runs: Vec::new(),
        }
    }
}

fn read_output(message: &Json) -> Output {
    let env = message
        .get("env")
        .array()
        .iter()
        .filter_map(|pair| match pair.array() {
            [name, value] => Some((name.text().to_string(), value.text().to_string())),
            _ => None,
        })
        .collect();
    Output {
        cfgs: message.get("cfgs").strings(),
        env,
        out_dir: message.get("out_dir").str().map(PathBuf::from),
        linked_libs: message.get("linked_libs").strings(),
        linked_paths: message.get("linked_paths").strings(),
    }
}

/// A build script's `cargo:rustc-cfg` as the fork's `--cfg` takes it, or as a feature when it
/// sets `feature`: `(name, value)`.
pub fn split_cfg(cfg: &str) -> Result<(String, Option<String>), String> {
    let malformed = || format!("a build script printed a cfg the fork cannot take: `{cfg}`");
    match cfg.split_once('=') {
        Some((name, quoted)) => {
            let value = quoted.trim().strip_prefix('"').and_then(|it| it.strip_suffix('"')).ok_or_else(malformed)?;
            if value.contains('"') || value.contains('\\') {
                return Err(malformed());
            }
            Ok((name.trim().to_string(), Some(value.to_string())))
        }
        None => Ok((cfg.trim().to_string(), None)),
    }
}

#[cfg(test)]
mod tests {
    use super::{cross_cc_hint, printed, read_output, split_cfg};
    use crate::cargo::json::Json;

    #[test]
    fn what_a_script_printed_is_found_wherever_cargo_keeps_it() {
        let dir = std::env::temp_dir().join(format!("danger-printed-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("new/run")).unwrap();
        std::fs::create_dir_all(dir.join("old")).unwrap();
        for (run, file) in [("new", "run/stdout"), ("old", "output")] {
            assert_eq!(printed(&dir.join(run)), None);
            std::fs::write(dir.join(run).join(file), "").unwrap();
            assert_eq!(printed(&dir.join(run)), Some(dir.join(run).join(file)));
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn hints_the_missing_cross_c_toolchain_only_on_cross_failures() {
        let failure = r#"cargo:warning=Compiler family detection failed due to error: ToolNotFound: failed to find tool "x86_64-linux-gnu-gcc": No such file or directory"#;
        let linux_host = "aarch64-unknown-linux-gnu";
        let hint = cross_cc_hint(failure, Some(linux_host), "x86_64-unknown-linux-gnu");
        assert!(hint.contains("cross C toolchain"), "got: {hint}");
        assert!(hint.contains("--target aarch64`"), "got: {hint}");
        assert!(!hint.contains("--target aarch64-unknown-linux-gnu"), "got: {hint}");

        let riscv_hint = cross_cc_hint(failure, Some("riscv64gc-unknown-linux-gnu"), "x86_64-unknown-linux-gnu");
        assert!(riscv_hint.contains("--target riscv64`"), "got: {riscv_hint}");

        // On macOS targeting Linux (e.g. --backend llvm), never suggest --target <triple>.
        let mac_host = "aarch64-apple-darwin";
        for target in ["aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu"] {
            let mac_hint = cross_cc_hint(failure, Some(mac_host), target);
            assert!(mac_hint.contains("--backend rattle-o3"), "got: {mac_hint}");
            assert!(mac_hint.contains("--backend rustc"), "got: {mac_hint}");
            assert!(mac_hint.contains("DANGER_BUILD_HOST"), "got: {mac_hint}");
            assert!(!mac_hint.contains("--target"), "got: {mac_hint}");
        }

        // A native build (or a non-cross failure) gets no hint.
        assert_eq!(cross_cc_hint(failure, Some(linux_host), linux_host), "");
        assert_eq!(cross_cc_hint(failure, Some(mac_host), mac_host), "");
        assert_eq!(
            cross_cc_hint(failure, None, "x86_64-unknown-linux-gnu"),
            "The dependency crate compiled C for the cross target `x86_64-unknown-linux-gnu` and no cross C toolchain is in the PATH. Install the target's cross C toolchain.\n"
        );
        assert_eq!(cross_cc_hint("another script failed", Some(linux_host), "x86_64-unknown-linux-gnu"), "");
    }

    #[test]
    fn reads_a_build_script_report() {
        let message = Json::parse(
            r#"{"reason":"build-script-executed","package_id":"p","linked_libs":["z"],"linked_paths":[],"cfgs":["fast","level=\"3\""],"env":[["A","1"]],"out_dir":"/o"}"#,
        )
        .unwrap();
        let output = read_output(&message);
        assert_eq!(output.cfgs, vec!["fast", "level=\"3\""]);
        assert_eq!(output.env, vec![("A".to_string(), "1".to_string())]);
        assert_eq!(output.linked_libs, vec!["z"]);
        assert_eq!(split_cfg("level=\"3\"").unwrap(), ("level".to_string(), Some("3".to_string())));
        assert_eq!(split_cfg("fast").unwrap(), ("fast".to_string(), None));
        assert!(split_cfg("level=3").is_err());
    }

    #[test]
    fn remembered_caches_warm_builds_and_renews_env_changed_local_scripts() {
        use super::super::metadata::{Graph, Selection, TargetPlatform};
        use super::remembered;
        use crate::backend::Target;

        struct Cleanup {
            root: std::path::PathBuf,
        }
        impl Drop for Cleanup {
            fn drop(&mut self) {
                std::env::remove_var("DANGER_TEST_REMEMBERED_REV");
                std::env::remove_var("DANGER_TEST_REMEMBERED_LOG");
                let _ = std::fs::remove_dir_all(&self.root);
            }
        }

        let root = std::env::temp_dir().join(format!("danger-scripts-remembered-{}", std::process::id()));
        let _cleanup = Cleanup { root: root.clone() };
        let pkg = root.join("app");
        let work = root.join("work");
        let log = root.join("runs.log");
        std::fs::create_dir_all(pkg.join("src")).unwrap();
        std::fs::create_dir_all(&work).unwrap();
        std::fs::write(
            pkg.join("Cargo.toml"),
            "[workspace]\n[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        std::fs::write(pkg.join("src/main.rs"), "fn main() {}\n").unwrap();
        std::fs::write(
            pkg.join("build.rs"),
            "use std::io::Write;\n\
             fn main() {\n\
                 println!(\"cargo:rerun-if-env-changed=DANGER_TEST_REMEMBERED_REV\");\n\
                 let rev = std::env::var(\"DANGER_TEST_REMEMBERED_REV\").unwrap_or_else(|_| \"unset\".into());\n\
                 println!(\"cargo:rustc-env=TEST_REV={rev}\");\n\
                 if let Ok(path) = std::env::var(\"DANGER_TEST_REMEMBERED_LOG\") {\n\
                     let mut f = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();\n\
                     writeln!(f, \"{rev}\").unwrap();\n\
                 }\n\
             }\n",
        )
        .unwrap();

        let manifest = pkg.join("Cargo.toml").canonicalize().unwrap();
        let selection = Selection { offline: true, ..Selection::default() };
        let target = if cfg!(target_arch = "aarch64") { Target::Aarch64 } else { Target::X86_64 };
        let platform = TargetPlatform::for_build(target, true);
        let graph = Graph::load(&manifest, &work, &selection, platform).unwrap();
        let read_log = || -> Vec<String> {
            std::fs::read_to_string(&log)
                .unwrap_or_default()
                .lines()
                .map(str::to_owned)
                .collect()
        };
        let env_rev = |report: &super::Report| -> Option<String> {
            report
                .outputs
                .get(&graph.root)?
                .env
                .iter()
                .find(|(k, _)| k == "TEST_REV")
                .map(|(_, v)| v.clone())
        };

        std::env::set_var("DANGER_TEST_REMEMBERED_LOG", &log);
        std::env::set_var("DANGER_TEST_REMEMBERED_REV", "rev-one");
        let (first, kept) = remembered(&graph, &work, &selection, Some("app"), false, false, None).unwrap();
        assert_eq!(env_rev(&first).as_deref(), Some("rev-one"));
        assert!(kept.as_ref().is_some_and(|(path, _)| path.is_file()));
        assert_eq!(read_log(), vec!["rev-one"]);

        std::fs::write(pkg.join("src/main.rs"), "compile_error!(\"cargo check must not run\");\n").unwrap();

        let (warm, _) = remembered(&graph, &work, &selection, Some("app"), false, false, None).unwrap();
        assert_eq!(env_rev(&warm).as_deref(), Some("rev-one"));
        assert_eq!(read_log(), vec!["rev-one"]);

        std::env::set_var("DANGER_TEST_REMEMBERED_REV", "rev-two");
        let (renewed, _) = remembered(&graph, &work, &selection, Some("app"), false, false, None).unwrap();
        assert_eq!(env_rev(&renewed).as_deref(), Some("rev-two"));
        assert_eq!(read_log(), vec!["rev-one", "rev-two"]);

        let (warm_after, _) = remembered(&graph, &work, &selection, Some("app"), false, false, None).unwrap();
        assert_eq!(env_rev(&warm_after).as_deref(), Some("rev-two"));
        assert_eq!(read_log(), vec!["rev-one", "rev-two"]);
    }
}
