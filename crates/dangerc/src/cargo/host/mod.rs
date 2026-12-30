//! Procedural macros, run on the host by rustc's own code generation. Each procedural macro crate
//! is compiled by rustc as an ordinary library, its `#[proc_macro*]` attributes taken off, against
//! a `proc_macro` that is proc-macro2's pure-Rust implementation, and linked into an expander: a
//! program that reads requests on its standard input and answers each with the macro's output as
//! text. The expander needs no unstable interface of rustc's: the token stream crosses the pipe
//! as source text, and the fork reads the output as it reads any source.
//!
//! Text has no hygiene, so the expander keeps it another way. proc-macro2's own spans are patched
//! so that `Span::mixed_site()` is a span of its own that `resolved_at` and `located_at` carry. When
//! the expander writes the output, each identifier with that span that could name a local variable
//! gets a name no source can have, the same within one expansion. rustc resolves such a local at
//! the macro's definition site, where nothing of the caller's is visible, and a fresh name does
//! the same. A case where a fresh name can't keep the meaning is refused.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use super::metadata::{Graph, Package};
use super::scripts::Output;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MacroKind {
    Derive,
    Attribute,
    Bang,
}

impl MacroKind {
    pub fn word(self) -> &'static str {
        match self {
            MacroKind::Derive => "derive",
            MacroKind::Attribute => "attribute",
            MacroKind::Bang => "bang",
        }
    }

    pub fn of_word(word: &str) -> Option<Self> {
        [Self::Derive, Self::Attribute, Self::Bang].into_iter().find(|kind| kind.word() == word)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroDef {
    pub kind: MacroKind,
    pub name: String,
    pub function: String,
    /// A derive's helper attributes.
    pub helpers: Vec<String>,
}


mod instrument;
mod templates;
#[cfg(test)]
mod tests;

pub use self::instrument::parse_exports_tsv;
#[cfg(test)]
use self::instrument::instrument_proc_macro_attrs;
pub use self::templates::patch_proc_macro2;

use self::instrument::instrument_package_sources;
use self::templates::{EXPANDER, HYGIENE_PATCH, PROBE, SHIM};

/// A procedural macro crate, ready to expand.
#[derive(Clone)]
pub struct MacroCrate {
    pub definitions: Vec<MacroDef>,
    pub expander: PathBuf,
}

/// A running expander.
pub struct Expander {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Expander {
    pub fn start(program: &Path) -> Result<Expander, String> {
        let mut child = Command::new(program)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("cannot start the expander {}: {e}", program.display()))?;
        let input = child.stdin.take().ok_or("the expander has no standard input")?;
        let output = BufReader::new(child.stdout.take().ok_or("the expander has no standard output")?);
        Ok(Expander { child, input, output })
    }

    pub fn set_env(&mut self, key: &str, value: &str) -> Result<(), String> {
        let broken = |e: std::io::Error| format!("the expander stopped: {e}");
        write!(self.input, "env {} {}\n{key}{value}", key.len(), value.len()).map_err(broken)?;
        self.input.flush().map_err(broken)
    }

    /// The macro's output, or why it gave none. A request's text crosses as `KIND NAME
    /// EXPANSION ATTRIBUTE-BYTES ITEM-BYTES`, a newline and the two texts; the answer as `ok
    /// BYTES` or `error BYTES`, a newline and the text. `expansion` numbers the call within its
    /// crate, and makes the names that hygiene gives unique.
    pub fn expand(&mut self, kind: MacroKind, name: &str, expansion: usize, attribute: &str, item: &str) -> Result<Result<String, String>, String> {
        let broken = |e: std::io::Error| format!("the expander stopped: {e}");
        write!(self.input, "{} {name} {expansion} {} {}\n{attribute}{item}", kind.word(), attribute.len(), item.len()).map_err(broken)?;
        self.input.flush().map_err(broken)?;
        let mut header = String::new();
        if self.output.read_line(&mut header).map_err(broken)? == 0 {
            return Err("the expander stopped".to_string());
        }
        let (status, length) = header.trim_end().split_once(' ').ok_or("the expander answered with no length")?;
        let length: usize = length.parse().map_err(|_| "the expander answered with no length".to_string())?;
        let mut text = vec![0; length];
        self.output.read_exact(&mut text).map_err(broken)?;
        let text = String::from_utf8(text).map_err(|_| "the expander answered with text that is not UTF-8".to_string())?;
        Ok(if status == "ok" { Ok(text) } else { Err(text) })
    }
}

impl Drop for Expander {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// A short, stable name for what a host library is built from.
pub fn digest(parts: &[&str]) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for part in parts {
        for byte in part.bytes().chain([0]) {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    }
    format!("{hash:016x}")
}

pub fn package_env(package: &Package, crate_name: &str, dir: &Path) -> Vec<(String, String)> {
    let mut numbers = package.version.splitn(3, '.');
    let major = numbers.next().unwrap_or("0").to_string();
    let minor = numbers.next().unwrap_or("0").to_string();
    let rest = numbers.next().unwrap_or("0");
    let (patch, pre) = match rest.split_once('-') {
        Some((patch, pre)) => (patch.to_string(), pre.split('+').next().unwrap_or("").to_string()),
        None => (rest.split('+').next().unwrap_or("0").to_string(), String::new()),
    };
    vec![
        ("CARGO_PKG_NAME".to_string(), package.name.clone()),
        ("CARGO_PKG_VERSION".to_string(), package.version.clone()),
        ("CARGO_PKG_VERSION_MAJOR".to_string(), major),
        ("CARGO_PKG_VERSION_MINOR".to_string(), minor),
        ("CARGO_PKG_VERSION_PATCH".to_string(), patch),
        ("CARGO_PKG_VERSION_PRE".to_string(), pre),
        ("CARGO_PKG_AUTHORS".to_string(), package.authors.join(":")),
        ("CARGO_PKG_DESCRIPTION".to_string(), package.description.clone()),
        ("CARGO_PKG_HOMEPAGE".to_string(), package.homepage.clone()),
        ("CARGO_PKG_REPOSITORY".to_string(), package.repository.clone()),
        ("CARGO_PKG_LICENSE".to_string(), package.license.clone()),
        ("CARGO_PKG_RUST_VERSION".to_string(), package.rust_version.clone()),
        ("CARGO_CRATE_NAME".to_string(), crate_name.to_string()),
        ("CARGO_MANIFEST_DIR".to_string(), dir.display().to_string()),
    ]
}

/// Copies a package's folder, leaving out what no build reads.
pub fn copy_package(from: &Path, to: &Path) -> Result<(), String> {
    std::fs::create_dir_all(to).map_err(|e| format!("cannot create {}: {e}", to.display()))?;
    let entries = std::fs::read_dir(from).map_err(|e| format!("cannot read {}: {e}", from.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", from.display()))?;
        let name = entry.file_name();
        let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
        if kind.is_symlink() || matches!(name.to_str(), Some("target" | ".git" | ".env" | "node_modules")) {
            continue;
        }
        let path = entry.path();
        let destination = to.join(&name);
        if kind.is_dir() && !path.join("CACHEDIR.TAG").is_file() {
            copy_package(&path, &destination)?;
        } else if path.is_file() {
            std::fs::copy(entry.path(), &destination).map_err(|e| format!("cannot copy {}: {e}", entry.path().display()))?;
        }
    }
    Ok(())
}

/// Compiles host libraries with rustc, as Cargo would for a procedural macro's dependencies.
struct HostBuild<'a> {
    graph: &'a Graph,
    scripts: &'a HashMap<String, Output>,
    rustc: String,
    rustc_version: String,
    deps: PathBuf,
    sources: PathBuf,
    built: HashMap<String, PathBuf>,
    native_built: HashMap<String, PathBuf>,
    definitions: HashMap<String, Vec<MacroDef>>,
    shim: Option<PathBuf>,
    probe: Option<PathBuf>,
    proc_macro2: Option<String>,
    native: BTreeSet<(String, String)>,
}

fn pm2_patch_version(version: &str) -> Option<(u32, u32, u32)> {
    let mut parts = version.split('.');
    let major = parts.next()?.parse().ok()?;
    let minor = parts.next()?.parse().ok()?;
    let patch = parts.next()?.split(['-', '+']).next()?.parse().ok()?;
    Some((major, minor, patch))
}

impl HostBuild<'_> {
    fn rustc(&self) -> Command {
        let mut command = Command::new(&self.rustc);
        command.args(["--cap-lints", "allow", "-C", "opt-level=1", "-C", "debuginfo=0", "-L"]);
        command.arg(format!("dependency={}", self.deps.display()));
        command
    }

    fn run(mut command: Command, what: &str) -> Result<(), String> {
        let output = command.output().map_err(|e| format!("cannot run rustc for {what}: {e}"))?;
        if !output.status.success() {
            return Err(format!("rustc could not compile {what} for the host:\n{}", String::from_utf8_lossy(&output.stderr)));
        }
        Ok(())
    }

    fn is_path_package(id: &str) -> bool {
        id.starts_with("path+")
    }

    fn compile_probe(&mut self) -> Result<PathBuf, String> {
        if let Some(path) = &self.probe {
            return Ok(path.clone());
        }
        let hash = digest(&[&self.rustc_version, PROBE]);
        let source = self.sources.join(format!("danger_pm_probe-{hash}.rs"));
        let probe = self.deps.join(format!(
            "{}danger_pm_probe-{hash}{}",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_SUFFIX
        ));
        if !probe.exists() {
            std::fs::write(&source, PROBE).map_err(|e| format!("cannot write {}: {e}", source.display()))?;
            let mut command = self.rustc();
            command.args(["--crate-type", "proc-macro", "--crate-name", "danger_pm_probe", "--edition", "2021"]);
            command.arg("-C").arg(format!("metadata={hash}")).arg("-C").arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            command.arg(&source);
            Self::run(command, "Danger's proc-macro export probe")?;
        }
        self.probe = Some(probe.clone());
        Ok(probe)
    }

    /// Runs a dependency's `build.rs` for the host when Cargo's check skipped it
    /// (for example when workspace-wide feature unification enables a dep like
    /// `bitflags/serde -> serde_core` that the selected member doesn't build).
    fn run_host_build_script(
        &self,
        package: &Package,
        build_rs: &Path,
        features: &[String],
    ) -> Result<Output, String> {
        let out_dir = self.deps.join(format!("build-{}-{}-out", package.name, package.version));
        std::fs::create_dir_all(&out_dir)
            .map_err(|e| format!("cannot create {}: {e}", out_dir.display()))?;
        let bin = self.deps.join(format!("build-{}-{}", package.name, package.version));
        if !bin.exists() {
            let mut compile = self.rustc();
            compile
                .args(["--crate-type", "bin", "--edition", "2021", "-o"])
                .arg(&bin)
                .arg(build_rs);
            Self::run(compile, &format!("{} build script", package.name))?;
        }
        let host_triple = self
            .rustc_version
            .lines()
            .find_map(|line| line.strip_prefix("host: ").map(|s| s.trim().to_string()))
            .unwrap_or_default();
        let mut run = Command::new(&bin);
        run.current_dir(&package.dir)
            .env("OUT_DIR", &out_dir)
            .env("RUSTC", &self.rustc)
            .env("HOST", &host_triple)
            .env("TARGET", &host_triple)
            .env("OPT_LEVEL", "0")
            .env("DEBUG", "true")
            .env("PROFILE", "debug")
            .envs(package_env(package, &package.name.replace('-', "_"), &package.dir));
        for feat in features {
            let key = format!("CARGO_FEATURE_{}", feat.to_ascii_uppercase().replace('-', "_"));
            run.env(key, "1");
        }
        let stdout = run
            .output()
            .map_err(|e| format!("cannot run build script for {}: {e}", package.name))?;
        if !stdout.status.success() {
            return Err(format!(
                "build script for {} failed: {}",
                package.name,
                String::from_utf8_lossy(&stdout.stderr)
            ));
        }
        let mut output = Output {
            out_dir: Some(out_dir),
            ..Output::default()
        };
        for line in String::from_utf8_lossy(&stdout.stdout).lines() {
            let rest = line
                .strip_prefix("cargo::")
                .or_else(|| line.strip_prefix("cargo:"));
            if let Some(cfg) = rest.and_then(|s| s.strip_prefix("rustc-cfg=")) {
                output.cfgs.push(cfg.to_string());
            } else if let Some(env_pair) = rest.and_then(|s| s.strip_prefix("rustc-env=")) {
                if let Some((k, v)) = env_pair.split_once('=') {
                    output.env.push((k.to_string(), v.to_string()));
                }
            }
        }
        Ok(output)
    }

    /// Compiles one package's library, its dependencies already compiled, and returns its rlib.
    fn library(&mut self, id: &str, macro_crates: &HashSet<String>) -> Result<PathBuf, String> {
        if let Some(path) = self.built.get(id) {
            return Ok(path.clone());
        }
        let package = self.graph.package(id)?.clone();
        let lib = package.lib.clone().ok_or_else(|| format!("{} has no library", package.name))?;
        let is_proc_macro2 = self.proc_macro2.as_deref() == Some(id);
        let is_macro_crate = macro_crates.contains(id);
        let mut features: Vec<String> = self.graph.node(id).features;
        if is_proc_macro2 {
            features.retain(|feature| feature != "proc-macro" && feature != "nightly");
        }
        let mut output = self.scripts.get(id).cloned().unwrap_or_default();
        if package.build_script.is_some() && output.out_dir.is_none() {
            let build_rs = package.dir.join("build.rs");
            if build_rs.is_file() {
                if let Ok(ran) = self.run_host_build_script(&package, &build_rs, &features) {
                    output = ran;
                }
            }
        }
        let cfgs = if is_proc_macro2 { vec!["span_locations".to_string()] } else { output.cfgs.clone() };
        let uses_shim = is_macro_crate || (!is_proc_macro2 && self.shim.is_some());
        let mut externs = Vec::new();
        for dep in self.graph.normal_deps(id) {
            let rlib = if macro_crates.contains(&dep.package) {
                self.native(&dep.package, macro_crates)?
            } else {
                self.built.get(&dep.package).cloned().ok_or_else(|| format!("{} is compiled before its dependency {}", package.name, dep.package))?
            };
            externs.push((dep.extern_name, rlib));
        }
        if uses_shim {
            externs.push(("proc_macro".to_string(), self.shim.clone().ok_or("no proc-macro2 is compiled to stand in for proc_macro")?));
        }
        let probe = if is_macro_crate { Some(self.compile_probe()?) } else { None };
        let mut key = vec![id.to_string(), lib.edition.clone(), self.rustc_version.clone(), HYGIENE_PATCH.iter().map(|(_, patched)| *patched).collect::<String>()];
        if let Some(probe_path) = &probe {
            key.push(PROBE.to_string());
            key.push(probe_path.display().to_string());
        }
        key.extend(features.iter().cloned());
        key.extend(cfgs.iter().cloned());
        key.extend(externs.iter().map(|(name, path)| format!("{name}={}", path.display())));
        let hash = digest(&key.iter().map(String::as_str).collect::<Vec<_>>());
        let rlib = self.deps.join(format!("lib{}-{hash}.rlib", lib.crate_name));
        let exports_path = self.deps.join(format!("lib{}-{hash}.exports", lib.crate_name));
        let needs_build = !rlib.exists() || (is_macro_crate && !exports_path.exists()) || Self::is_path_package(id);
        if needs_build {
            let root = if is_macro_crate {
                let copy = self.sources.join(format!("{}-{}-{hash}", package.name, package.version));
                if copy.exists() {
                    let _ = std::fs::remove_dir_all(&copy);
                }
                copy_package(&package.dir, &copy)?;
                let relative = lib.root.strip_prefix(&package.dir).map_err(|_| format!("{}'s root is outside its folder", package.name))?;
                let copy_root = copy.join(relative);
                instrument_package_sources(&copy, &copy_root, true)?;
                copy_root
            } else if is_proc_macro2 {
                let copy = self.sources.join(format!("{}-{}", package.name, package.version));
                copy_package(&package.dir, &copy)?;
                let fallback = copy.join("src").join("fallback.rs");
                let text = std::fs::read_to_string(&fallback).map_err(|e| format!("cannot read {}: {e}", fallback.display()))?;
                std::fs::write(&fallback, patch_proc_macro2(&text, &package.version)?).map_err(|e| format!("cannot write {}: {e}", fallback.display()))?;
                let relative = lib.root.strip_prefix(&package.dir).map_err(|_| format!("{}'s root is outside its folder", package.name))?;
                copy.join(relative)
            } else {
                lib.root.clone()
            };
            let mut command = self.rustc();
            command.args(["--crate-type", "rlib", "--crate-name", &lib.crate_name, "--edition", &lib.edition]);
            command.arg("-C").arg(format!("metadata={hash}")).arg("-C").arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            for feature in &features {
                command.arg("--cfg").arg(format!("feature=\"{feature}\""));
            }
            for cfg in &cfgs {
                command.arg("--cfg").arg(cfg);
            }
            for (name, path) in &externs {
                command.arg("--extern").arg(format!("{name}={}", path.display()));
            }
            let exports_tmp = is_macro_crate.then(|| self.deps.join(format!("lib{}-{hash}.exports.tmp.{}", lib.crate_name, std::process::id())));
            if let (Some(probe_path), Some(tmp)) = (&probe, &exports_tmp) {
                std::fs::write(tmp, "").map_err(|e| format!("cannot create {}: {e}", tmp.display()))?;
                command.arg("--extern").arg(format!("__danger_pm={}", probe_path.display()));
                command.env("DANGER_PM_EXPORTS", tmp);
            }
            command.envs(package_env(&package, &lib.crate_name, &package.dir));
            if let Some(out_dir) = &output.out_dir {
                command.env("OUT_DIR", out_dir);
            }
            command.envs(output.env.iter().cloned());
            command.arg(&root);
            let result = Self::run(command, &package.name);
            if let Some(tmp) = exports_tmp {
                match result {
                    Ok(()) => std::fs::rename(&tmp, &exports_path)
                        .map_err(|e| format!("cannot save {}: {e}", exports_path.display()))?,
                    Err(err) => {
                        let _ = std::fs::remove_file(&tmp);
                        return Err(err);
                    }
                }
            } else {
                result?;
            }
        }
        if is_macro_crate {
            let text = std::fs::read_to_string(&exports_path)
                .map_err(|e| format!("cannot read {}: {e}", exports_path.display()))?;
            let found = parse_exports_tsv(&text)?;
            self.definitions.insert(id.to_string(), found);
        }
        for library in &output.linked_libs {
            self.native.insert(("-l".to_string(), library.clone()));
        }
        for path in &output.linked_paths {
            self.native.insert(("-L".to_string(), path.clone()));
        }
        self.built.insert(id.to_string(), rlib.clone());
        Ok(rlib)
    }

    /// Whether a package reaches a procedural macro crate or proc-macro2, so the shim's build of it
    /// differs from rustc's own.
    fn reaches_macros(&self, id: &str, macro_crates: &HashSet<String>) -> bool {
        self.graph
            .closure(id)
            .iter()
            .any(|(found, _)| macro_crates.contains(found) || self.proc_macro2.as_deref() == Some(found.as_str()))
    }

    /// Compiles a package as rustc itself would, against the toolchain's `proc_macro`, and returns
    /// its rlib, or for a procedural macro crate its dylib. A host library that derives with a
    /// macro crate needs the real macro, which the instrumented rlib no longer exports.
    fn native(&mut self, id: &str, macro_crates: &HashSet<String>) -> Result<PathBuf, String> {
        if let Some(path) = self.native_built.get(id) {
            return Ok(path.clone());
        }
        if !self.reaches_macros(id, macro_crates) {
            return self.library(id, macro_crates);
        }
        let package = self.graph.package(id)?.clone();
        let lib = package.lib.clone().ok_or_else(|| format!("{} has no library", package.name))?;
        let features: Vec<String> = self.graph.node(id).features;
        let output = self.scripts.get(id).cloned().unwrap_or_default();
        let mut externs = Vec::new();
        for dep in self.graph.normal_deps(id) {
            let path = self.native(&dep.package, macro_crates)?;
            externs.push((dep.extern_name, path));
        }
        let kind = if lib.is_proc_macro { "proc-macro" } else { "rlib" };
        let mut key = vec!["native".to_string(), id.to_string(), kind.to_string(), lib.edition.clone(), self.rustc_version.clone()];
        key.extend(features.iter().cloned());
        key.extend(output.cfgs.iter().cloned());
        key.extend(externs.iter().map(|(name, path)| format!("{name}={}", path.display())));
        let hash = digest(&key.iter().map(String::as_str).collect::<Vec<_>>());
        let path = if lib.is_proc_macro {
            self.deps.join(format!("{}{}-{hash}{}", std::env::consts::DLL_PREFIX, lib.crate_name, std::env::consts::DLL_SUFFIX))
        } else {
            self.deps.join(format!("lib{}-{hash}.rlib", lib.crate_name))
        };
        if !path.exists() || Self::is_path_package(id) {
            let mut command = self.rustc();
            command.args(["--crate-type", kind, "--crate-name", &lib.crate_name, "--edition", &lib.edition]);
            command.arg("-C").arg(format!("metadata={hash}")).arg("-C").arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            if lib.is_proc_macro {
                command.args(["--extern", "proc_macro"]);
            }
            for feature in &features {
                command.arg("--cfg").arg(format!("feature=\"{feature}\""));
            }
            for cfg in &output.cfgs {
                command.arg("--cfg").arg(cfg);
            }
            for (name, extern_path) in &externs {
                command.arg("--extern").arg(format!("{name}={}", extern_path.display()));
            }
            command.envs(package_env(&package, &lib.crate_name, &package.dir));
            if let Some(out_dir) = &output.out_dir {
                command.env("OUT_DIR", out_dir);
            }
            command.envs(output.env.iter().cloned());
            command.arg(&lib.root);
            Self::run(command, &format!("{} as rustc's own {kind}", package.name))?;
        }
        self.native_built.insert(id.to_string(), path.clone());
        Ok(path)
    }

    fn compile_shim(&mut self) -> Result<(), String> {
        let proc_macro2 = self.proc_macro2.clone().ok_or("no proc-macro2 in the lock to stand in for proc_macro")?;
        let rlib = self.built.get(&proc_macro2).cloned().ok_or("proc-macro2 is not compiled")?;
        let version = self.graph.package(&proc_macro2).map(|p| p.version.as_str()).unwrap_or("");
        let parsed = pm2_patch_version(version);
        let mut shim_cfgs = Vec::new();
        if parsed.is_some_and(|v| v >= (1, 0, 72)) {
            shim_cfgs.push("pm2_byte_range");
        }
        if parsed.is_some_and(|v| v >= (1, 0, 79)) {
            shim_cfgs.push("pm2_c_string");
        }
        if parsed.is_some_and(|v| v >= (1, 0, 95)) {
            shim_cfgs.push("pm2_file");
        }
        let cfgs_key = shim_cfgs.join(",");
        let hash = digest(&[&rlib.display().to_string(), &self.rustc_version, &cfgs_key, SHIM]);
        let source = self.sources.join(format!("danger_proc_macro-{hash}.rs"));
        let shim = self.deps.join(format!("libdanger_proc_macro-{hash}.rlib"));
        if !shim.exists() {
            std::fs::write(&source, SHIM).map_err(|e| format!("cannot write {}: {e}", source.display()))?;
            let mut command = self.rustc();
            command.args(["--crate-type", "rlib", "--crate-name", "danger_proc_macro", "--edition", "2021"]);
            command.arg("-C").arg(format!("metadata={hash}")).arg("-C").arg(format!("extra-filename=-{hash}"));
            command.arg("--out-dir").arg(&self.deps);
            for cfg in &shim_cfgs {
                command.arg("--cfg").arg(cfg);
            }
            command.arg("--extern").arg(format!("proc_macro2={}", rlib.display()));
            command.arg(&source);
            Self::run(command, "Danger's proc_macro")?;
        }
        self.shim = Some(shim);
        Ok(())
    }

    fn expander(&self, id: &str, definitions: &[MacroDef], rlib: &Path) -> Result<PathBuf, String> {
        let package = self.graph.package(id)?;
        let crate_name = package.lib.as_ref().map(|lib| lib.crate_name.clone()).unwrap_or_default();
        let arms: String = definitions
            .iter()
            .map(|definition| {
                let arguments = if definition.kind == MacroKind::Attribute { "attribute, item" } else { "item" };
                format!("        ({:?}, {:?}) => Some({crate_name}::{}({arguments})),\n", definition.kind.word(), definition.name, definition.function)
            })
            .collect();
        let source = EXPANDER.replace("{arms}", &arms).replace("{{crate}}", &format!("{} {}", package.name, package.version));
        let native: Vec<String> = self.native.iter().map(|(flag, value)| format!("{flag}{value}")).collect();
        let shim = self.shim.clone().ok_or("no proc-macro2 is compiled to stand in for proc_macro")?;
        let hash = digest(&[&source, &rlib.display().to_string(), &shim.display().to_string(), &native.join(" ")]);
        let program = self.deps.join(format!("expand-{crate_name}-{hash}"));
        if program.exists() && !Self::is_path_package(id) {
            return Ok(program);
        }
        let main = self.sources.join(format!("expand-{crate_name}-{hash}.rs"));
        std::fs::write(&main, source).map_err(|e| format!("cannot write {}: {e}", main.display()))?;
        let mut command = self.rustc();
        command.args(["--crate-type", "bin", "--crate-name", "danger_expand", "--edition", "2021", "-o"]);
        command.arg(&program);
        command.arg("--extern").arg(format!("proc_macro={}", shim.display()));
        command.arg("--extern").arg(format!("{crate_name}={}", rlib.display()));
        for (flag, value) in &self.native {
            command.arg(flag).arg(value);
        }
        command.arg(&main);
        Self::run(command, &format!("the expander of {}", package.name))?;
        Ok(program)
    }
}

fn rustc_version(rustc: &str) -> Result<String, String> {
    let output = Command::new(rustc).arg("-vV").output().map_err(|e| format!("cannot run {rustc}: {e}"))?;
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Builds an expander for each procedural macro crate, in `work/host`.
pub fn build(graph: &Graph, scripts: &HashMap<String, Output>, work: &Path, macro_packages: &[String]) -> Result<HashMap<String, MacroCrate>, String> {
    if macro_packages.is_empty() {
        return Ok(HashMap::new());
    }
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let rustc_version = rustc_version(&rustc)?;
    let deps = work.join("host").join("deps");
    let sources = work.join("host").join("src");
    for dir in [&deps, &sources] {
        std::fs::create_dir_all(dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    }
    let proc_macro2 = graph.packages.values().filter(|package| package.name == "proc-macro2").map(|package| package.id.clone()).max();
    let mut roots: Vec<String> = proc_macro2.iter().cloned().collect();
    roots.extend(macro_packages.iter().cloned());
    let order = graph.in_dependency_order(&roots);
    let mut macro_crates = HashSet::new();
    for id in &order {
        let package = graph.package(id)?;
        if package.lib.as_ref().is_some_and(|lib| lib.is_proc_macro) {
            macro_crates.insert(id.clone());
        }
    }
    let mut host = HostBuild {
        graph,
        scripts,
        rustc,
        rustc_version,
        deps,
        sources,
        built: HashMap::new(),
        native_built: HashMap::new(),
        definitions: HashMap::new(),
        shim: None,
        probe: None,
        proc_macro2,
        native: BTreeSet::new(),
    };
    for id in order {
        host.library(&id, &macro_crates)?;
        if host.proc_macro2.as_deref() == Some(id.as_str()) {
            host.compile_shim()?;
        }
    }
    let mut crates = HashMap::new();
    for id in macro_packages {
        let rlib = host.built.get(id).cloned().ok_or_else(|| format!("{id} was not compiled"))?;
        let found = host.definitions.remove(id).unwrap_or_default();
        let expander = host.expander(id, &found, &rlib)?;
        crates.insert(id.clone(), MacroCrate { definitions: found, expander });
    }
    Ok(crates)
}

