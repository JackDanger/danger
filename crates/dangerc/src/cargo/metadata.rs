//! Read the resolved package graph and source paths from Cargo. Use Cargo's
//! own registry, git and path sources without creating a second vendor tree.
//! Only files needed by the alternate backend are staged for the build host.

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;

use super::json::Json;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetPlatform {
    pub triple: &'static str,
    pub arch: &'static str,
    pub os: &'static str,
    pub vendor: &'static str,
}

impl TargetPlatform {
    pub const X86_64_LINUX: Self = Self {
        triple: "x86_64-unknown-linux-gnu",
        arch: "x86_64",
        os: "linux",
        vendor: "unknown",
    };
    pub const AARCH64_LINUX: Self = Self {
        triple: "aarch64-unknown-linux-gnu",
        arch: "aarch64",
        os: "linux",
        vendor: "unknown",
    };
    pub const AARCH64_MACOS: Self = Self {
        triple: "aarch64-apple-darwin",
        arch: "aarch64",
        os: "macos",
        vendor: "apple",
    };

    pub fn for_build(target: crate::backend::Target, local_host: bool) -> Self {
        match target {
            crate::backend::Target::X86_64 => Self::X86_64_LINUX,
            crate::backend::Target::Aarch64 if local_host && cfg!(target_os = "macos") => {
                Self::AARCH64_MACOS
            }
            crate::backend::Target::Aarch64 => Self::AARCH64_LINUX,
        }
    }
}

#[cfg(test)]
pub fn has_lockfile(manifest: &Path) -> bool {
    let mut dir = manifest.parent();
    while let Some(current) = dir {
        if current.join("Cargo.lock").is_file() {
            return true;
        }
        dir = current.parent();
    }
    false
}

#[derive(Clone, Debug)]
pub struct Target {
    /// As `Cargo.toml` names it.
    pub name: String,
    /// Its crate name, with `-` as `_`.
    pub crate_name: String,
    pub root: PathBuf,
    pub edition: String,
    pub is_proc_macro: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Package {
    pub id: String,
    pub name: String,
    pub version: String,
    pub dir: PathBuf,
    pub lib: Option<Target>,
    pub bins: Vec<Target>,
    pub benches: Vec<Target>,
    pub has_build_script: bool,
    pub authors: Vec<String>,
    pub description: String,
    pub homepage: String,
    pub repository: String,
    pub license: String,
    pub rust_version: String,
}

#[derive(Clone, Debug)]
pub struct Dep {
    /// What the dependent's source calls it: the crate name, or the name `package =` gives it.
    pub extern_name: String,
    pub package: String,
    pub is_normal: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Node {
    pub features: Vec<String>,
    pub deps: Vec<Dep>,
    /// The features that only the package's Rattle port enables, which Cargo never reports.
    pub ported: Vec<String>,
}

pub struct Graph {
    /// Cargo filters dependencies by this target. Use it again for build
    /// scripts and source expansion, even when the host is different.
    pub platform: TargetPlatform,
    pub packages: BTreeMap<String, Package>,
    pub nodes: HashMap<String, Node>,
    pub root: String,
    pub manifest: PathBuf,
    pub workspace_root: PathBuf,
    /// The root package's `[package.metadata.danger] panic`.
    pub(super) panic: Option<super::panic::Setting>,
}

/// What `cargo` is asked to resolve.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Selection {
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub all_features: bool,
    pub locked: bool,
    pub offline: bool,
}

impl Selection {
    pub fn arguments(&self) -> Vec<String> {
        let mut arguments = Vec::new();
        if !self.features.is_empty() {
            arguments.push("--features".to_string());
            arguments.push(self.features.join(","));
        }
        if self.no_default_features {
            arguments.push("--no-default-features".to_string());
        }
        if self.all_features {
            arguments.push("--all-features".to_string());
        }
        if self.locked {
            arguments.push("--locked".to_string());
        }
        if self.offline {
            arguments.push("--offline".to_string());
        }
        arguments
    }
}

fn run(command: &mut Command, what: &str) -> Result<String, String> {
    let output = command
        .output()
        .map_err(|e| format!("cannot run {what}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "{what} failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8(output.stdout).map_err(|_| format!("{what} printed text that is not UTF-8"))
}

/// Read workspace paths without resolving the graph or vendoring dependencies.
fn workspace(manifest: &Path) -> Result<Json, String> {
    let text = run(
        Command::new("cargo")
            .args([
                "metadata",
                "--format-version=1",
                "--no-deps",
                "--offline",
                "--manifest-path",
            ])
            .arg(manifest),
        "cargo metadata",
    )?;
    Json::parse(&text)
}

/// The workspace default when neither target environment override was selected by
/// `project_cache`. Keep Cargo's own config files, even for workspace members.
pub(crate) fn target_directory(manifest: &Path) -> Result<PathBuf, String> {
    let canonical = manifest
        .canonicalize()
        .unwrap_or_else(|_| manifest.to_path_buf());
    let cache = target_dir_cache_slot(&canonical);
    if let Some((ref cache_path, ref fp)) = cache {
        if let Ok(text) = std::fs::read_to_string(cache_path) {
            let mut lines = text.lines();
            if lines.next() == Some(fp.as_str()) {
                if let Some(dir) = lines.next().filter(|d| !d.is_empty()) {
                    return Ok(PathBuf::from(dir));
                }
            }
        }
    }
    let text = run(
        Command::new("cargo")
            .env_remove("CARGO_TARGET_DIR")
            .args([
                "metadata",
                "--format-version=1",
                "--no-deps",
                "--offline",
                "--manifest-path",
            ])
            .arg(manifest),
        "cargo metadata",
    )?;
    let metadata =
        Json::parse(&text).map_err(|e| format!("cannot read cargo metadata's output: {e}"))?;
    let dir = metadata
        .get("target_directory")
        .str()
        .filter(|dir| !dir.is_empty())
        .ok_or_else(|| {
            format!(
                "cargo metadata reported no target_directory for {}",
                manifest.display()
            )
        })?;
    if let Some((cache_path, fp)) = cache {
        if let Some(parent) = cache_path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let tmp = cache_path.with_extension(format!("tmp.{}", std::process::id()));
        if std::fs::write(&tmp, format!("{fp}\n{dir}\n")).is_ok() {
            let _ = std::fs::rename(&tmp, &cache_path);
        }
    }
    Ok(PathBuf::from(dir))
}

fn target_dir_cache_slot(canonical_manifest: &Path) -> Option<(PathBuf, String)> {
    let home = crate::home::Home::find().ok()?;
    let key =
        crate::cli::toolchain::sha256_bytes(canonical_manifest.as_os_str().as_encoded_bytes());
    let cache_path = home
        .work
        .join("target-dir-cache")
        .join(format!("{}.txt", &key[..24]));
    let mut fp = format!("td-v1\n{}\n", canonical_manifest.display());
    if let Ok(val) = std::env::var("CARGO_BUILD_TARGET_DIR") {
        fp.push_str(&format!("env={val}\n"));
    }
    if let Some(dir) = canonical_manifest.parent() {
        for anc in dir.ancestors() {
            for rel in ["Cargo.toml", ".cargo/config.toml", ".cargo/config"] {
                let p = anc.join(rel);
                let st = crate::daemon::FileStamp::of(&p)
                    .map(crate::daemon::FileStamp::encode)
                    .unwrap_or_else(|| "-".into());
                fp.push_str(&format!("{}={st}\n", p.display()));
            }
        }
    }
    for p in cargo_config_files() {
        let st = crate::daemon::FileStamp::of(&p)
            .map(crate::daemon::FileStamp::encode)
            .unwrap_or_else(|| "-".into());
        fp.push_str(&format!("{}={st}\n", p.display()));
    }
    let digest = crate::cli::toolchain::sha256_bytes(fp.as_bytes());
    Some((cache_path, digest))
}

/// Cargo consults the invocation directory even for --manifest-path.
pub(super) fn cargo_config_files() -> Vec<PathBuf> {
    let mut files = Vec::new();
    if let Ok(cwd) = std::env::current_dir() {
        for ancestor in cwd.ancestors() {
            for name in [
                ".cargo/config.toml",
                ".cargo/config",
                "rust-toolchain",
                "rust-toolchain.toml",
            ] {
                files.push(ancestor.join(name));
            }
        }
    }
    let cargo_home = std::env::var_os("CARGO_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            std::env::var_os("HOME")
                .filter(|v| !v.is_empty())
                .map(|h| PathBuf::from(h).join(".cargo"))
        });
    if let Some(home) = cargo_home {
        files.push(home.join("config.toml"));
        files.push(home.join("config"));
    }
    files
}

fn virtual_workspace_error(
    manifest: &Path,
    metadata: &Json,
    packages: &BTreeMap<String, Package>,
) -> String {
    let mut members: Vec<&str> = metadata
        .get("workspace_members")
        .array()
        .iter()
        .filter_map(|id| id.str())
        .filter_map(|id| packages.get(id).map(|p| p.name.as_str()))
        .collect();
    if members.is_empty() {
        members = packages.values().map(|p| p.name.as_str()).collect();
    }
    members.sort_unstable();
    let mut msg = format!("{} is a virtual workspace.", manifest.display());
    if members.is_empty() {
        msg.push_str(" Name the Cargo.toml of the package to build.");
        return msg;
    }
    msg.push_str(" Specify a package with `-p <package>`:\n");
    for name in members {
        msg.push_str(&format!("  -p {name}\n"));
    }
    msg.push_str("Or build the workspace with Cargo:\n  danger build");
    msg
}

pub(super) struct WorkspaceTarget {
    pub name: String,
    pub manifest: PathBuf,
    pub has_bin: bool,
    pub has_lib: bool,
}

pub(super) fn workspace_targets(
    manifest: &Path,
    bin: Option<&str>,
    lib: bool,
) -> Result<Vec<WorkspaceTarget>, String> {
    let metadata = workspace(manifest)?;
    let packages = metadata.get("packages").array();
    let mut default_ids = metadata.get("workspace_default_members").strings();
    if default_ids.is_empty() {
        default_ids = metadata.get("workspace_members").strings();
    }
    let all_ids = metadata.get("workspace_members").strings();
    // `--bin <name>` searches all workspace members when targeting a binary.
    let candidate_ids = if bin.is_some() && !all_ids.is_empty() {
        &all_ids
    } else {
        &default_ids
    };
    let mut targets = Vec::new();
    let mut available = Vec::new();
    for package in packages {
        let id = package.get("id").text();
        if !candidate_ids.is_empty() && !candidate_ids.iter().any(|m| m == id) {
            continue;
        }
        let name = package.get("name").text().to_string();
        let pkg_manifest = PathBuf::from(package.get("manifest_path").text());
        available.push(name.clone());
        let pkg_targets = package.get("targets").array();
        let has_bin = pkg_targets
            .iter()
            .any(|t| t.get("kind").strings().iter().any(|k| k == "bin"));
        let has_lib = pkg_targets.iter().any(|t| {
            t.get("kind").strings().iter().any(|k| {
                matches!(
                    k.as_str(),
                    "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro"
                )
            })
        });
        if let Some(wanted_bin) = bin {
            let matches_bin = pkg_targets.iter().any(|t| {
                t.get("name").text() == wanted_bin
                    && t.get("kind").strings().iter().any(|k| k == "bin")
            });
            if matches_bin {
                targets.push(WorkspaceTarget {
                    name,
                    manifest: pkg_manifest,
                    has_bin,
                    has_lib,
                });
            }
        } else if lib {
            if has_lib {
                targets.push(WorkspaceTarget {
                    name,
                    manifest: pkg_manifest,
                    has_bin,
                    has_lib,
                });
            }
        } else {
            targets.push(WorkspaceTarget {
                name,
                manifest: pkg_manifest,
                has_bin,
                has_lib,
            });
        }
    }
    targets.sort_by(|a, b| a.name.cmp(&b.name));
    if targets.is_empty() {
        available.sort_unstable();
        if let Some(wanted_bin) = bin {
            return Err(format!(
                "no binary target `{wanted_bin}` in workspace {}. Available packages: {}",
                manifest.display(),
                available.join(", ")
            ));
        }
        if lib {
            return Err(format!(
                "no library target in workspace {}. Available packages: {}",
                manifest.display(),
                available.join(", ")
            ));
        }
        return Err(format!(
            "no workspace members found in {}",
            manifest.display()
        ));
    }
    Ok(targets)
}

pub(super) fn is_lib_only(manifest: &Path) -> bool {
    let Ok(canonical) = manifest.canonicalize() else {
        return false;
    };
    let Ok(metadata) = workspace(&canonical) else {
        return false;
    };
    for package in metadata.get("packages").array() {
        let pkg_manifest = Path::new(package.get("manifest_path").text());
        let matches =
            pkg_manifest == canonical || pkg_manifest.canonicalize().is_ok_and(|p| p == canonical);
        if !matches {
            continue;
        }
        let targets = package.get("targets").array();
        let has_bin = targets
            .iter()
            .any(|t| t.get("kind").strings().iter().any(|k| k == "bin"));
        let has_lib = targets.iter().any(|t| {
            t.get("kind").strings().iter().any(|k| {
                matches!(
                    k.as_str(),
                    "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro"
                )
            })
        });
        return has_lib && !has_bin;
    }
    false
}

pub(super) fn member_manifest(manifest: &Path, name: &str) -> Result<PathBuf, String> {
    let metadata = workspace(manifest)?;
    let mut members = Vec::new();
    for package in metadata.get("packages").array() {
        let member = package.get("name").text();
        if member == name {
            return Ok(PathBuf::from(package.get("manifest_path").text()));
        }
        members.push(member);
    }
    members.sort_unstable();
    Err(format!(
        "no workspace package named `{name}`. Available packages: {}",
        members.join(", ")
    ))
}

/// Cargo accepts Rust-compatible .dg roots when they are explicit in
/// Cargo.toml. A Rust root could silently ignore a sibling Danger module.
pub(super) fn ensure_shared_roots(manifest: &Path) -> Result<(), String> {
    let path = manifest
        .canonicalize()
        .map_err(|e| format!("cannot find {}: {e}", manifest.display()))?;
    let metadata = workspace(&path)?;
    for package in metadata.get("packages").array() {
        if Path::new(package.get("manifest_path").text()) != path {
            continue;
        }
        for target in package.get("targets").array() {
            let kinds = target.get("kind").strings();
            if kinds.iter().any(|k| {
                matches!(
                    k.as_str(),
                    "lib" | "bin" | "rlib" | "cdylib" | "staticlib" | "dylib" | "proc-macro"
                )
            }) && !target.get("src_path").text().ends_with(".dg")
            {
                return Err("this package mixes Rust roots with Danger (.dg) modules. Use --backend llvm, --backend rattle-o3 or --backend rattle. Use --cargo to build only what Cargo sees.".to_owned());
            }
        }
    }
    Ok(())
}

impl Graph {
    /// Only resolve the selected platform. Honor the caller's `--locked`
    /// flag instead of failing on stale lockfiles when Cargo would update them.
    pub fn load(
        manifest: &Path,
        work: &Path,
        selection: &Selection,
        platform: TargetPlatform,
    ) -> Result<Graph, String> {
        let manifest = manifest
            .canonicalize()
            .map_err(|e| format!("cannot find {}: {e}", manifest.display()))?;
        let cache_dir = work.join("metadata-cache");
        let cache_id = metadata_cache_id(&manifest, selection, platform);
        let json_path = cache_dir.join(format!("{cache_id}.json"));
        let stamp_path = cache_dir.join(format!("{cache_id}.stamp"));
        if let Some(cached_text) = read_cached_metadata(&json_path, &stamp_path) {
            if let Ok(metadata) = Json::parse(&cached_text) {
                if let Ok(graph) = Graph::read(&metadata, manifest.clone(), platform) {
                    return Ok(graph);
                }
            }
        }
        let asked = std::time::SystemTime::now();
        let mut command = Command::new("cargo");
        command
            .args([
                "metadata",
                "--format-version",
                "1",
                "--filter-platform",
                platform.triple,
                "--manifest-path",
            ])
            .arg(&manifest)
            // Share Cargo's rustc target-info cache with the subsequent
            // check. Otherwise each metadata call re-probes the compiler.
            .env("CARGO_TARGET_DIR", work.join("check"))
            .args(selection.arguments());
        let text = run(&mut command, "cargo metadata")?;
        let metadata =
            Json::parse(&text).map_err(|e| format!("cannot read cargo metadata's output: {e}"))?;
        let graph = Graph::read(&metadata, manifest.clone(), platform)?;
        write_cached_metadata(
            &cache_dir,
            &json_path,
            &stamp_path,
            &manifest,
            &metadata,
            &text,
            asked,
        );
        Ok(graph)
    }

    fn read(metadata: &Json, manifest: PathBuf, platform: TargetPlatform) -> Result<Graph, String> {
        let mut packages = BTreeMap::new();
        for package in metadata.get("packages").array() {
            let package = read_package(package)?;
            packages.insert(package.id.clone(), package);
        }
        let resolve = metadata.get("resolve");
        let root = match resolve.get("root").str() {
            Some(root) => root.to_string(),
            None => return Err(virtual_workspace_error(&manifest, metadata, &packages)),
        };
        let mut nodes = HashMap::new();
        for node in resolve.get("nodes").array() {
            let id = node.get("id").text().to_string();
            let mut deps = Vec::new();
            for dep in node.get("deps").array() {
                let kinds = dep.get("dep_kinds").array();
                let is_normal = kinds.iter().any(|kind| kind.get("kind").is_null());
                if is_normal
                    || kinds
                        .iter()
                        .any(|kind| kind.get("kind").str() == Some("build"))
                {
                    deps.push(Dep {
                        extern_name: dep.get("name").text().to_string(),
                        package: dep.get("pkg").text().to_string(),
                        is_normal,
                    });
                }
            }
            nodes.insert(
                id,
                Node {
                    features: node.get("features").strings(),
                    deps,
                    ported: Vec::new(),
                },
            );
        }
        let workspace_root = PathBuf::from(metadata.get("workspace_root").text());
        let mut graph = Graph {
            packages,
            nodes,
            root,
            manifest,
            workspace_root,
            panic: None,
            platform,
        };
        if let Some(root) = metadata
            .get("packages")
            .array()
            .iter()
            .find(|p| p.get("id").str() == Some(&graph.root))
        {
            graph.panic = super::panic::setting(root)?;
            super::port::apply(&mut graph, root)?;
        }
        Ok(graph)
    }

    pub fn package(&self, id: &str) -> Result<&Package, String> {
        self.packages
            .get(id)
            .ok_or_else(|| format!("cargo metadata lists no package {id}"))
    }

    pub fn node(&self, id: &str) -> Node {
        self.nodes.get(id).cloned().unwrap_or_default()
    }

    /// Narrows per-package features and normal dependencies to what `cargo check` actually
    /// compiled for the selected package, pruning workspace-wide feature unification leaks.
    /// The features and crates of a Rattle port stay, as Cargo never sees them.
    pub fn narrow_to_artifacts(&mut self, artifacts: &HashMap<String, Vec<String>>) {
        if artifacts.is_empty() {
            return;
        }
        let root = self.root.clone();
        for (id, node) in &mut self.nodes {
            if let Some(features) = artifacts.get(id) {
                node.features = features.iter().chain(&node.ported).cloned().collect();
                node.deps.retain(|dep| {
                    !dep.is_normal
                        || dep.package == root
                        || super::port::is_port(&dep.package)
                        || artifacts.contains_key(&dep.package)
                });
            }
        }
    }

    /// The normal dependencies that have a library, in the order Cargo lists them.
    pub fn normal_deps(&self, id: &str) -> Vec<Dep> {
        self.node(id)
            .deps
            .into_iter()
            .filter(|dep| {
                dep.is_normal
                    && self
                        .packages
                        .get(&dep.package)
                        .is_some_and(|package| package.lib.is_some())
            })
            .collect()
    }

    /// Every package that `start` reaches by normal dependencies, `start` first, then each after
    /// the packages it depends on, and its distance from `start`.
    pub fn closure(&self, start: &str) -> Vec<(String, usize)> {
        let mut distance: HashMap<String, usize> = HashMap::new();
        let mut queue = std::collections::VecDeque::from([(start.to_string(), 0usize)]);
        while let Some((id, steps)) = queue.pop_front() {
            if distance.contains_key(&id) {
                continue;
            }
            distance.insert(id.clone(), steps);
            for dep in self.normal_deps(&id) {
                queue.push_back((dep.package, steps + 1));
            }
        }
        let mut found: Vec<(String, usize)> = distance.into_iter().collect();
        found.sort();
        found
    }

    /// The packages that `roots` reach by normal dependencies, each after its dependencies.
    pub fn in_dependency_order(&self, roots: &[String]) -> Vec<String> {
        let mut order = Vec::new();
        let mut state: HashMap<String, bool> = HashMap::new();
        for root in roots {
            self.visit(root, &mut state, &mut order);
        }
        order
    }

    fn visit(&self, id: &str, state: &mut HashMap<String, bool>, order: &mut Vec<String>) {
        if state.contains_key(id) {
            return;
        }
        state.insert(id.to_string(), false);
        for dep in self.normal_deps(id) {
            self.visit(&dep.package, state, order);
        }
        state.insert(id.to_string(), true);
        order.push(id.to_string());
    }
}

fn text_of(value: &Json) -> String {
    value.text().to_string()
}

fn read_target(target: &Json, package_edition: &str) -> Target {
    let kinds = target.get("kind").strings();
    Target {
        name: target.get("name").text().to_string(),
        crate_name: target.get("name").text().replace('-', "_"),
        root: PathBuf::from(target.get("src_path").text()),
        edition: target
            .get("edition")
            .str()
            .unwrap_or(package_edition)
            .to_string(),
        is_proc_macro: kinds.iter().any(|kind| kind == "proc-macro"),
    }
}

fn read_package(package: &Json) -> Result<Package, String> {
    let manifest = PathBuf::from(package.get("manifest_path").text());
    let dir = manifest
        .parent()
        .ok_or_else(|| format!("{} has no folder", manifest.display()))?
        .to_path_buf();
    let edition = package.get("edition").str().unwrap_or("2015").to_string();
    let mut lib = None;
    let mut bins = Vec::new();
    let mut benches = Vec::new();
    for target in package.get("targets").array() {
        let kinds = target.get("kind").strings();
        if kinds
            .iter()
            .any(|kind| matches!(kind.as_str(), "lib" | "rlib" | "dylib" | "proc-macro"))
        {
            lib = Some(read_target(target, &edition));
        } else if kinds.iter().any(|kind| kind == "bin") {
            bins.push(read_target(target, &edition));
        } else if kinds.iter().any(|kind| kind == "bench") {
            benches.push(read_target(target, &edition));
        }
    }
    Ok(Package {
        id: text_of(package.get("id")),
        name: text_of(package.get("name")),
        version: text_of(package.get("version")),
        dir,
        lib,
        bins,
        benches,
        has_build_script: package
            .get("targets")
            .array()
            .iter()
            .any(|t| t.get("kind").strings().iter().any(|k| k == "custom-build")),
        authors: package.get("authors").strings(),
        description: text_of(package.get("description")),
        homepage: text_of(package.get("homepage")),
        repository: text_of(package.get("repository")),
        license: text_of(package.get("license")),
        rust_version: text_of(package.get("rust_version")),
    })
}

fn metadata_cache_id(manifest: &Path, selection: &Selection, platform: TargetPlatform) -> String {
    let mut key = format!("meta-v2\n{}\n{}\n", manifest.display(), platform.triple);
    let mut settings: Vec<_> = std::env::vars_os()
        .filter(|(name, _)| {
            let name = name.to_string_lossy();
            name.starts_with("CARGO_")
                || name.starts_with("RUSTC")
                || matches!(&*name, "RUSTFLAGS" | "RUSTUP_TOOLCHAIN")
        })
        .collect();
    settings.sort();
    key.push_str(&format!("{settings:?}\n"));
    for arg in selection.arguments() {
        key.push_str(&arg);
        key.push('\n');
    }
    crate::cli::toolchain::sha256_bytes(key.as_bytes())[..24].to_string()
}

fn metadata_watched_files(manifest: &Path, metadata: Option<&Json>) -> Vec<PathBuf> {
    let mut files = Vec::new();
    files.push(manifest.to_path_buf());
    if let Some(dir) = manifest.parent() {
        for anc in dir.ancestors() {
            for rel in [
                "Cargo.toml",
                "Cargo.lock",
                ".cargo/config.toml",
                ".cargo/config",
            ] {
                files.push(anc.join(rel));
            }
        }
    }
    files.extend(cargo_config_files());
    if let Some(meta) = metadata {
        let ws_root = Path::new(meta.get("workspace_root").text());
        if !ws_root.as_os_str().is_empty() {
            files.push(ws_root.join("Cargo.toml"));
            files.push(ws_root.join("Cargo.lock"));
        }
        files.extend(local_packages(meta).map(|dir| dir.join("Cargo.toml")));
    }
    files.sort();
    files.dedup();
    files
}

/// The directories of the packages whose sources can change: those that come from a path.
fn local_packages(metadata: &Json) -> impl Iterator<Item = PathBuf> + '_ {
    metadata
        .get("packages")
        .array()
        .iter()
        .filter(|package| package.get("source").str().is_none())
        .filter_map(|package| {
            Path::new(package.get("manifest_path").text())
                .parent()
                .map(Path::to_path_buf)
        })
}

/// The files of a package that Cargo makes targets of without being told.
fn discovered_targets(package: &Path) -> String {
    let mut found: Vec<String> = ["build.rs", "src/lib.rs", "src/main.rs"]
        .into_iter()
        .filter(|f| package.join(f).is_file())
        .map(str::to_owned)
        .collect();
    for dir in ["src/bin", "examples", "tests", "benches"] {
        for entry in std::fs::read_dir(package.join(dir))
            .into_iter()
            .flatten()
            .flatten()
        {
            let path = entry.path();
            if path.extension().is_some_and(|e| e == "rs") || path.join("main.rs").is_file() {
                found.push(format!("{dir}/{}", entry.file_name().to_string_lossy()));
            }
        }
    }
    found.sort();
    crate::cli::toolchain::sha256_bytes(found.join("\n").as_bytes())
}

fn read_cached_metadata(json_path: &Path, stamp_path: &Path) -> Option<String> {
    let stamp_text = std::fs::read_to_string(stamp_path).ok()?;
    let mut lines = stamp_text.lines();
    if lines.next() != Some("meta-stamp-v2") {
        return None;
    }
    for line in lines {
        let (expected, path) = line.split_once('\t')?;
        if let Some(expected) = expected.strip_prefix("targets ") {
            if discovered_targets(Path::new(path)) != expected {
                return None;
            }
            continue;
        }
        let actual = crate::daemon::FileStamp::of(Path::new(path))
            .map(crate::daemon::FileStamp::encode)
            .unwrap_or_else(|| "-".into());
        if actual != expected {
            return None;
        }
    }
    std::fs::read_to_string(json_path).ok()
}

/// Keeps Cargo's answer, unless a file it read changed since it was asked.
fn write_cached_metadata(
    cache_dir: &Path,
    json_path: &Path,
    stamp_path: &Path,
    manifest: &Path,
    metadata: &Json,
    text: &str,
    asked: std::time::SystemTime,
) {
    if std::fs::create_dir_all(cache_dir).is_err() {
        return;
    }
    let mut stamp = String::from("meta-stamp-v2\n");
    for package in local_packages(metadata) {
        stamp.push_str(&format!(
            "targets {}\t{}\n",
            discovered_targets(&package),
            package.display()
        ));
    }
    for path in metadata_watched_files(manifest, Some(metadata)) {
        if std::fs::metadata(&path)
            .and_then(|m| m.modified())
            .is_ok_and(|changed| changed >= asked)
        {
            return;
        }
        let encoded = crate::daemon::FileStamp::of(&path)
            .map(crate::daemon::FileStamp::encode)
            .unwrap_or_else(|| "-".into());
        stamp.push_str(&format!("{encoded}\t{}\n", path.display()));
    }
    let pid = std::process::id();
    let jtmp = json_path.with_extension(format!("json.tmp.{pid}"));
    let stmp = stamp_path.with_extension(format!("stamp.tmp.{pid}"));
    if std::fs::write(&jtmp, text).is_ok()
        && std::fs::rename(&jtmp, json_path).is_ok()
        && std::fs::write(&stmp, stamp).is_ok()
    {
        let _ = std::fs::rename(&stmp, stamp_path);
    }
}

#[cfg(test)]
mod tests {
    use super::{
        has_lockfile, metadata_cache_id, read_cached_metadata, target_directory, Graph, Selection,
        TargetPlatform,
    };
    use crate::cargo::json::Json;
    use std::path::PathBuf;

    #[test]
    fn the_metadata_cache_notices_whatever_changes_cargos_answer() {
        let root =
            std::env::temp_dir().join(format!("danger-metadata-cache-{}", std::process::id()));
        let write = |file: &str, text: &str| {
            let path = root.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        };
        write("app/Cargo.toml", "[workspace]\n[package]\nname='app'\nversion='0.1.0'\n[dependencies]\ndep={path='../dep'}\n");
        write("app/src/main.rs", "fn main() {}");
        write("app/build.rs", "fn main() {}");
        write("dep/Cargo.toml", "[package]\nname='dep'\nversion='0.1.0'\n");
        write("dep/src/lib.rs", "");
        let manifest = root.join("app/Cargo.toml").canonicalize().unwrap();
        let selection = Selection {
            offline: true,
            ..Selection::default()
        };
        let platform = TargetPlatform::X86_64_LINUX;
        let load = || Graph::load(&manifest, &root.join("work"), &selection, platform).unwrap();
        let id = metadata_cache_id(&manifest, &selection, platform);
        let kept = || {
            let file = |kind: &str| {
                root.join("work/metadata-cache")
                    .join(format!("{id}.{kind}"))
            };
            read_cached_metadata(&file("json"), &file("stamp")).is_some()
        };
        let package = |graph: &Graph, name: &str| {
            graph
                .packages
                .values()
                .find(|p| p.name == name)
                .unwrap()
                .clone()
        };
        let settle = || {
            load();
            load();
            assert!(kept());
        };
        settle();
        assert!(package(&load(), "app").has_build_script);
        std::fs::remove_file(root.join("app/build.rs")).unwrap();
        assert!(!kept() && !package(&load(), "app").has_build_script);
        settle();
        write("app/src/bin/other.rs", "fn main() {}");
        assert!(!kept());
        assert_eq!(package(&load(), "app").bins.len(), 2);
        settle();
        write("app/src/bin/third/main.rs", "fn main() {}");
        assert!(!kept());
        assert_eq!(package(&load(), "app").bins.len(), 3);
        settle();
        write("dep/Cargo.toml", "[package]\nname='dep'\nversion='0.2.0'\n");
        assert!(!kept());
        assert_eq!(package(&load(), "dep").version, "0.2.0");
        settle();
        write("app/src/main.rs", "fn main() { println!(); }");
        assert!(
            kept(),
            "an edit to a body changes nothing that Cargo reports"
        );
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn selects_platform_for_target_and_handles_lockfile_free_libs() {
        assert_eq!(
            TargetPlatform::for_build(crate::backend::Target::X86_64, false),
            TargetPlatform::X86_64_LINUX
        );
        assert_eq!(
            TargetPlatform::for_build(crate::backend::Target::Aarch64, false),
            TargetPlatform::AARCH64_LINUX
        );
        #[cfg(target_os = "macos")]
        assert_eq!(
            TargetPlatform::for_build(crate::backend::Target::Aarch64, true),
            TargetPlatform::AARCH64_MACOS
        );

        let dir = std::env::temp_dir().join(format!("danger-lockfree-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        let manifest = dir.join("Cargo.toml");
        std::fs::write(
            &manifest,
            "[package]\nname = \"lockfree\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
        )
        .unwrap();
        std::fs::write(dir.join("src/lib.rs"), "pub fn f() -> u32 { 1 }\n").unwrap();
        assert!(!has_lockfile(&manifest));
        let td = target_directory(&manifest).unwrap();
        assert!(td.is_absolute(), "{}", td.display());
        let configured = std::env::var_os("CARGO_TARGET_DIR").is_some()
            || std::env::var_os("CARGO_BUILD_TARGET_DIR").is_some();
        if !configured && td.starts_with(&dir) {
            assert_eq!(
                td.canonicalize().ok().unwrap_or(td),
                dir.join("target")
                    .canonicalize()
                    .ok()
                    .unwrap_or_else(|| dir.join("target"))
            );
        }
        assert!(
            !dir.join("Cargo.lock").exists(),
            "target_directory must not create Cargo.lock"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn reads_renames_and_proc_macros() {
        let text = r#"{"packages": [
            {"id": "app 0.1.0", "name": "app", "version": "0.1.0", "manifest_path": "/w/app/Cargo.toml", "edition": "2021",
             "targets": [{"name": "app", "kind": ["bin"], "src_path": "/w/app/src/main.rs", "edition": "2021"}]},
            {"id": "log 0.4.0", "name": "log", "version": "0.4.0", "manifest_path": "/v/log/Cargo.toml", "edition": "2018",
             "targets": [{"name": "log", "kind": ["lib"], "src_path": "/v/log/src/lib.rs"},
                         {"name": "build-script-build", "kind": ["custom-build"], "src_path": "/v/log/build.rs"}]},
            {"id": "der 1.0.0", "name": "der-ive", "version": "1.0.0", "manifest_path": "/v/der/Cargo.toml", "edition": "2021",
             "targets": [{"name": "der-ive", "kind": ["proc-macro"], "src_path": "/v/der/src/lib.rs", "edition": "2021"}]}],
            "resolve": {"root": "app 0.1.0", "nodes": [
              {"id": "app 0.1.0", "features": [], "deps": [
                {"name": "log2", "pkg": "log 0.4.0", "dep_kinds": [{"kind": null, "target": null}]},
                {"name": "der_ive", "pkg": "der 1.0.0", "dep_kinds": [{"kind": "dev", "target": null}]}]},
              {"id": "log 0.4.0", "features": ["std"], "deps": []},
              {"id": "der 1.0.0", "features": [], "deps": []}]}}"#;
        let graph = Graph::read(
            &Json::parse(text).unwrap(),
            PathBuf::from("/w/app/Cargo.toml"),
            TargetPlatform::AARCH64_MACOS,
        )
        .unwrap();
        let cfg = super::super::cfg_of(&graph, None, "app 0.1.0", false).unwrap();
        assert_eq!(cfg.target_arch, "aarch64");
        assert_eq!(cfg.target_os, "macos");
        assert_eq!(cfg.target_vendor, "apple");
        let deps = graph.normal_deps("app 0.1.0");
        assert_eq!(deps.len(), 1);
        assert_eq!(deps[0].extern_name, "log2");
        let log = graph.package("log 0.4.0").unwrap();
        assert!(log.has_build_script);
        assert_eq!(log.lib.as_ref().unwrap().edition, "2018");
        assert!(
            graph
                .package("der 1.0.0")
                .unwrap()
                .lib
                .as_ref()
                .unwrap()
                .is_proc_macro
        );
        assert_eq!(
            graph
                .package("der 1.0.0")
                .unwrap()
                .lib
                .as_ref()
                .unwrap()
                .crate_name,
            "der_ive"
        );
        assert_eq!(
            graph.in_dependency_order(&["app 0.1.0".to_string()]),
            vec!["log 0.4.0", "app 0.1.0"]
        );
        assert_eq!(graph.node("log 0.4.0").features, vec!["std"]);
    }

    #[test]
    fn narrow_to_artifacts_preserves_deps_of_host_only_crates() {
        let text = r#"{"packages": [
            {"id": "app 0.1.0", "name": "app", "version": "0.1.0", "manifest_path": "/w/app/Cargo.toml", "edition": "2021",
             "targets": [{"name": "app", "kind": ["lib"], "src_path": "/w/app/src/lib.rs"}]},
            {"id": "pm2 1.0.0", "name": "proc-macro2", "version": "1.0.0", "manifest_path": "/v/pm2/Cargo.toml", "edition": "2021",
             "targets": [{"name": "proc_macro2", "kind": ["lib"], "src_path": "/v/pm2/src/lib.rs"}]},
            {"id": "ui 1.0.0", "name": "unicode-ident", "version": "1.0.0", "manifest_path": "/v/ui/Cargo.toml", "edition": "2021",
             "targets": [{"name": "unicode_ident", "kind": ["lib"], "src_path": "/v/ui/src/lib.rs"}]}],
            "resolve": {"root": "app 0.1.0", "nodes": [
              {"id": "app 0.1.0", "features": [], "deps": []},
              {"id": "pm2 1.0.0", "features": [], "deps": [
                {"name": "unicode_ident", "pkg": "ui 1.0.0", "dep_kinds": [{"kind": null, "target": null}]}]},
              {"id": "ui 1.0.0", "features": [], "deps": []}]}}"#;
        let mut graph = Graph::read(
            &Json::parse(text).unwrap(),
            PathBuf::from("/w/app/Cargo.toml"),
            TargetPlatform::X86_64_LINUX,
        )
        .unwrap();
        let mut artifacts = std::collections::HashMap::new();
        artifacts.insert("app 0.1.0".to_string(), vec![]);
        graph.narrow_to_artifacts(&artifacts);
        let pm2_deps = graph.normal_deps("pm2 1.0.0");
        assert_eq!(pm2_deps.len(), 1);
        assert_eq!(pm2_deps[0].extern_name, "unicode_ident");
    }
}
