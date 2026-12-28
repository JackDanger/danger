//! A package can declare leaf implementations of direct dependencies for
//! Rattle. Cargo still resolves the original graph and runs its build scripts.
//! Only edges out of the selected target package change.
use super::json::Json;
use super::metadata::{Graph, Package, Target};
use std::path::{Component, Path};

const PREFIX: &str = "danger-port:";
const TABLE: &str = "package.metadata.danger.rattle";

fn source(root: &Package, original: &Package, name: &str, path: &str) -> Result<Package, String> {
    let key = format!("{TABLE}.dependencies.{name}");
    let relative = Path::new(path);
    if !matches!(
        relative.extension().and_then(|s| s.to_str()),
        Some("rs" | "rt" | "dg")
    ) || !relative
        .components()
        .all(|c| matches!(c, Component::Normal(_) | Component::CurDir))
        || path.contains(['\t', '\r', '\n'])
    {
        return Err(format!(
            "{key} needs a relative .rs, .rt or .dg file inside the package"
        ));
    }
    let base = root.dir.canonicalize().map_err(|e| format!("{key}: {e}"))?;
    let entry = base.join(relative);
    let resolved = entry
        .canonicalize()
        .map_err(|e| format!("{key} cannot open {path}: {e}"))?;
    if resolved != entry || !entry.is_file() {
        return Err(format!(
            "{key} must be a regular source file inside the package without symlinks"
        ));
    }
    let edition = root
        .lib
        .as_ref()
        .or_else(|| root.bins.first())
        .ok_or_else(|| format!("{} has no crate to build", root.name))?
        .edition
        .clone();
    // Keep a different ID. Neither the original crate's native link flags
    // nor its transitive dependencies belong to this implementation.
    Ok(Package {
        id: format!("{PREFIX}{name}"),
        dir: entry.parent().unwrap().to_path_buf(),
        lib: Some(Target {
            name: name.into(),
            crate_name: name.into(),
            root: entry,
            edition,
            is_proc_macro: false,
        }),
        bins: Vec::new(),
        benches: Vec::new(),
        has_build_script: false,
        ..original.clone()
    })
}

/// Whether a package is a crate that a port puts in place of a dependency.
pub(super) fn is_port(id: &str) -> bool {
    id.starts_with(PREFIX)
}

pub(super) fn apply(graph: &mut Graph, manifest: &Json) -> Result<(), String> {
    let config = manifest.get("metadata").get("danger").get("rattle");
    if config.is_null() {
        return Ok(());
    }
    let Json::Object(keys) = config else {
        return Err(format!("{TABLE} must be a table"));
    };
    for (key, _) in keys {
        if !matches!(key.as_str(), "cfg-features" | "dependencies") {
            return Err(format!("unknown {TABLE}.{key}"));
        }
    }
    let mut node = graph.node(&graph.root);
    let root = graph.package(&graph.root)?.clone();
    let (mut local, mut omitted) = (0, 0);
    let mut enabled = Vec::new();
    let features = config.get("cfg-features");
    if !features.is_null() {
        let Json::Array(flags) = features else {
            return Err(format!("{TABLE}.cfg-features must be a list"));
        };
        for flag in flags {
            let name = flag.text();
            if name.is_empty()
                || !name
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_'))
            {
                return Err(format!("{TABLE}.cfg-features needs feature names"));
            }
            if !node.features.iter().any(|v| v == name) {
                node.features.push(name.to_string());
                node.ported.push(name.to_string());
                enabled.push(name);
            }
        }
    }
    let dependencies = config.get("dependencies");
    if !dependencies.is_null() {
        let Json::Object(bindings) = dependencies else {
            return Err(format!("{TABLE}.dependencies must be a table"));
        };
        for (name, value) in bindings {
            if !matches!(value, Json::Str(_) | Json::Bool(false)) {
                return Err(format!(
                    "{TABLE}.dependencies.{name} must be a source file or false"
                ));
            }
            // Optional and platform-specific dependencies may be inactive.
            let Some(at) = node
                .deps
                .iter()
                .position(|d| d.is_normal && d.extern_name == *name)
            else {
                continue;
            };
            if let Json::Str(path) = value {
                let dep = &mut node.deps[at];
                let port = source(&root, graph.package(&dep.package)?, name, path)?;
                dep.package = port.id.clone();
                graph.packages.insert(port.id.clone(), port);
                local += 1;
            } else {
                node.deps.remove(at);
                omitted += 1;
            }
        }
    }
    if local + omitted > 0 || !enabled.is_empty() {
        let mut choices = Vec::new();
        if !enabled.is_empty() {
            choices.push(format!("cfg +{}", enabled.join(" +")));
        }
        if local > 0 {
            choices.push(format!(
                "{local} local {}",
                if local == 1 { "crate" } else { "crates" }
            ));
        }
        if omitted > 0 {
            choices.push(format!("{omitted} omitted"));
        }
        eprintln!(
            "danger: using {}'s Rattle port from Cargo.toml ({})",
            root.name,
            choices.join(", ")
        );
        graph.nodes.insert(graph.root.clone(), node);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cargo::{target_packages, unit_names, Selection, TargetPlatform};
    use std::fs;

    #[test]
    fn a_local_port_changes_only_the_root_target_edges() {
        let dir = std::env::temp_dir().join(format!("danger-port-{}", std::process::id()));
        fs::create_dir_all(dir.join("app/port")).unwrap();
        for (name, deps) in [
            ("backend", ""),
            ("unused", ""),
            (
                "helper",
                "[dependencies]\nbackend = { path = '../backend' }",
            ),
            (
                "app",
                r#"
[dependencies]
backend = { path = "../backend" }
unused = { path = "../unused" }
helper = { path = "../helper" }
[package.metadata.danger.rattle]
cfg-features = ["portable"]
[package.metadata.danger.rattle.dependencies]
backend = "port/lib.dg"
unused = false
"#,
            ),
        ] {
            let pkg = dir.join(name);
            fs::create_dir_all(pkg.join("src")).unwrap();
            fs::write(pkg.join("src/lib.rs"), "").unwrap();
            fs::write(
                pkg.join("Cargo.toml"),
                format!("[package]\nname='{name}'\nversion='1.2.3'\nedition='2021'\n{deps}\n"),
            )
            .unwrap();
        }
        fs::write(dir.join("app/port/lib.dg"), "pub fn value() -> u8 { 3 }").unwrap();
        fs::write(dir.join("backend/build.rs"), "fn main() {}").unwrap();
        let mut graph = Graph::load(
            &dir.join("app/Cargo.toml"),
            &dir,
            &Selection::default(),
            TargetPlatform::X86_64_LINUX,
        )
        .unwrap();
        assert_eq!(graph.node(&graph.root).features, ["portable"]);
        let built = graph
            .packages
            .keys()
            .filter(|id| !is_port(id))
            .map(|id| (id.clone(), Vec::new()))
            .collect();
        graph.narrow_to_artifacts(&built);
        assert_eq!(
            graph.node(&graph.root).features,
            ["portable"],
            "Cargo does not report a port's features"
        );
        let deps = graph.normal_deps(&graph.root);
        assert_eq!(deps.len(), 2, "Cargo does not report a port's crates");
        let find = |name| &deps.iter().find(|d| d.extern_name == name).unwrap().package;
        let local = graph.package(find("backend")).unwrap();
        assert!(local.lib.as_ref().unwrap().root.ends_with("port/lib.dg"));
        assert!(!local.has_build_script && graph.normal_deps(&local.id).is_empty());
        let original = &graph.normal_deps(find("helper"))[0].package;
        assert!(graph.package(original).unwrap().has_build_script);
        let (packages, _) = target_packages(&graph, &graph.root);
        let names = unit_names(&graph, &packages).unwrap();
        assert_ne!(names[&local.id], names[original]);
        let root = graph.package(&graph.root).unwrap();
        for path in ["../backend/src/lib.rs", "Cargo.toml", "port/missing.rs"] {
            assert!(source(root, local, "backend", path).is_err());
        }
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("../../backend/src/lib.rs", dir.join("app/port/out.rs"))
                .unwrap();
            assert!(source(root, local, "backend", "port/out.rs").is_err());
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
