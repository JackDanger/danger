//! Compile exactly the source bytes whose contracts were checked. A synthetic
//! workspace avoids running build scripts or importing extra targets.
use super::{try_load, Linked};
use crate::cargo::json::Json;
use crate::cargo::tokens::Tokens;
use crate::cargo::Selection;
use crate::formal::control::contracts;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Display;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

fn message(e: impl Display) -> String {
    e.to_string()
}

pub(crate) fn strip(text: &str) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut out = text.as_bytes().to_vec();
    let mut i = 0;
    while i < tokens.len() {
        if tokens.spelling(i) == "#"
            && tokens.spelling(i + 1) == "["
            && matches!(
                tokens.spelling(i + 2),
                "requires" | "ensures" | "decreases" | "invariant" | "fresh" | "opaque"
            )
            && tokens.spelling(i + 3) == "("
        {
            let end = tokens.partner[i + 1];
            if tokens.partner[i + 3] + 1 != end {
                return Err("unexpected tokens after contract".into());
            }
            for b in &mut out[tokens.list[i].start..tokens.list[end].end] {
                if *b != b'\n' {
                    *b = b' ';
                }
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    String::from_utf8(out).map_err(message)
}

fn name(s: &str) -> Result<&str, String> {
    if s.is_empty()
        || !s
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
    {
        return Err(format!("unsupported Cargo name {s}"));
    }
    Ok(s)
}

fn toml_quote(s: &str) -> Result<String, String> {
    if s.contains(['\'', '\n', '\r']) {
        return Err(format!("unsupported TOML string `{s}`"));
    }
    Ok(format!("'{s}'"))
}

fn snapshot(linked: &Linked) -> Result<BTreeMap<PathBuf, String>, String> {
    let mut files = BTreeMap::new();
    let packages = linked.metadata.get("packages").array();
    let mut members = Vec::new();
    for (index, pkg) in packages.iter().enumerate() {
        let root = Path::new(pkg.get("manifest_path").text())
            .parent()
            .ok_or("expected a package directory")?;
        let member = format!("p{index}");
        let folder = PathBuf::from(&member);
        members.push(member);
        let mut manifest=format!("[package]\nname='{}'\nversion='{}'\nedition='{}'\nbuild=false\nautobins=false\nautolib=false\n",name(pkg.get("name").text())?,pkg.get("version").text(),pkg.get("edition").text());
        for target in pkg.get("targets").array() {
            let kind = if target.get("kind").strings().iter().any(|k| k == "bin") {
                "[[bin]]"
            } else {
                "[lib]"
            };
            let path = Path::new(target.get("src_path").text())
                .strip_prefix(root)
                .map_err(message)?;
            let path = path
                .to_str()
                .ok_or("expected UTF-8 target path")?
                .replace(std::path::MAIN_SEPARATOR, "/");
            if !path.starts_with("src/")
                || path.contains(['\'', '\n', '\r'])
                || !path.ends_with(".rs")
            {
                return Err("contract builds require targets under src/".into());
            }
            manifest += &format!(
                "{kind}\nname='{}'\npath='{path}'\n",
                name(target.get("name").text())?
            );
        }
        if let Json::Object(features) = pkg.get("features") {
            if !features.is_empty() {
                manifest += "[features]\n";
                for (feat, entries) in features {
                    let vals: Result<Vec<String>, String> =
                        entries.strings().iter().map(|s| toml_quote(s)).collect();
                    manifest += &format!("{} = [{}]\n", toml_quote(feat)?, vals?.join(", "));
                }
            }
        }
        manifest += "[dependencies]\n";
        for dep in pkg.get("dependencies").array() {
            let dependency = Path::new(dep.get("path").text()).join("Cargo.toml");
            let other = packages
                .iter()
                .position(|p| Path::new(p.get("manifest_path").text()) == dependency)
                .ok_or("missing workspace dependency")?;
            let mut fields = Vec::new();
            if let Some(rename) = dep.get("rename").str() {
                fields.push(format!("package='{}'", name(dep.get("name").text())?));
                let _ = name(rename)?;
            }
            fields.push(format!("path='../p{other}'"));
            if dep.get("optional") == &Json::Bool(true) {
                fields.push("optional=true".into());
            }
            if dep.get("uses_default_features") == &Json::Bool(false) {
                fields.push("default-features=false".into());
            }
            let dep_feats = dep.get("features").strings();
            if !dep_feats.is_empty() {
                let vals: Result<Vec<String>, String> =
                    dep_feats.iter().map(|s| toml_quote(s)).collect();
                fields.push(format!("features=[{}]", vals?.join(", ")));
            }
            let key = dep.get("rename").str().unwrap_or(dep.get("name").text());
            manifest += &format!("{}={{{}}}\n", name(key)?, fields.join(","));
        }
        for (path, text) in &linked.sources {
            let Ok(rel) = path.strip_prefix(root) else {
                continue;
            };
            if !rel.starts_with("src") {
                continue;
            }
            if rel
                .components()
                .any(|c| !matches!(c, std::path::Component::Normal(_)))
            {
                return Err("unsafe module path".into());
            }
            files.insert(folder.join(rel), text.clone());
        }
        files.insert(folder.join("Cargo.toml"), manifest);
    }
    files.insert(
        PathBuf::from("Cargo.toml"),
        format!("[workspace]\nmembers={members:?}\nresolver='2'\n"),
    );
    Ok(files)
}

/// Cargo may reuse a path dependency across workspace roots when its name
/// and version match. Never share its target directory across snapshots.
/// Identical inputs keep their mtimes but are always rechecked byte for byte.
fn stage(linked: &Linked, selection: &Selection) -> Result<(PathBuf, std::fs::File), String> {
    let files = snapshot(linked)?;
    let mut key = Vec::new();
    for arg in selection.arguments() {
        key.extend_from_slice(&(arg.len() as u64).to_le_bytes());
        key.extend_from_slice(arg.as_bytes());
    }
    for (path, content) in &files {
        for field in [path.as_os_str().as_encoded_bytes(), content.as_bytes()] {
            key.extend_from_slice(&(field.len() as u64).to_le_bytes());
            key.extend_from_slice(field);
        }
    }
    let digest = crate::cli::toolchain::sha256_bytes(&key);
    let target = Path::new(linked.metadata.get("target_directory").text())
        .join("danger-contracts")
        .join(digest);
    if target.is_symlink() || target.parent().is_some_and(Path::is_symlink) {
        return Err("expected a real directory for checked build outputs".into());
    }
    let lock = crate::home::lock(&target)?;
    let root = target.join("workspace");
    for (rel, content) in files {
        let file = root.join(&rel);
        for parent in file.ancestors().take_while(|p| *p != target) {
            if parent.is_symlink() {
                return Err(format!("unexpected symlink at {}", parent.display()));
            }
        }
        if file.exists() {
            if std::fs::read(&file).map_err(message)? != content.as_bytes() {
                return Err(format!(
                    "changed checked source in cache at {}",
                    file.display()
                ));
            }
            continue;
        }
        std::fs::create_dir_all(file.parent().unwrap()).map_err(message)?;
        std::fs::write(&file, content).map_err(message)?;
    }
    Ok((target, lock))
}

/// Bind replay to the very bytes read by the linker. The file scan runs
/// the independent Boolean checker before comparing its complete manifest.
/// Certified mode does not import any SMT summary or authorize elision.
fn replay(linked: &Linked) -> Result<usize, String> {
    use crate::cli::lockfile::{parse_lockfile, rescan, DEFAULT_LOCKFILE};
    let root = Path::new(linked.metadata.get("workspace_root").text());
    let (lock, digest) = parse_lockfile(&root.join(DEFAULT_LOCKFILE))?;
    if lock.digest() != digest || rescan(root, &lock)?.digest() != digest || !lock.antt_clean {
        return Err("proof lock has drifted or is not clean".into());
    }
    let mut proved = 0;
    for (source, program) in &linked.originals {
        let count = contracts::contracted_fn_count(program);
        if count == 0 && !contracts::has_contracts(program) {
            continue;
        }
        let rel = source
            .strip_prefix(root)
            .map_err(message)?
            .to_str()
            .ok_or("expected UTF-8 source path")?
            .replace('\\', "/");
        let proof = format!("{rel}.alethe");
        if !lock.entries.iter().any(|e| {
            e.file == rel
                && e.input_sha256 == linked.hashes[source]
                && e.proof_file.as_deref() == Some(proof.as_str())
                && e.proof_sha256.is_some()
        }) {
            return Err(format!(
                "missing locked contract certificate for {rel}"
            ));
        }
        proved += count;
    }
    if proved == 0 {
        return Err("expected at least one certified contract".into());
    }
    Ok(proved)
}

pub(in crate::cargo) fn build(args: &[OsString]) -> Result<ExitCode, String> {
    let usage = "usage: danger build [PATH] --release --contracts [--certified] [--features FEATS] [--no-default-features] [--all-features]";
    let mut certified = false;
    let mut input = None;
    let mut release = false;
    let mut proofs = false;
    let mut selection = Selection::default();
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let Some(s) = arg.to_str() else {
            return Err(usage.into());
        };
        if let Some(feats) = s.strip_prefix("--features=") {
            selection
                .features
                .extend(feats.split(',').filter(|f| !f.is_empty()).map(str::to_owned));
            continue;
        }
        match s {
            "--release" | "-r" if !release => release = true,
            "--contracts" if !proofs => proofs = true,
            "--certified" if !certified => certified = true,
            "--no-default-features" => selection.no_default_features = true,
            "--all-features" => selection.all_features = true,
            "--features" | "-F" => {
                let Some(val) = iter.next().and_then(|v| v.to_str()) else {
                    return Err(usage.into());
                };
                selection
                    .features
                    .extend(val.split(',').filter(|f| !f.is_empty()).map(str::to_owned));
            }
            path if !path.starts_with('-') && input.is_none() => input = Some(PathBuf::from(path)),
            _ => return Err(usage.into()),
        }
    }
    if !release || !proofs {
        return Err(usage.into());
    }
    let path = match input {
        Some(p) => p,
        None => crate::cli::project()?.ok_or(usage)?,
    };
    let manifest = crate::cargo::manifest_of(&path).ok_or(usage)?;
    let mut linked = try_load(&manifest, &selection)?
        .ok_or_else(|| format!("{} contains no .dg models or contracted Rust functions", manifest.display()))?;
    let proved = if certified {
        replay(&linked)?
    } else {
        crate::formal::z3::prepare()?;
        let report = contracts::verify_at("workspace", &manifest, &linked.program, &[]);
        if report.results.is_empty() || report.results.len() != report.proved.len() {
            return Err(
                "workspace contracts failed or remain open. Run danger check --prove for details"
                    .into(),
            );
        }
        let eligible =
            crate::formal::control::elide::eligible_for_elision(&linked.program, &report);
        let mut count = 0;
        for (path, source) in &mut linked.sources {
            let local = eligible
                .iter()
                .filter(|id| linked.files.get(*id) == Some(path))
                .filter_map(|id| linked.local_names.get(id).cloned())
                .collect();
            let lowered = crate::formal::control::elide::project_workspace(
                source,
                &linked.originals[path],
                &local,
            );
            count += lowered.elided_ops;
            *source = lowered.source;
        }
        eprintln!("Elided {count} verified projections");
        report.results.len()
    };
    let (target, _lock) = stage(&linked, &selection)?;
    let mut cmd = Command::new("cargo");
    // Resolve Cargo settings from the invocation, never the generated cache.
    cmd.arg("build")
        .arg("--manifest-path")
        .arg(target.join("workspace/Cargo.toml"))
        .args(["--release", "--workspace", "--offline"])
        .args(selection.arguments())
        .arg("--target-dir")
        .arg(&target);
    let status = cmd.status().map_err(message)?;
    if status.success() {
        eprintln!(
            "Proved {} function contracts. Built in {}",
            proved,
            target.join("release").display()
        );
    }
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}
