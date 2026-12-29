//! Compile exactly the source bytes whose contracts were checked. A synthetic
//! workspace avoids running build scripts or importing extra targets.
use super::{load, Linked};
use crate::cargo::tokens::Tokens;
use crate::formal::control::contracts;
use std::ffi::OsString;
use std::fmt::Display;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

fn message(e: impl Display) -> String {
    e.to_string()
}

pub(super) fn strip(text: &str) -> Result<String, String> {
    let tokens = Tokens::lex(text)?;
    let mut out = text.as_bytes().to_vec();
    let mut i = 0;
    while i < tokens.len() {
        if tokens.spelling(i) == "#"
            && tokens.spelling(i + 1) == "["
            && matches!(
                tokens.spelling(i + 2),
                "requires" | "ensures" | "decreases" | "invariant"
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

struct Stage(PathBuf);
impl Drop for Stage {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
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

fn stage(linked: &Linked, dir: &Path) -> Result<(), String> {
    let packages = linked.metadata.get("packages").array();
    let mut members = Vec::new();
    for (index, pkg) in packages.iter().enumerate() {
        let root = Path::new(pkg.get("manifest_path").text())
            .parent()
            .ok_or("expected a package directory")?;
        let member = format!("p{index}");
        let folder = dir.join(&member);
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
            let path = path.to_str().ok_or("expected UTF-8 target path")?;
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
        manifest += "[dependencies]\n";
        for dep in pkg.get("dependencies").array() {
            let dependency = Path::new(dep.get("path").text()).join("Cargo.toml");
            let other = packages
                .iter()
                .position(|p| Path::new(p.get("manifest_path").text()) == dependency)
                .ok_or("missing workspace dependency")?;
            manifest += &format!("{}={{path='../p{other}'}}\n", name(dep.get("name").text())?);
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
            let file = folder.join(rel);
            std::fs::create_dir_all(file.parent().unwrap()).map_err(message)?;
            std::fs::write(file, text).map_err(message)?;
        }
        std::fs::write(folder.join("Cargo.toml"), manifest).map_err(message)?;
    }
    std::fs::write(
        dir.join("Cargo.toml"),
        format!("[workspace]\nmembers={members:?}\nresolver='2'\n"),
    )
    .map_err(message)
}

pub(in crate::cargo) fn build(args: &[OsString]) -> Result<ExitCode, String> {
    let usage = "usage: danger build [PATH] --release --contracts";
    let mut input = None;
    let mut release = false;
    let mut proofs = false;
    for arg in args {
        match arg.to_str() {
            Some("--release" | "-r") if !release => release = true,
            Some("--contracts") if !proofs => proofs = true,
            Some(path) if !path.starts_with('-') && input.is_none() => {
                input = Some(PathBuf::from(path))
            }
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
    let mut linked = load(&manifest)?;
    crate::formal::z3::prepare()?;
    let report = contracts::verify_at("workspace", &manifest, &linked.program, &[]);
    if report.results.is_empty() || report.results.len() != report.proved.len() {
        return Err(
            "workspace contracts failed or remain open. Run danger check --prove for details"
                .into(),
        );
    }
    let eligible = crate::formal::control::elide::eligible_for_elision(&linked.program, &report);
    let mut count = 0;
    for (path, source) in &mut linked.sources {
        let local = eligible
            .iter()
            .filter(|id| linked.files.get(*id) == Some(path))
            .map(|id| linked.local_names[id].clone())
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
    let target = Path::new(linked.metadata.get("target_directory").text()).join("danger-contracts");
    let path = std::env::temp_dir().join(format!(
        "danger-cargo-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(message)?
            .as_nanos()
    ));
    std::fs::create_dir(&path).map_err(message)?;
    let dir = Stage(path);
    stage(&linked, &dir.0)?;
    let status = Command::new("cargo")
        .current_dir(&dir.0)
        .args([
            "build",
            "--release",
            "--workspace",
            "--offline",
            "--target-dir",
        ])
        .arg(&target)
        .status()
        .map_err(message)?;
    if status.success() {
        eprintln!(
            "Proved {} function contracts. Built in {}",
            report.results.len(),
            target.join("release").display()
        );
    }
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}
