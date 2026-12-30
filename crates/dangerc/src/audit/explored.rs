//! Audits a program that only the MIR explorer runs, because it catches panics or calls code of
//! its Cargo package that the local checker cannot inline.
//!
//! Each broken program is written out and checked as any file or Cargo package is. That says
//! whether a claim notices the break, and not whether an unnoticed one makes a difference, nor
//! what claim would notice it.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use super::written::{self, Writer};
use super::{breaks, located, Audit, Finding, Request, Status};
use crate::ast::Only;
use crate::{helpers, sema, write_if_changed, Explorer, Source};

/// How a check of one of the programs ended.
struct Checked {
    status: Status,
    /// The claims that broke, or why there is no answer.
    detail: String,
    states: usize,
}

/// What the check printed, read as an audit needs it.
fn read(text: &str) -> Checked {
    let broken: Vec<&str> = text.lines().filter_map(|l| l.trim_start().strip_prefix("BROKEN ")).filter_map(|l| l.split_whitespace().next()).collect();
    let count = |l: &str| l.trim_start().strip_prefix("explored ")?.split_whitespace().next()?.parse().ok();
    let states = text.lines().filter_map(count).next_back().unwrap_or(0);
    let result = text.lines().find_map(|l| l.trim_start().strip_prefix("RESULT: ")).unwrap_or_default();
    let why = || text.lines().find(|l| l.contains("error")).unwrap_or(result).trim().to_owned();
    let (status, detail) = match result.split([' ', ',']).next().unwrap_or_default() {
        "FAIL" if broken.is_empty() => (Status::Noticed, result.trim_start_matches("FAIL").trim_start_matches([' ', ',', '(']).trim_end_matches(')').to_owned()),
        "FAIL" => (Status::Noticed, broken.join(", ")),
        "PASS" => (Status::Unnoticed, String::new()),
        "REFUSED" if text.contains("No failure was found, but") => (Status::Unnoticed, String::new()),
        "REFUSED" | "VACUOUS" => (Status::Refused, why()),
        _ => (Status::Undecided, why()),
    };
    Checked { status, detail, states }
}

/// The directory of the Cargo package that `file` is checked in, and its path there. Unless one is named, that is the
/// nearest, and only if it has the file as a module: a check of any other would judge something else.
pub(crate) fn enclosing_package(file: &Path, explicit_package: Option<&Path>) -> Option<(PathBuf, PathBuf)> {
    let pkg = if let Some(pkg) = explicit_package {
        if pkg.as_os_str().is_empty() { PathBuf::from(".") } else { pkg.to_path_buf() }
    } else {
        let nearest = file.ancestors().skip(1).find(|dir| dir.join("Cargo.toml").is_file())?;
        let manifest = std::fs::read_to_string(nearest.join("Cargo.toml")).ok()?;
        if !manifest.lines().any(|line| line.split('#').next().unwrap_or_default().trim() == "[package]") {
            return None;
        }
        module_for(nearest, file)?;
        nearest.to_path_buf()
    };
    if !pkg.join("Cargo.toml").is_file() {
        return None;
    }
    let pkg_canon = pkg.canonicalize().ok().unwrap_or(pkg);
    let file_canon = file.canonicalize().ok().unwrap_or_else(|| file.to_path_buf());
    let rel = file_canon.strip_prefix(&pkg_canon).ok()?.to_path_buf();
    Some((pkg_canon, rel))
}

/// Module path of `file` inside `pkg` (for `--module`), if it is a `.dg` module under `src/`.
fn module_for(pkg: &Path, file: &Path) -> Option<String> {
    let file_canon = file.canonicalize().ok().unwrap_or_else(|| file.to_path_buf());
    crate::cargo::dg_modules(pkg)
        .ok()?
        .into_iter()
        .find(|(_, p)| p.canonicalize().ok().as_deref() == Some(file_canon.as_path()))
        .map(|(name, _)| name)
}

/// Copies a Cargo package's source tree into `dest` (skipping `target/` and `.git/`), replacing
/// `rel_file` with `mutated_text`. Unchanged files are left untouched so incremental builds stay
/// fast.
pub(crate) fn stage_package(pkg: &Path, dest: &Path, rel_file: &Path, mutated_text: &str) -> Result<PathBuf, String> {
    sync_dir(pkg, pkg, dest, rel_file)?;
    let target = dest.join(rel_file);
    if let Some(parent) = target.parent() {
        std::fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }
    write_if_changed(&target, mutated_text)?;
    Ok(dest.to_path_buf())
}

fn sync_dir(root: &Path, dir: &Path, dest_root: &Path, skip_rel: &Path) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        let path = entry.path();
        let rel = path.strip_prefix(root).unwrap_or(&path);
        // The copy may stand in the package itself.
        if rel == skip_rel || path == dest_root {
            continue;
        }
        if dir == root && matches!(entry.file_name().to_str(), Some("target" | ".git")) {
            continue;
        }
        let kind = entry.file_type().map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
        let dest = dest_root.join(rel);
        if kind.is_dir() {
            std::fs::create_dir_all(&dest).map_err(|e| format!("cannot create {}: {e}", dest.display()))?;
            sync_dir(root, &path, dest_root, skip_rel)?;
        } else if kind.is_file() {
            if let Some(parent) = dest.parent() {
                std::fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
            }
            let bytes = std::fs::read(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            let same = std::fs::read(&dest).is_ok_and(|existing| existing == bytes);
            if !same {
                std::fs::write(&dest, &bytes).map_err(|e| format!("cannot write {}: {e}", dest.display()))?;
            }
        }
    }
    Ok(())
}

fn check(target: &Path, module: Option<&str>, target_dir: Option<&Path>, request: &Request, audit: &Audit) -> Result<Checked, String> {
    let mut command = Command::new(std::env::current_exe().map_err(|e| format!("cannot find danger itself: {e}"))?);
    command.arg("check").arg(target).args(["--explorer", "mir"]);
    if let Some(m) = module.filter(|m| !m.is_empty()) {
        command.args(["--module", m]);
    }
    if let Some(td) = target_dir {
        if std::env::var_os("CARGO_TARGET_DIR").is_none() {
            command.env("CARGO_TARGET_DIR", td);
        }
    }
    command.args(audit.variants.iter().flat_map(|v| ["--variant", v]));
    command.args(audit.model.iter().flat_map(|m| ["--model", m]));
    command.args(request.states.iter().flat_map(|n| ["--max-states".to_owned(), n.to_string()]));
    let output = command.output().map_err(|e| format!("cannot run danger: {e}"))?;
    Ok(read(&format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))))
}

pub(super) fn audit(source: &Source, request: &Request, audit: &mut Audit, why: &str) -> Result<(), String> {
    let mut stop = |how: &str, claim: &str, why: String| audit.stopped = Some((how.into(), claim.into(), why));
    let staged = enclosing_package(&source.file, request.package.as_deref());
    if !source.program.unwinds && staged.is_none() {
        stop("refused", "", format!("{why}, and a broken program is checked away from its package"));
        return Ok(());
    }
    if crate::cargo::models::default_explorer() != Explorer::Mir {
        stop("refused", "", format!("{why}, which only the MIR explorer follows. Install a Danger build of Rattle, or set DANGER_TOOLCHAIN"));
        return Ok(());
    }
    let at = |e| located(&source.display, &source.text, e);
    let mut program = helpers::with_sources(&source.program, &source.file).map_err(at)?.for_build(Only::Model);
    program.apply_model(audit.model.as_deref()).map_err(at)?;
    program.procs.iter_mut().for_each(|p| p.body = written::opened(std::mem::take(&mut p.body)));
    let (symbols, mut infos) = sema::analyze(&program).map_err(at)?;
    let broken = breaks::all(&program, &symbols, &mut infos, &audit.variants, true);
    let writer = Writer { text: &source.text, broken: &broken, symbols: &symbols };
    let folder = source.crate_dir.join("audit-mir");
    std::fs::create_dir_all(&folder).map_err(|e| format!("cannot create {}: {e}", folder.display()))?;
    let named = |number: usize| folder.join(format!("{}_{number}.dg", source.stem));
    let staged_dir = folder.join("pkg");
    let module = staged.as_ref().and_then(|(pkg, _)| module_for(pkg, &source.file));
    let target_dir = source.home.work.join("danger-build");
    let mut synced = false;
    let mut one = |number: usize, audit: &Audit| -> Result<Checked, String> {
        let Some(text) = writer.file(number) else {
            return Ok(Checked { status: Status::Undecided, detail: "the audit cannot write this program out".into(), states: 0 });
        };
        let file = named(number);
        write_if_changed(&file, &text)?;
        if let Some((pkg, rel_file)) = &staged {
            if !synced {
                stage_package(pkg, &staged_dir, rel_file, &text)?;
                synced = true;
            } else {
                write_if_changed(&staged_dir.join(rel_file), &text)?;
            }
            check(&staged_dir, module.as_deref(), Some(&target_dir), request, audit)
        } else {
            check(&file, None, None, request, audit)
        }
    };
    let started = Instant::now();
    let original = one(0, audit)?;
    audit.states = original.states;
    if original.status != Status::Unnoticed {
        let how = match original.status {
            Status::Noticed => "broken",
            Status::Refused => "refused",
            _ => "undecided",
        };
        audit.stopped = Some((how.into(), original.detail.clone(), original.detail));
        return Ok(());
    }
    for (k, made) in broken.breaks.iter().enumerate() {
        let Checked { mut status, detail, states: _ } = one(k + 1, audit)?;
        if status == Status::Unnoticed && broken.claims.iter().any(|(number, _)| *number == k + 1) {
            status = Status::Untested;
        }
        let mut made = made.clone();
        if made.id.contains("_held_") {
            made.what.push_str(", and its process stays there");
        }
        let hint = format!("add a claim that some run of the broken program fails: {}", named(k + 1).display());
        audit.findings.push(Finding { made, status, detail, run: Vec::new(), hint, accepted: None });
    }
    audit.run_seconds = started.elapsed().as_secs_f64();
    audit.accept(&source.program, request);
    Ok(())
}
