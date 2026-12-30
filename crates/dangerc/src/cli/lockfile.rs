//! Workspace proof lockfile (`danger lock` / `danger lock --check`).
//!
//! Generates and verifies `danger.lock.json` (`schema: "danger-proof-lock/v1"`),
//! pinning every `.dg`/`.rs` model and `.proof` file in a folder or workspace with
//! SHA-256 digests, solver version, AnTT static audit cleanliness, claim count, and
//! an overall tamper-evident `lock_sha256`.
//!
//! Inspired by `apenugon/maraca`'s `maraca.lock` (Apache-2.0).

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::cargo::json::Json;
use crate::cli::quoted;
use crate::cli::toolchain::{sha256_bytes, sha256_file};
use crate::formal::antt::{audit_antt_text, StaticAudit};

pub const SCHEMA: &str = "danger-proof-lock/v1";
pub const DEFAULT_LOCKFILE: &str = "danger.lock.json";

const USAGE: &str = "usage: danger lock [FOLDER] [--check | --verify | --embed] [--output FILE] [--json]";

const SKIP_DIRS: &[&str] = &[".git", "target", "node_modules", ".danger", "rattle"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockEntry {
    pub file: String,
    pub input_sha256: String,
    pub proof_file: Option<String>,
    pub proof_sha256: Option<String>,
    /// Only present in opt-in portable locks. Omission keeps the original v1 digest.
    alethe: Option<String>,
    pub solver: String,
    pub antt_clean: bool,
    pub claims_count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofLock {
    pub schema: String,
    pub solver: String,
    pub antt_clean: bool,
    pub entries: Vec<LockEntry>,
}

impl ProofLock {
    fn payload_fields(&self) -> String {
        let opt = |v: &Option<String>| v.as_deref().map_or_else(|| "null".to_owned(), quoted);
        let items: Vec<String> = self
            .entries
            .iter()
            .map(|e| {
                let inline = e.alethe.as_deref()
                    .map(|proof| format!(r#","alethe":{}"#, quoted(proof)))
                    .unwrap_or_default();
                format!(
                    "{{\"file\":{},\"input_sha256\":{},\"proof_file\":{},\"proof_sha256\":{},\"solver\":{},\"antt_clean\":{},\"claims_count\":{}{inline}}}",
                    quoted(&e.file),
                    quoted(&e.input_sha256),
                    opt(&e.proof_file),
                    opt(&e.proof_sha256),
                    quoted(&e.solver),
                    e.antt_clean,
                    e.claims_count,
                )
            })
            .collect();
        format!(
            "\"schema\":{},\"solver\":{},\"antt_clean\":{},\"entries\":[{}]",
            quoted(&self.schema),
            quoted(&self.solver),
            self.antt_clean,
            items.join(","),
        )
    }

    pub fn digest(&self) -> String {
        sha256_bytes(self.payload_fields().as_bytes())
    }

    pub fn render(&self) -> String {
        let fields = self.payload_fields();
        let lock_sha256 = self.digest();
        format!("{{{fields},\"lock_sha256\":{}}}\n", quoted(&lock_sha256))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DriftItem {
    pub file: String,
    pub proof_file: Option<String>,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockCheckReport {
    pub lock_path: String,
    pub tampered: Option<String>,
    pub drifted: Vec<DriftItem>,
    pub unverified: Vec<DriftItem>,
    pub missing: Vec<String>,
    pub added: Vec<String>,
    pub checked_entries: usize,
    pub lock_sha256: String,
}

impl LockCheckReport {
    pub fn ok(&self) -> bool {
        self.tampered.is_none()
            && self.drifted.is_empty()
            && self.unverified.is_empty()
            && self.missing.is_empty()
            && self.added.is_empty()
    }
}

fn posix_rel(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let mut parts = Vec::new();
    for comp in rel.components() {
        let s = comp.as_os_str().to_string_lossy();
        if s != "." {
            parts.push(s.into_owned());
        }
    }
    if parts.is_empty() {
        path.file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| path.to_string_lossy().into_owned())
    } else {
        parts.join("/")
    }
}

fn has_contract_attr(text: &str) -> bool {
    text.contains("#[requires(") || text.contains("#[ensures(") || text.contains("#[decreases(")
}

fn count_claims(path: &Path, text: &str) -> usize {
    let Ok(tokens) = crate::lexer::lex(text) else {
        return 0;
    };
    let Ok(program) = crate::parser::parse(tokens) else {
        let _ = path;
        return 0;
    };
    let spec_claims: usize = program
        .specs
        .iter()
        .map(|s| s.invariants.len() + s.lemmas.len() + s.properties.len())
        .sum();
    program.invariants.len()
        + program.transitions.len()
        + program.lemmas.len()
        + program.properties.len()
        + program.refinements.len()
        + spec_claims
        + program.contracted_fns().count()
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let rd = std::fs::read_dir(dir)
        .map_err(|e| format!("cannot read directory {}: {e}", dir.display()))?;
    let mut children: Vec<PathBuf> = Vec::new();
    for entry in rd {
        let entry = entry.map_err(|e| format!("cannot read entry in {}: {e}", dir.display()))?;
        children.push(entry.path());
    }
    children.sort();
    for path in children {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_symlink() {
            continue;
        }
        if path.is_dir() {
            if SKIP_DIRS.contains(&name) {
                continue;
            }
            collect_files(&path, out)?;
        } else if path.is_file() {
            out.push(path);
        }
    }
    Ok(())
}

/// Finds companion `.proof` files for `model_path` among `all_proofs` in the same directory:
/// `<stem>.proof` and `<stem>.<Spec>.proof`.
fn matching_proofs(model_path: &Path, all_proofs: &[PathBuf]) -> Vec<PathBuf> {
    let Some(parent) = model_path.parent() else {
        return Vec::new();
    };
    let Some(stem) = model_path.file_stem().and_then(|s| s.to_str()) else {
        return Vec::new();
    };
    let exact = format!("{stem}.proof");
    let prefix = format!("{stem}.");
    let mut matched = Vec::new();
    for p in all_proofs {
        if p.parent() != Some(parent) {
            continue;
        }
        let Some(fname) = p.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if fname == exact || (fname.starts_with(&prefix) && fname.ends_with(".proof")) {
            matched.push(p.clone());
        }
    }
    matched.sort();
    matched
}

/// Scans `target` (a folder or single file) and builds a deterministic [`ProofLock`].
pub fn scan_workspace(target: &Path) -> Result<ProofLock, String> {
    scan(target, Certificates::Files)
}

enum Certificates<'a> {
    Files,
    Embed,
    Replay(&'a ProofLock),
}

/// Source paths always come from the filesystem scan. A lock cannot
/// instruct the scanner to read an arbitrary path or to skip a sidecar.
pub(crate) fn rescan(target: &Path, lock: &ProofLock) -> Result<ProofLock, String> {
    scan(target, Certificates::Replay(lock))
}

fn scan(target: &Path, mode: Certificates<'_>) -> Result<ProofLock, String> {
    let mut embedded = BTreeMap::new();
    if let Certificates::Replay(lock) = &mode {
        for entry in &lock.entries {
            if let Some(proof) = &entry.alethe {
                if entry.proof_file.as_deref() != Some(&format!("{}.alethe", entry.file))
                    || entry.proof_sha256.as_deref() != Some(&sha256_bytes(proof.as_bytes()))
                    || embedded.insert(entry.file.as_str(), proof.as_str()).is_some()
                {
                    return Err(format!("invalid embedded certificate for {}", entry.file));
                }
            }
        }
    }
    if !target.exists() {
        return Err(format!("path `{}` does not exist", target.display()));
    }

    let (base_dir, files) = if target.is_file() {
        let parent = target.parent().unwrap_or(Path::new("."));
        let mut sibling_files = vec![target.to_path_buf()];
        if let Ok(rd) = std::fs::read_dir(parent) {
            for e in rd.flatten() {
                let p = e.path();
                if p.is_file() && p.extension().and_then(|x| x.to_str()) == Some("proof") {
                    sibling_files.push(p);
                }
            }
        }
        (parent.to_path_buf(), sibling_files)
    } else {
        let mut all = Vec::new();
        collect_files(target, &mut all)?;
        (target.to_path_buf(), all)
    };

    // Static AnTT audit across all `.antt` files in scope.
    let mut antt_audit = StaticAudit::default();
    for p in &files {
        if p.extension().and_then(|e| e.to_str()) == Some("antt") {
            antt_audit.files += 1;
            if let Ok(text) = std::fs::read_to_string(p) {
                let rel = p.strip_prefix(&base_dir).unwrap_or(p);
                audit_antt_text(rel, &text, &mut antt_audit);
            }
        }
    }
    let antt_clean = antt_audit.clean();

    let all_proofs: Vec<PathBuf> = files
        .iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("proof"))
        .cloned()
        .collect();
    let mut matched_proofs: BTreeSet<PathBuf> = BTreeSet::new();
    let solver = format!("z3 {}", crate::formal::z3::Z3_REQUIRED_VERSION);

    let mut entries = Vec::new();
    for path in &files {
        let ext = path.extension().and_then(|e| e.to_str());
        let mut certified = false;
        if matches!(ext, Some("smt2" | "rs")) {
            let proof = path.with_added_extension("alethe");
            let source = posix_rel(&base_dir, path);
            let inline = embedded.get(source.as_str()).copied();
            let certificate = match std::fs::symlink_metadata(&proof) {
                Ok(meta) if !meta.is_file() => return Err(format!("expected a regular proof file at {}", proof.display())),
                Ok(_) => {
                    let text = std::fs::read_to_string(&proof).map_err(|e| format!("{}: {e}", proof.display()))?;
                    if inline.is_some_and(|saved| saved != text) {
                        return Err(format!("{} disagrees with the embedded proof", proof.display()));
                    }
                    Some(text)
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => inline.map(str::to_owned),
                Err(e) => return Err(format!("{}: {e}", proof.display())),
            };
            if let Some(certificate) = certificate {
                let query = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
                let obligations = super::alethe::obligations(path, &query)?;
                super::alethe::replay(&obligations, &certificate).map_err(|e| format!("{}: {e}", proof.display()))?;
                entries.push(LockEntry {
                    file: source,
                    input_sha256: sha256_bytes(query.as_bytes()),
                    proof_file: Some(posix_rel(&base_dir, &proof)),
                    proof_sha256: Some(sha256_bytes(certificate.as_bytes())),
                    alethe: (matches!(mode, Certificates::Embed) || inline.is_some()).then_some(certificate),
                    solver: "danger Boolean Alethe checker".into(),
                    antt_clean,
                    claims_count: obligations.len(),
                });
                certified = true;
            }
        }
        if !matches!(ext, Some("dg" | "rs")) {
            continue;
        }
        let proofs = matching_proofs(path, &all_proofs);
        if certified && proofs.is_empty() {
            continue;
        }
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        if ext == Some("rs") && !has_contract_attr(&text) && proofs.is_empty() {
            continue;
        }
        let rel_file = posix_rel(&base_dir, path);
        let input_sha256 = sha256_file(path)?;
        let claims_count = count_claims(path, &text);

        if proofs.is_empty() {
            entries.push(LockEntry {
                file: rel_file,
                input_sha256,
                proof_file: None,
                proof_sha256: None,
                alethe: None,
                solver: solver.clone(),
                antt_clean,
                claims_count,
            });
        } else {
            for proof in proofs {
                matched_proofs.insert(proof.clone());
                let proof_rel = posix_rel(&base_dir, &proof);
                let proof_sha = sha256_file(&proof)?;
                entries.push(LockEntry {
                    file: rel_file.clone(),
                    input_sha256: input_sha256.clone(),
                    proof_file: Some(proof_rel),
                    proof_sha256: Some(proof_sha),
                    alethe: None,
                    solver: solver.clone(),
                    antt_clean,
                    claims_count,
                });
            }
        }
    }

    // Pin any orphan `.proof` files that had no matching `.dg`/`.rs` model.
    if target.is_dir() {
        for proof in &all_proofs {
            if matched_proofs.contains(proof) {
                continue;
            }
            let rel = posix_rel(&base_dir, proof);
            let sha = sha256_file(proof)?;
            entries.push(LockEntry {
                file: rel.clone(),
                input_sha256: sha.clone(),
                proof_file: Some(rel),
                proof_sha256: Some(sha),
                alethe: None,
                solver: solver.clone(),
                antt_clean,
                claims_count: 0,
            });
        }
    }

    entries.sort_by(|a, b| a.file.cmp(&b.file).then_with(|| a.proof_file.cmp(&b.proof_file)));

    Ok(ProofLock {
        schema: SCHEMA.to_owned(),
        solver,
        antt_clean,
        entries,
    })
}

fn json_str(v: &Json, field: &str) -> Result<String, String> {
    v.str()
        .map(str::to_owned)
        .ok_or_else(|| format!("lockfile field `{field}` must be a string"))
}

fn json_opt_str(v: &Json, field: &str) -> Result<Option<String>, String> {
    if v.is_null() {
        Ok(None)
    } else {
        v.str()
            .map(|s| Some(s.to_owned()))
            .ok_or_else(|| format!("lockfile field `{field}` must be a string or null"))
    }
}

fn json_bool(v: &Json, field: &str) -> Result<bool, String> {
    match v {
        Json::Bool(b) => Ok(*b),
        _ => Err(format!("lockfile field `{field}` must be a boolean")),
    }
}

fn json_usize(v: &Json, field: &str) -> Result<usize, String> {
    match v {
        Json::Number(n) if n.is_finite() && *n >= 0.0 && n.fract() == 0.0 => Ok(*n as usize),
        _ => Err(format!("lockfile field `{field}` must be a non-negative integer")),
    }
}

pub fn parse_lockfile(lock_path: &Path) -> Result<(ProofLock, String), String> {
    let text = std::fs::read_to_string(lock_path)
        .map_err(|e| format!("cannot read lockfile {}: {e}", lock_path.display()))?;
    let root = Json::parse(&text)
        .map_err(|e| format!("invalid lockfile JSON in {}: {e}", lock_path.display()))?;

    let schema = json_str(root.get("schema"), "schema")?;
    if schema != SCHEMA {
        return Err(format!(
            "unsupported lockfile schema `{schema}` (expected `{SCHEMA}`)"
        ));
    }
    let solver = json_str(root.get("solver"), "solver")?;
    let antt_clean = json_bool(root.get("antt_clean"), "antt_clean")?;
    let recorded_sha = json_str(root.get("lock_sha256"), "lock_sha256")?;

    let mut entries = Vec::new();
    for item in root.get("entries").array() {
        entries.push(LockEntry {
            file: json_str(item.get("file"), "entries[].file")?,
            input_sha256: json_str(item.get("input_sha256"), "entries[].input_sha256")?,
            proof_file: json_opt_str(item.get("proof_file"), "entries[].proof_file")?,
            proof_sha256: json_opt_str(item.get("proof_sha256"), "entries[].proof_sha256")?,
            alethe: json_opt_str(item.get("alethe"), "entries[].alethe")?,
            solver: json_str(item.get("solver"), "entries[].solver")?,
            antt_clean: json_bool(item.get("antt_clean"), "entries[].antt_clean")?,
            claims_count: json_usize(item.get("claims_count"), "entries[].claims_count")?,
        });
    }

    Ok((
        ProofLock {
            schema,
            solver,
            antt_clean,
            entries,
        },
        recorded_sha,
    ))
}

/// Verifies `lock_path` against the current files under `target`.
pub fn check_lock(target: &Path, lock_path: &Path) -> Result<LockCheckReport, String> {
    let (locked, recorded_sha) = parse_lockfile(lock_path)?;
    let computed_sha = locked.digest();
    let tampered = (recorded_sha != computed_sha).then(|| {
        format!(
            "lock_sha256 mismatch (tampered lockfile): recorded `{recorded_sha}`, computed `{computed_sha}`"
        )
    });

    let current = rescan(target, &locked)?;
    let key = |e: &LockEntry| (e.file.clone(), e.proof_file.clone());
    let locked_map: BTreeMap<(String, Option<String>), &LockEntry> =
        locked.entries.iter().map(|e| (key(e), e)).collect();
    let current_map: BTreeMap<(String, Option<String>), &LockEntry> =
        current.entries.iter().map(|e| (key(e), e)).collect();

    let mut drifted = Vec::new();
    let mut missing = Vec::new();
    let mut added = Vec::new();

    for (k, exp) in &locked_map {
        match current_map.get(k) {
            None => {
                let label = match &k.1 {
                    Some(p) => format!("{} ({p})", k.0),
                    None => k.0.clone(),
                };
                missing.push(label);
            }
            Some(act) => {
                let mut reasons = Vec::new();
                if exp.input_sha256 != act.input_sha256 {
                    reasons.push(format!(
                        "input_sha256 changed (locked {}, disk {})",
                        &exp.input_sha256[..12.min(exp.input_sha256.len())],
                        &act.input_sha256[..12.min(act.input_sha256.len())],
                    ));
                }
                if exp.proof_sha256 != act.proof_sha256 {
                    reasons.push("proof_sha256 changed".to_owned());
                }
                if exp.antt_clean != act.antt_clean {
                    reasons.push(format!(
                        "antt_clean changed (locked {}, disk {})",
                        exp.antt_clean, act.antt_clean
                    ));
                }
                if !reasons.is_empty() {
                    drifted.push(DriftItem {
                        file: exp.file.clone(),
                        proof_file: exp.proof_file.clone(),
                        reason: reasons.join("; "),
                    });
                }
            }
        }
    }

    for k in current_map.keys() {
        if !locked_map.contains_key(k) {
            let label = match &k.1 {
                Some(p) => format!("{} ({p})", k.0),
                None => k.0.clone(),
            };
            added.push(label);
        }
    }

    let tampered = tampered.or_else(|| {
        (drifted.is_empty() && missing.is_empty() && added.is_empty() && computed_sha != current.digest())
            .then(|| "lock metadata disagrees with the workspace".to_owned())
    });
    Ok(LockCheckReport {
        lock_path: lock_path.to_string_lossy().into_owned(),
        tampered,
        drifted,
        unverified: Vec::new(),
        missing,
        added,
        checked_entries: locked.entries.len(),
        lock_sha256: recorded_sha,
    })
}

/// Extracts `<Spec>` from `<stem>.<Spec>.proof` when present.
fn spec_from_proof_file(model_file: &str, proof_file: Option<&str>) -> Option<String> {
    let proof_name = Path::new(proof_file?).file_name()?.to_str()?;
    let stem = Path::new(model_file).file_stem()?.to_str()?;
    let prefix = format!("{stem}.");
    let rest = proof_name.strip_prefix(&prefix)?;
    let spec = rest.strip_suffix(".proof")?;
    (!spec.is_empty()).then(|| spec.to_owned())
}

/// Verifies `lock_path` digests AND re-runs proof verification on each locked `.dg`/`.rs` entry
/// using `verifier(model_path, spec_opt) -> Result<(), String>`.
pub fn verify_lock_with<F>(
    target: &Path,
    lock_path: &Path,
    mut verifier: F,
) -> Result<LockCheckReport, String>
where
    F: FnMut(&Path, Option<&str>) -> Result<(), String>,
{
    let mut report = check_lock(target, lock_path)?;
    if !report.ok() {
        return Ok(report);
    }
    let (locked, _) = parse_lockfile(lock_path)?;
    let base_dir = if target.is_file() {
        target.parent().unwrap_or(Path::new("."))
    } else {
        target
    };
    let mut seen: BTreeSet<(String, Option<String>)> = BTreeSet::new();
    for entry in &locked.entries {
        if entry.alethe.is_some() {
            // Embedded `.alethe` proofs are already replayed by `check_lock`.
            continue;
        }
        let ext = Path::new(&entry.file).extension().and_then(|e| e.to_str());
        if !matches!(ext, Some("dg" | "rs")) {
            continue;
        }
        let spec = spec_from_proof_file(&entry.file, entry.proof_file.as_deref());
        if !seen.insert((entry.file.clone(), spec.clone())) {
            continue;
        }
        let full_path = if target.is_file() {
            target.to_path_buf()
        } else {
            base_dir.join(&entry.file)
        };
        if let Err(reason) = verifier(&full_path, spec.as_deref()) {
            report.unverified.push(DriftItem {
                file: entry.file.clone(),
                proof_file: entry.proof_file.clone(),
                reason,
            });
        }
    }
    Ok(report)
}

/// Verifies `lock_path` digests and re-runs `danger prove --check --brief` for each locked entry.
pub fn verify_lock(target: &Path, lock_path: &Path) -> Result<LockCheckReport, String> {
    let exe = std::env::current_exe()
        .map_err(|e| format!("cannot locate current danger executable: {e}"))?;
    verify_lock_with(target, lock_path, |file, spec| {
        let mut cmd = std::process::Command::new(&exe);
        cmd.arg("prove").arg(file).arg("--check").arg("--brief");
        if let Some(s) = spec {
            cmd.arg("--spec").arg(s);
        }
        let out = cmd
            .output()
            .map_err(|e| format!("failed to run `danger prove --check`: {e}"))?;
        if out.status.success() {
            Ok(())
        } else {
            let stdout = String::from_utf8_lossy(&out.stdout);
            let stderr = String::from_utf8_lossy(&out.stderr);
            let detail = stderr
                .lines()
                .chain(stdout.lines())
                .map(str::trim)
                .find(|l| !l.is_empty())
                .unwrap_or("proof verification failed");
            Err(format!("`danger prove --check` failed ({}): {detail}", out.status))
        }
    })
}

fn write_lock(target: &Path, output: &Path, embed: bool) -> Result<ProofLock, String> {
    let lock = if embed {
        let lock = scan(target, Certificates::Embed)?;
        if !lock.entries.iter().any(|entry| entry.alethe.is_some()) {
            return Err("--embed requires at least one checked .alethe sidecar".into());
        }
        lock
    } else {
        scan_workspace(target)?
    };
    if let Some(parent) = output.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)
            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }
    std::fs::write(output, lock.render())
        .map_err(|e| format!("cannot write {}: {e}", output.display()))?;
    Ok(lock)
}

fn default_output(target: &Path) -> PathBuf {
    if target.is_dir() {
        target.join(DEFAULT_LOCKFILE)
    } else {
        target
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."))
            .join(DEFAULT_LOCKFILE)
    }
}

pub(crate) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let mut folder: Option<PathBuf> = None;
    let mut check = false;
    let mut verify = false;
    let mut embed = false;
    let mut output: Option<PathBuf> = None;
    let mut json = false;

    let mut iter = args.iter();
    while let Some(raw) = iter.next() {
        let arg = raw.to_str().ok_or("`danger lock` arguments must be UTF-8")?;
        match arg {
            "--check" => check = true,
            "--verify" => verify = true,
            "--embed" => embed = true,
            "--json" => json = true,
            "--output" | "-o" => {
                let val = iter
                    .next()
                    .and_then(|v| v.to_str())
                    .ok_or(format!("{arg} requires a file path"))?;
                output = Some(PathBuf::from(val));
            }
            flag if flag.starts_with('-') => {
                return Err(format!("unknown option `{flag}` for `danger lock`. {USAGE}"));
            }
            path => {
                if folder.is_some() {
                    return Err(format!("expected at most one folder or file path. {USAGE}"));
                }
                folder = Some(PathBuf::from(path));
            }
        }
    }

    if (check || verify) && embed {
        return Err("--check/--verify already replay embedded certificates. Use --embed only when writing a lock".into());
    }
    let target = folder.unwrap_or_else(|| PathBuf::from("."));
    let lock_path = output.unwrap_or_else(|| default_output(&target));

    if check || verify {
        let report = if verify {
            verify_lock(&target, &lock_path)?
        } else {
            check_lock(&target, &lock_path)?
        };
        let mode_str = if verify { "verify" } else { "check" };
        let code: u8 = if report.ok() { 0 } else { 2 };
        if json {
            let opt = |v: &Option<String>| v.as_deref().map_or_else(|| "null".to_owned(), quoted);
            let item_json = |items: &[DriftItem]| -> Vec<String> {
                items
                    .iter()
                    .map(|d| {
                        format!(
                            "{{\"file\":{},\"proof_file\":{},\"reason\":{}}}",
                            quoted(&d.file),
                            opt(&d.proof_file),
                            quoted(&d.reason),
                        )
                    })
                    .collect()
            };
            let drifted_json = item_json(&report.drifted);
            let unverified_json = item_json(&report.unverified);
            let missing_json: Vec<String> = report.missing.iter().map(|m| quoted(m)).collect();
            let added_json: Vec<String> = report.added.iter().map(|a| quoted(a)).collect();
            println!(
                "{{\"command\":\"lock\",\"mode\":{},\"schema\":{},\"lock_file\":{},\"ok\":{},\"exit_code\":{code},\"checked_entries\":{},\"lock_sha256\":{},\"tampered\":{},\"drifted\":[{}],\"unverified\":[{}],\"missing\":[{}],\"added\":[{}]}}",
                quoted(mode_str),
                quoted(SCHEMA),
                quoted(&report.lock_path),
                report.ok(),
                report.checked_entries,
                quoted(&report.lock_sha256),
                opt(&report.tampered),
                drifted_json.join(","),
                unverified_json.join(","),
                missing_json.join(","),
                added_json.join(","),
            );
        } else if report.ok() {
            println!(
                "LOCK OK: {} ({} entries verified, lock_sha256={})",
                report.lock_path,
                report.checked_entries,
                &report.lock_sha256[..12.min(report.lock_sha256.len())]
            );
        } else {
            println!("LOCK DRIFT: {}", report.lock_path);
            if let Some(msg) = &report.tampered {
                println!("  tampered: {msg}");
            }
            for d in &report.drifted {
                match &d.proof_file {
                    Some(p) => println!("  drifted:  {} ({p}) — {}", d.file, d.reason),
                    None => println!("  drifted:  {} — {}", d.file, d.reason),
                }
            }
            for u in &report.unverified {
                match &u.proof_file {
                    Some(p) => println!("  unverified: {} ({p}) — {}", u.file, u.reason),
                    None => println!("  unverified: {} — {}", u.file, u.reason),
                }
            }
            for m in &report.missing {
                println!("  missing:  {m}");
            }
            for a in &report.added {
                println!("  added:    {a}");
            }
            println!(
                "  next: re-verify changed models and regenerate with `danger lock {}`",
                target.display()
            );
        }
        return Ok(ExitCode::from(code));
    }

    let lock = write_lock(&target, &lock_path, embed)?;
    let digest = lock.digest();
    if json {
        print!("{}", lock.render());
    } else {
        println!(
            "Wrote {} ({} entries, solver {}, antt_clean={}, lock_sha256={})",
            lock_path.display(),
            lock.entries.len(),
            lock.solver,
            lock.antt_clean,
            &digest[..12.min(digest.len())]
        );
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "danger-lockfile-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn rehashed_embedded_proof_needs_a_valid_derivation() {
        let dir = temp_dir("portable");
        let source = dir.join("impossible.smt2");
        let proof = source.with_added_extension("alethe");
        let output = dir.join(DEFAULT_LOCKFILE);
        std::fs::write(&source, "(set-logic QF_UF) (assert false) (check-sat)").unwrap();
        let text = "((assume a false) (step t (cl) :rule resolution :premises (a)))";
        std::fs::write(&proof, text).unwrap();
        let mut locked = write_lock(&dir, &output, true).unwrap();
        std::fs::remove_file(&proof).unwrap();
        assert!(check_lock(&dir, &output).unwrap().ok());

        // A producer can recompute both digests. Replaying the actual
        // inference must still reject an unsupported step.
        let forged = text.replace("resolution", "hole");
        locked.entries[0].proof_sha256 = Some(sha256_bytes(forged.as_bytes()));
        locked.entries[0].alethe = Some(forged);
        std::fs::write(&output, locked.render()).unwrap();
        let error = check_lock(&dir, &output).unwrap_err();
        assert!(error.contains("unsupported Alethe inference hole"), "{error}");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn generates_and_verifies_workspace_lockfile_and_detects_all_drift_kinds() {
        let dir = temp_dir("full");
        let dg = dir.join("counter.dg");
        let proof = dir.join("counter.proof");
        let rs = dir.join("math.rs");
        let antt = dir.join("Safe.antt");
        let lock_path = dir.join("danger.lock.json");

        std::fs::write(
            &dg,
            "shared x: u8 = 0;\ninvariant bounded: x <= 1;\nproc p { store x = 1; }\n",
        )
        .unwrap();
        std::fs::write(&proof, "# saved proof facts\nx <= 1\n").unwrap();
        std::fs::write(
            &rs,
            "#[requires(x < 100)]\n#[ensures(|r| r == x + 1)]\nfn inc(x: u64) -> u64 { x + 1 }\n",
        )
        .unwrap();
        std::fs::write(&antt, "pub ok : Bool = true\n").unwrap();

        // 1. Generate lockfile.
        let lock = write_lock(&dir, &lock_path, false).expect("write_lock");
        assert_eq!(lock.schema, SCHEMA);
        assert_eq!(lock.solver, format!("z3 {}", crate::formal::z3::Z3_REQUIRED_VERSION));
        assert!(lock.antt_clean);
        assert_eq!(lock.entries.len(), 2);

        let dg_entry = lock.entries.iter().find(|e| e.file == "counter.dg").unwrap();
        assert_eq!(dg_entry.proof_file.as_deref(), Some("counter.proof"));
        assert!(dg_entry.proof_sha256.is_some());
        assert_eq!(dg_entry.claims_count, 1);

        let rs_entry = lock.entries.iter().find(|e| e.file == "math.rs").unwrap();
        assert!(rs_entry.proof_file.is_none());
        assert_eq!(rs_entry.claims_count, 1);

        // 2. Clean check passes.
        let clean = check_lock(&dir, &lock_path).expect("check_lock");
        assert!(clean.ok(), "expected clean lock check: {clean:?}");

        // 3. Modifying `.proof` file is detected as drift.
        std::fs::write(&proof, "# mutated proof\nx <= 2\n").unwrap();
        let proof_drift = check_lock(&dir, &lock_path).expect("check_lock");
        assert!(!proof_drift.ok());
        assert_eq!(proof_drift.drifted.len(), 1);
        assert!(proof_drift.drifted[0].reason.contains("proof_sha256"));
        std::fs::write(&proof, "# saved proof facts\nx <= 1\n").unwrap();

        // 4. Modifying `.dg` input file is detected as drift.
        std::fs::write(
            &dg,
            "shared x: u8 = 0;\ninvariant bounded: x <= 9;\nproc p { store x = 1; }\n",
        )
        .unwrap();
        let input_drift = check_lock(&dir, &lock_path).expect("check_lock");
        assert!(!input_drift.ok());
        assert_eq!(input_drift.drifted.len(), 1);
        assert!(input_drift.drifted[0].reason.contains("input_sha256"));
        std::fs::write(
            &dg,
            "shared x: u8 = 0;\ninvariant bounded: x <= 1;\nproc p { store x = 1; }\n",
        )
        .unwrap();

        // 5. Adding a new `.dg` file is detected as `added`.
        let extra = dir.join("extra.dg");
        std::fs::write(&extra, "shared y: u8 = 0;\ninvariant ok: y == 0;\n").unwrap();
        let added = check_lock(&dir, &lock_path).expect("check_lock");
        assert!(!added.ok());
        assert_eq!(added.added, vec!["extra.dg"]);
        std::fs::remove_file(&extra).unwrap();

        // 6. Removing a locked file is detected as `missing`.
        std::fs::remove_file(&rs).unwrap();
        let missing = check_lock(&dir, &lock_path).expect("check_lock");
        assert!(!missing.ok());
        assert_eq!(missing.missing, vec!["math.rs"]);
        std::fs::write(
            &rs,
            "#[requires(x < 100)]\n#[ensures(|r| r == x + 1)]\nfn inc(x: u64) -> u64 { x + 1 }\n",
        )
        .unwrap();

        // 7. Tampering with `danger.lock.json` is caught by `lock_sha256`.
        let raw = std::fs::read_to_string(&lock_path).unwrap();
        let tampered = raw.replace("\"claims_count\":1", "\"claims_count\":99");
        assert_ne!(raw, tampered);
        std::fs::write(&lock_path, tampered).unwrap();
        let tamper_check = check_lock(&dir, &lock_path).expect("check_lock");
        assert!(!tamper_check.ok());
        assert!(tamper_check.tampered.as_deref().unwrap().contains("lock_sha256 mismatch"));

        // 8. Admitted axiom in `.antt` flips `antt_clean` to false.
        std::fs::write(&antt, "axiom cheat : Bool\n").unwrap();
        let dirty_lock = scan_workspace(&dir).expect("scan_workspace");
        assert!(!dirty_lock.antt_clean);
        assert!(dirty_lock.entries.iter().all(|e| !e.antt_clean));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn verify_lock_catches_stale_proof_even_when_lockfile_rehashed() {
        let dir = temp_dir("verify");
        let dg = dir.join("counter.dg");
        let proof = dir.join("counter.proof");
        let spec_proof = dir.join("counter.Total.proof");
        std::fs::write(&dg, "shared x: u64 = 0;\ninvariant ok: x == 0;\n").unwrap();
        std::fs::write(&proof, "# valid proof\n").unwrap();
        std::fs::write(&spec_proof, "# stale spec proof\n").unwrap();
        let lock_path = dir.join(DEFAULT_LOCKFILE);
        write_lock(&dir, &lock_path, false).expect("write_lock");

        // All hashes match, and a passing verifier succeeds.
        let mut seen = Vec::new();
        let ok = verify_lock_with(&dir, &lock_path, |file, spec| {
            seen.push((file.file_name().unwrap().to_string_lossy().into_owned(), spec.map(str::to_owned)));
            Ok(())
        })
        .expect("verify_lock_with ok");
        assert!(ok.ok(), "expected ok: {ok:?}");
        assert!(seen.contains(&("counter.dg".into(), None)));
        assert!(seen.contains(&("counter.dg".into(), Some("Total".into()))));

        // Even with matching SHA-256 hashes, a failing proof re-verification marks `unverified`.
        let failed = verify_lock_with(&dir, &lock_path, |_file, spec| {
            if spec == Some("Total") {
                Err("proof facts are stale".into())
            } else {
                Ok(())
            }
        })
        .expect("verify_lock_with fail");
        assert!(!failed.ok(), "expected verification failure");
        assert_eq!(failed.unverified.len(), 1);
        assert_eq!(failed.unverified[0].proof_file.as_deref(), Some("counter.Total.proof"));
        assert!(failed.unverified[0].reason.contains("stale"));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
