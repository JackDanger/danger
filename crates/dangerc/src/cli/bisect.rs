//! Proof-failure git bisect (`danger bisect <good-ref> <file.dg> [--prove | --check]`).
//!
//! Binary-searches `git rev-list <good-ref>..HEAD` by extracting each candidate
//! commit's file into a temporary directory via `git show <sha>:<rel-path>` without
//! mutating the user's working tree, pinpointing the exact first commit where a
//! model's check or proof broke while distinguishing transient/tooling errors from
//! actual proof or check failures.
//!
//! Inspired by `apenugon/maraca`'s `maraca bisect` (Apache-2.0).

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::cli::quoted;

const USAGE: &str =
    "usage: danger bisect <good-ref> <file> [--prove | --check] [--bad REF] [--variant NAME] [--model NAME] [--spec NAME] [--json]";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BisectMode {
    Check,
    Prove,
}

impl BisectMode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Check => "check",
            Self::Prove => "prove",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommitOutcome {
    /// Exit 0: all claims passed / proved.
    Pass,
    /// Exit 1 (broken), 2 (undecided / incomplete), or 3 (refused): actual proof/check failure.
    Fail { exit_code: i32, detail: String },
    /// Exit 4 (invalid input / missing tool) or process error: transient error, not a proof failure.
    TransientError { exit_code: Option<i32>, detail: String },
    /// File did not exist at this commit.
    Skipped { detail: String },
}

impl CommitOutcome {
    pub fn status_str(&self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Fail { .. } => "fail",
            Self::TransientError { .. } => "transient_error",
            Self::Skipped { .. } => "skipped",
        }
    }

    pub fn exit_code(&self) -> Option<i32> {
        match self {
            Self::Pass => Some(0),
            Self::Fail { exit_code, .. } => Some(*exit_code),
            Self::TransientError { exit_code, .. } => *exit_code,
            Self::Skipped { .. } => None,
        }
    }

    pub fn detail(&self) -> &str {
        match self {
            Self::Pass => "",
            Self::Fail { detail, .. }
            | Self::TransientError { detail, .. }
            | Self::Skipped { detail } => detail,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BisectStep {
    pub commit: String,
    pub outcome: CommitOutcome,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CommitInfo {
    pub sha: String,
    pub author: String,
    pub date: String,
    pub subject: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchOutcome {
    /// Index into `commits` of the first failing commit, if any.
    pub culprit_index: Option<usize>,
    pub steps: Vec<BisectStep>,
    /// True if all commits immediately preceding the culprit were skipped/transient.
    pub ambiguous_skipped: usize,
}

/// Binary-searches `commits` (ordered oldest-after-good to bad, where `commits.last()` is
/// already known to fail) to find the exact first commit that returns [`CommitOutcome::Fail`].
///
/// Transient errors and skipped commits are probed around rather than falsely blamed.
pub fn bisect_commits<F>(commits: &[String], mut eval: F) -> SearchOutcome
where
    F: FnMut(&str) -> CommitOutcome,
{
    let n = commits.len();
    if n == 0 {
        return SearchOutcome {
            culprit_index: None,
            steps: Vec::new(),
            ambiguous_skipped: 0,
        };
    }

    let mut cache: Vec<Option<CommitOutcome>> = vec![None; n];
    let mut steps: Vec<BisectStep> = Vec::new();

    fn probe_at<F: FnMut(&str) -> CommitOutcome>(
        idx: usize,
        commits: &[String],
        cache: &mut [Option<CommitOutcome>],
        steps: &mut Vec<BisectStep>,
        eval: &mut F,
    ) -> CommitOutcome {
        if let Some(existing) = &cache[idx] {
            return existing.clone();
        }
        let outcome = eval(&commits[idx]);
        cache[idx] = Some(outcome.clone());
        steps.push(BisectStep {
            commit: commits[idx].clone(),
            outcome: outcome.clone(),
        });
        outcome
    }

    // Check the last commit (bad) first.
    let last_outcome = probe_at(n - 1, commits, &mut cache, &mut steps, &mut eval);
    match last_outcome {
        CommitOutcome::Pass => {
            return SearchOutcome {
                culprit_index: None,
                steps,
                ambiguous_skipped: 0,
            };
        }
        CommitOutcome::Fail { .. } => {}
        CommitOutcome::TransientError { .. } | CommitOutcome::Skipped { .. } => {
            return SearchOutcome {
                culprit_index: None,
                steps,
                ambiguous_skipped: 1,
            };
        }
    }

    let mut lo: usize = 0;
    let mut hi: usize = n - 1;

    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        // Find the closest untested (or already-resolved) index in [lo, hi) starting at `mid`.
        let mut chosen = None;
        for delta in 0..(hi - lo) {
            let candidates = if delta == 0 {
                vec![mid]
            } else {
                let mut v = Vec::with_capacity(2);
                if mid + delta < hi {
                    v.push(mid + delta);
                }
                if let Some(left) = mid.checked_sub(delta) {
                    if left >= lo {
                        v.push(left);
                    }
                }
                v
            };
            for c in candidates {
                match &cache[c] {
                    Some(CommitOutcome::TransientError { .. } | CommitOutcome::Skipped { .. }) => {
                        continue;
                    }
                    _ => {
                        chosen = Some(c);
                        break;
                    }
                }
            }
            if chosen.is_some() {
                break;
            }
        }

        let Some(idx) = chosen else {
            // Every remaining commit in [lo, hi) was skipped or had a transient error.
            break;
        };

        match probe_at(idx, commits, &mut cache, &mut steps, &mut eval) {
            CommitOutcome::Pass => {
                lo = idx + 1;
            }
            CommitOutcome::Fail { .. } => {
                hi = idx;
            }
            CommitOutcome::TransientError { .. } | CommitOutcome::Skipped { .. } => {
                // Loop again; cache now marks `idx` as transient/skipped so next iteration picks another.
            }
        }
    }

    let ambiguous_skipped = (lo..hi)
        .filter(|&i| {
            matches!(
                cache[i],
                Some(CommitOutcome::TransientError { .. } | CommitOutcome::Skipped { .. })
            )
        })
        .count();

    SearchOutcome {
        culprit_index: Some(hi),
        steps,
        ambiguous_skipped,
    }
}

/// Classifies a `danger check` / `danger prove` exit code and stderr/stdout snippet.
pub fn classify_exit(exit_code: Option<i32>, stderr: &str, stdout: &str) -> CommitOutcome {
    let summary = first_meaningful_line(stderr)
        .or_else(|| first_meaningful_line(stdout))
        .unwrap_or_default();
    match exit_code {
        Some(0) => CommitOutcome::Pass,
        Some(code @ 1..=3) => CommitOutcome::Fail {
            exit_code: code,
            detail: summary,
        },
        other => CommitOutcome::TransientError {
            exit_code: other,
            detail: if summary.is_empty() {
                format!("transient error (exit code {other:?})")
            } else {
                summary
            },
        },
    }
}

fn first_meaningful_line(text: &str) -> Option<String> {
    text.lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .map(|l| l.chars().take(200).collect())
}

fn git_output(repo: &Path, args: &[&str]) -> Result<String, String> {
    let out = Command::new("git")
        .current_dir(repo)
        .args(args)
        .output()
        .map_err(|e| format!("failed to run git {}: {e}", args.join(" ")))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_owned();
        return Err(format!("git {} failed: {stderr}", args.join(" ")));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn git_show_bytes(repo: &Path, sha: &str, rel_path: &str) -> Option<Vec<u8>> {
    let spec = format!("{sha}:{rel_path}");
    let out = Command::new("git")
        .current_dir(repo)
        .args(["show", &spec])
        .output()
        .ok()?;
    out.status.success().then_some(out.stdout)
}

fn commit_info(repo: &Path, sha: &str) -> CommitInfo {
    let text = git_output(repo, &["show", "-s", "--format=%H%n%an%n%ai%n%s", sha])
        .unwrap_or_default();
    let mut lines = text.lines();
    CommitInfo {
        sha: lines.next().unwrap_or(sha).to_owned(),
        author: lines.next().unwrap_or("unknown").to_owned(),
        date: lines.next().unwrap_or("").to_owned(),
        subject: lines.next().unwrap_or("").to_owned(),
    }
}

fn resolve_repo_and_rel(file: &Path) -> Result<(PathBuf, String), String> {
    let abs_file = if file.is_absolute() {
        file.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| format!("cannot read cwd: {e}"))?
            .join(file)
    };
    let search_dir = abs_file
        .parent()
        .filter(|p| p.exists())
        .unwrap_or_else(|| Path::new("."));
    let top = git_output(search_dir, &["rev-parse", "--show-toplevel"])?;
    let repo_root = PathBuf::from(top.trim());
    let canon_root = std::fs::canonicalize(&repo_root).unwrap_or_else(|_| repo_root.clone());
    let canon_file = std::fs::canonicalize(&abs_file).unwrap_or(abs_file);
    let rel = canon_file.strip_prefix(&canon_root).map_err(|_| {
        format!(
            "{} is not inside git repository {}",
            file.display(),
            repo_root.display()
        )
    })?;
    let rel_posix = rel
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/");
    Ok((canon_root, rel_posix))
}

#[derive(Debug, Clone)]
pub struct BisectRequest {
    pub good_ref: String,
    pub bad_ref: String,
    pub file: PathBuf,
    pub mode: BisectMode,
    pub variants: Vec<String>,
    pub model: Option<String>,
    pub spec: Option<String>,
    pub json: bool,
}

#[derive(Debug, Clone)]
pub struct BisectReport {
    pub good_sha: String,
    pub bad_sha: String,
    pub rel_file: String,
    pub mode: BisectMode,
    pub total_commits: usize,
    pub culprit: Option<CommitInfo>,
    pub culprit_outcome: Option<CommitOutcome>,
    pub steps: Vec<BisectStep>,
    pub ambiguous_skipped: usize,
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, String> {
        static SEQ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "danger-bisect-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path)
            .map_err(|e| format!("cannot create temp dir {}: {e}", path.display()))?;
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Scans a `.dg` source file for `use <path>::...;` and `#[path = "...dg"] mod ...;`
/// references and recursively extracts matching `.dg` files from `sha` into `tmp_root`.
fn extract_dg_dependencies(
    repo: &Path,
    sha: &str,
    rel_file: &str,
    source_bytes: &[u8],
    tmp_root: &Path,
    visited: &mut std::collections::BTreeSet<String>,
) {
    let Ok(text) = std::str::from_utf8(source_bytes) else {
        return;
    };
    let parent_rel = Path::new(rel_file).parent().unwrap_or(Path::new(""));
    let mut candidate_stems: Vec<Vec<String>> = Vec::new();
    let mut explicit_paths: Vec<String> = Vec::new();

    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("use ").or_else(|| trimmed.strip_prefix("pub use ")) {
            let head = rest.split('{').next().unwrap_or(rest).trim_end_matches(';').trim();
            let segs: Vec<String> = head
                .split("::")
                .map(str::trim)
                .filter(|s| !s.is_empty() && *s != "*" && *s != "super" && *s != "crate" && *s != "self")
                .map(str::to_owned)
                .collect();
            if segs.is_empty() || matches!(segs[0].as_str(), "std" | "core" | "alloc") {
                continue;
            }
            // Try full path (`use a::b::m;`) and prefix without item (`use a::b::m::item;`).
            candidate_stems.push(segs.clone());
            if segs.len() >= 2 {
                candidate_stems.push(segs[..segs.len() - 1].to_vec());
            }
        } else if let Some(idx) = trimmed.find("path") {
            let after = &trimmed[idx..];
            if let Some(q1) = after.find('"') {
                if let Some(q2) = after[q1 + 1..].find('"') {
                    let p = &after[q1 + 1..q1 + 1 + q2];
                    if p.ends_with(".dg") {
                        explicit_paths.push(p.to_owned());
                    }
                }
            }
        }
    }

    let mut to_try: Vec<String> = Vec::new();
    for p in explicit_paths {
        let joined = parent_rel.join(&p);
        to_try.push(
            joined
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/"),
        );
    }
    for segs in candidate_stems {
        let file_rel = format!("{}.dg", segs.join("/"));
        let mut dir = Some(parent_rel);
        while let Some(d) = dir {
            let joined = d.join(&file_rel);
            let norm = joined
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join("/");
            to_try.push(norm);
            dir = d.parent();
        }
    }

    for dep_rel in to_try {
        if dep_rel.is_empty() || !visited.insert(dep_rel.clone()) {
            continue;
        }
        if let Some(dep_bytes) = git_show_bytes(repo, sha, &dep_rel) {
            let dep_dest = tmp_root.join(&dep_rel);
            if let Some(p) = dep_dest.parent() {
                let _ = std::fs::create_dir_all(p);
            }
            if std::fs::write(&dep_dest, &dep_bytes).is_ok() {
                extract_dg_dependencies(repo, sha, &dep_rel, &dep_bytes, tmp_root, visited);
            }
        }
    }
}

/// Evaluates a single commit by extracting `<rel_file>` (and companion `.proof` if in prove mode)
/// into a clean temporary directory and invoking the current `danger` binary.
fn eval_commit_with_danger(
    repo: &Path,
    sha: &str,
    rel_file: &str,
    req: &BisectRequest,
    exe: &Path,
) -> CommitOutcome {
    let Some(bytes) = git_show_bytes(repo, sha, rel_file) else {
        return CommitOutcome::Skipped {
            detail: format!("`{rel_file}` does not exist at commit {}", &sha[..12.min(sha.len())]),
        };
    };
    let Ok(tmp) = TempDir::new(&sha[..8.min(sha.len())]) else {
        return CommitOutcome::TransientError {
            exit_code: None,
            detail: "failed to create temporary directory".into(),
        };
    };
    let dest = tmp.0.join(rel_file);
    if let Some(parent) = dest.parent() {
        if let Err(e) = std::fs::create_dir_all(parent) {
            return CommitOutcome::TransientError {
                exit_code: None,
                detail: format!("cannot create temp parent dir: {e}"),
            };
        }
    }
    if let Err(e) = std::fs::write(&dest, &bytes) {
        return CommitOutcome::TransientError {
            exit_code: None,
            detail: format!("cannot write extracted file: {e}"),
        };
    }

    // Recursively extract multi-file `use` / `#[path = "...dg"]` dependencies from the same commit.
    let mut visited = std::collections::BTreeSet::new();
    visited.insert(rel_file.to_owned());
    extract_dg_dependencies(repo, sha, rel_file, &bytes, &tmp.0, &mut visited);

    // Also extract companion `.proof` file if present in that commit (useful for `--prove`).
    if req.mode == BisectMode::Prove {
        let rel_path = Path::new(rel_file);
        let proof_rel = match &req.spec {
            Some(spec) => rel_path.with_extension(format!("{spec}.proof")),
            None => rel_path.with_extension("proof"),
        };
        let proof_rel_str = proof_rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        if let Some(proof_bytes) = git_show_bytes(repo, sha, &proof_rel_str) {
            let proof_dest = tmp.0.join(&proof_rel_str);
            let _ = std::fs::write(proof_dest, proof_bytes);
        }
    }

    let mut cmd = Command::new(exe);
    cmd.arg(req.mode.as_str()).arg(&dest);
    for v in &req.variants {
        cmd.arg("--variant").arg(v);
    }
    if let Some(m) = &req.model {
        cmd.arg("--model").arg(m);
    }
    if let Some(s) = &req.spec {
        cmd.arg("--spec").arg(s);
    }

    match cmd.output() {
        Ok(out) => {
            let stderr = String::from_utf8_lossy(&out.stderr);
            let stdout = String::from_utf8_lossy(&out.stdout);
            classify_exit(out.status.code(), &stderr, &stdout)
        }
        Err(e) => CommitOutcome::TransientError {
            exit_code: None,
            detail: format!("failed to spawn danger: {e}"),
        },
    }
}

/// Runs git bisect over `<good_ref>..<bad_ref>` in `repo` using a custom commit evaluator.
pub fn bisect_with_evaluator<F>(
    repo: &Path,
    rel_file: &str,
    good_ref: &str,
    bad_ref: &str,
    mode: BisectMode,
    mut eval_sha: F,
) -> Result<BisectReport, String>
where
    F: FnMut(&str) -> CommitOutcome,
{
    let good_sha = git_output(repo, &["rev-parse", good_ref])?.trim().to_owned();
    let bad_sha = git_output(repo, &["rev-parse", bad_ref])?.trim().to_owned();

    // Verify the good commit actually passes before searching.
    let good_outcome = eval_sha(&good_sha);
    if good_outcome != CommitOutcome::Pass {
        return Err(format!(
            "good ref `{good_ref}` ({}) did not pass ({}): {}",
            &good_sha[..12.min(good_sha.len())],
            good_outcome.status_str(),
            good_outcome.detail()
        ));
    }

    let rev_list = git_output(repo, &["rev-list", "--reverse", &format!("{good_sha}..{bad_sha}")])?;
    let commits: Vec<String> = rev_list
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_owned)
        .collect();

    if commits.is_empty() {
        return Err(format!(
            "no commits between `{good_ref}` ({}) and `{bad_ref}` ({})",
            &good_sha[..12.min(good_sha.len())],
            &bad_sha[..12.min(bad_sha.len())],
        ));
    }

    let search = bisect_commits(&commits, eval_sha);
    let (culprit, culprit_outcome) = match search.culprit_index {
        Some(idx) => {
            let sha = &commits[idx];
            let outcome = search
                .steps
                .iter()
                .rev()
                .find(|s| s.commit == *sha)
                .map(|s| s.outcome.clone());
            (Some(commit_info(repo, sha)), outcome)
        }
        None => (None, None),
    };

    Ok(BisectReport {
        good_sha,
        bad_sha,
        rel_file: rel_file.to_owned(),
        mode,
        total_commits: commits.len(),
        culprit,
        culprit_outcome,
        steps: search.steps,
        ambiguous_skipped: search.ambiguous_skipped,
    })
}

fn parse_args(args: &[OsString]) -> Result<BisectRequest, String> {
    let mut mode = BisectMode::Check;
    let mut bad_ref = "HEAD".to_owned();
    let mut variants = Vec::new();
    let mut model = None;
    let mut spec = None;
    let mut json = false;
    let mut positional = Vec::new();

    let mut iter = args.iter();
    while let Some(raw) = iter.next() {
        let arg = raw.to_str().ok_or("`danger bisect` arguments must be UTF-8")?;
        let mut value = |flag: &str| {
            iter.next()
                .and_then(|v| v.to_str())
                .map(str::to_owned)
                .ok_or_else(|| format!("{flag} requires a value"))
        };
        match arg {
            "--prove" => mode = BisectMode::Prove,
            "--check" => mode = BisectMode::Check,
            "--json" => json = true,
            "--bad" => bad_ref = value("--bad")?,
            "--variant" => variants.push(value("--variant")?),
            "--model" => model = Some(value("--model")?),
            "--spec" => spec = Some(value("--spec")?),
            flag if flag.starts_with('-') => {
                return Err(format!("unknown option `{flag}` for `danger bisect`. {USAGE}"));
            }
            pos => positional.push(pos.to_owned()),
        }
    }

    let [good_ref, file] = &positional[..] else {
        return Err(format!("expected <good-ref> and <file>. {USAGE}"));
    };

    Ok(BisectRequest {
        good_ref: good_ref.clone(),
        bad_ref,
        file: PathBuf::from(file),
        mode,
        variants,
        model,
        spec,
        json,
    })
}

pub(crate) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let req = parse_args(args)?;
    let (repo, rel_file) = resolve_repo_and_rel(&req.file)?;
    let exe = std::env::current_exe()
        .map_err(|e| format!("cannot locate current danger executable: {e}"))?;

    let report = bisect_with_evaluator(
        &repo,
        &rel_file,
        &req.good_ref,
        &req.bad_ref,
        req.mode,
        |sha| eval_commit_with_danger(&repo, sha, &rel_file, &req, &exe),
    )?;

    if req.json {
        let opt_i32 = |v: Option<i32>| v.map_or_else(|| "null".to_owned(), |n| n.to_string());
        let culprit_json = match (&report.culprit, &report.culprit_outcome) {
            (Some(c), outcome) => format!(
                "{{\"sha\":{},\"author\":{},\"date\":{},\"subject\":{},\"exit_code\":{},\"detail\":{}}}",
                quoted(&c.sha),
                quoted(&c.author),
                quoted(&c.date),
                quoted(&c.subject),
                opt_i32(outcome.as_ref().and_then(CommitOutcome::exit_code)),
                quoted(outcome.as_ref().map_or("", CommitOutcome::detail)),
            ),
            (None, _) => "null".to_owned(),
        };
        let steps_json: Vec<String> = report
            .steps
            .iter()
            .map(|s| {
                format!(
                    "{{\"commit\":{},\"status\":{},\"exit_code\":{},\"detail\":{}}}",
                    quoted(&s.commit),
                    quoted(s.outcome.status_str()),
                    opt_i32(s.outcome.exit_code()),
                    quoted(s.outcome.detail()),
                )
            })
            .collect();
        println!(
            "{{\"command\":\"bisect\",\"mode\":{},\"file\":{},\"good_sha\":{},\"bad_sha\":{},\"total_commits\":{},\"commits_searched\":{},\"ambiguous_skipped\":{},\"culprit\":{},\"steps\":[{}]}}",
            quoted(report.mode.as_str()),
            quoted(&report.rel_file),
            quoted(&report.good_sha),
            quoted(&report.bad_sha),
            report.total_commits,
            report.steps.len(),
            report.ambiguous_skipped,
            culprit_json,
            steps_json.join(","),
        );
    } else if let Some(culprit) = &report.culprit {
        println!(
            "First failing commit ({} on {}, searched {} of {} commits):",
            report.mode.as_str(),
            report.rel_file,
            report.steps.len(),
            report.total_commits,
        );
        println!("  commit:  {}", culprit.sha);
        println!("  author:  {}", culprit.author);
        println!("  date:    {}", culprit.date);
        println!("  subject: {}", culprit.subject);
        if let Some(outcome) = &report.culprit_outcome {
            if let Some(code) = outcome.exit_code() {
                println!("  exit:    {code}");
            }
            if !outcome.detail().is_empty() {
                println!("  detail:  {}", outcome.detail());
            }
        }
        if report.ambiguous_skipped > 0 {
            println!(
                "  note:    {} preceding commit(s) were skipped due to transient errors",
                report.ambiguous_skipped
            );
        }
    } else {
        println!(
            "No failing commit found: {} ({}) passes `{}` on {}.",
            req.bad_ref,
            &report.bad_sha[..12.min(report.bad_sha.len())],
            report.mode.as_str(),
            report.rel_file,
        );
    }

    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary_search_pinpoints_exact_first_failing_commit() {
        let commits: Vec<String> = (1..=10).map(|i| format!("c{i:02}")).collect();
        let res = bisect_commits(&commits, |sha| {
            let n: usize = sha[1..].parse().unwrap();
            if n < 7 {
                CommitOutcome::Pass
            } else {
                CommitOutcome::Fail {
                    exit_code: 1,
                    detail: format!("broken at {sha}"),
                }
            }
        });
        assert_eq!(res.culprit_index, Some(6)); // c07 is index 6
        assert_eq!(commits[res.culprit_index.unwrap()], "c07");
        assert!(res.steps.len() <= 5, "binary search should take O(log N) steps: {}", res.steps.len());
        assert_eq!(res.ambiguous_skipped, 0);
    }

    #[test]
    fn binary_search_skips_transient_errors_without_false_blame() {
        // Commits 1..=8: 1..=3 pass, 4 is transient error (exit 4), 5 is skipped, 6..=8 fail.
        // Culprit must be c06 (index 5), NOT c04!
        let commits: Vec<String> = (1..=8).map(|i| format!("c{i:02}")).collect();
        let res = bisect_commits(&commits, |sha| match sha {
            "c01" | "c02" | "c03" => CommitOutcome::Pass,
            "c04" => CommitOutcome::TransientError {
                exit_code: Some(4),
                detail: "z3 missing".into(),
            },
            "c05" => CommitOutcome::Skipped {
                detail: "file missing".into(),
            },
            _ => CommitOutcome::Fail {
                exit_code: 2,
                detail: "proof incomplete".into(),
            },
        });
        assert_eq!(res.culprit_index, Some(5)); // c06
        assert_eq!(commits[res.culprit_index.unwrap()], "c06");
    }

    #[test]
    fn classify_exit_distinguishes_proof_failures_from_transient_errors() {
        assert_eq!(classify_exit(Some(0), "", ""), CommitOutcome::Pass);
        assert!(matches!(
            classify_exit(Some(1), "claim broken", ""),
            CommitOutcome::Fail { exit_code: 1, .. }
        ));
        assert!(matches!(
            classify_exit(Some(2), "undecided", ""),
            CommitOutcome::Fail { exit_code: 2, .. }
        ));
        assert!(matches!(
            classify_exit(Some(3), "refused", ""),
            CommitOutcome::Fail { exit_code: 3, .. }
        ));
        assert!(matches!(
            classify_exit(Some(4), "z3 not found", ""),
            CommitOutcome::TransientError { exit_code: Some(4), .. }
        ));
        assert!(matches!(
            classify_exit(None, "killed", ""),
            CommitOutcome::TransientError { exit_code: None, .. }
        ));
    }

    #[test]
    fn git_bisect_finds_culprit_without_mutating_dirty_working_tree() {
        let tmp = TempDir::new("git-repo").unwrap();
        let repo = &tmp.0;

        let git = |args: &[&str]| {
            let out = Command::new("git")
                .current_dir(repo)
                .env("GIT_AUTHOR_NAME", "Tester")
                .env("GIT_AUTHOR_EMAIL", "test@example.com")
                .env("GIT_COMMITTER_NAME", "Tester")
                .env("GIT_COMMITTER_EMAIL", "test@example.com")
                .args(args)
                .output()
                .expect("git");
            assert!(
                out.status.success(),
                "git {:?} failed: {}",
                args,
                String::from_utf8_lossy(&out.stderr)
            );
            String::from_utf8_lossy(&out.stdout).trim().to_owned()
        };

        git(&["init", "-b", "main"]);
        let model = repo.join("m.dg");

        // Commit 1 (good)
        std::fs::write(&model, "// good v1\ninvariant ok: x <= 1;\n").unwrap();
        git(&["add", "m.dg"]);
        git(&["commit", "-m", "v1 good"]);
        let good_sha = git(&["rev-parse", "HEAD"]);

        // Commit 2 (still good)
        std::fs::write(&model, "// good v2\ninvariant ok: x <= 1;\n").unwrap();
        git(&["commit", "-am", "v2 comment"]);

        // Commit 3 (transient syntax error)
        std::fs::write(&model, "SYNTAX_ERROR\n").unwrap();
        git(&["commit", "-am", "v3 transient syntax error"]);

        // Commit 4 (culprit: introduces bug!)
        std::fs::write(&model, "// BUG introduced\ninvariant ok: x <= 0;\n").unwrap();
        git(&["commit", "-am", "v4 break invariant"]);
        let expected_culprit = git(&["rev-parse", "HEAD"]);

        // Commit 5 (still broken)
        std::fs::write(&model, "// BUG still here\ninvariant ok: x <= 0;\n").unwrap();
        git(&["commit", "-am", "v5 unrelated edit"]);

        // Leave dirty uncommitted edits in the working tree to ensure bisect never touches it.
        let dirty_content = "// DIRTY UNCOMMITTED WORKTREE CONTENT\n";
        std::fs::write(&model, dirty_content).unwrap();

        let report = bisect_with_evaluator(repo, "m.dg", &good_sha, "HEAD", BisectMode::Check, |sha| {
            let Some(bytes) = git_show_bytes(repo, sha, "m.dg") else {
                return CommitOutcome::Skipped { detail: "missing".into() };
            };
            let text = String::from_utf8_lossy(&bytes);
            if text.contains("SYNTAX_ERROR") {
                CommitOutcome::TransientError {
                    exit_code: Some(4),
                    detail: "parse error".into(),
                }
            } else if text.contains("BUG") {
                CommitOutcome::Fail {
                    exit_code: 1,
                    detail: "invariant ok violated".into(),
                }
            } else {
                CommitOutcome::Pass
            }
        })
        .expect("bisect_with_evaluator");

        let culprit = report.culprit.expect("must find culprit");
        assert_eq!(culprit.sha, expected_culprit);
        assert_eq!(culprit.subject, "v4 break invariant");
        assert_eq!(
            std::fs::read_to_string(&model).unwrap(),
            dirty_content,
            "working tree must remain completely untouched"
        );
    }

    #[test]
    fn extract_dg_dependencies_pulls_multifile_use_tree_from_commit() {
        let tmp = TempDir::new("multifile").expect("temp dir");
        let repo = &tmp.0;
        let git = |args: &[&str]| {
            let out = Command::new("git")
                .current_dir(repo)
                .args(args)
                .output()
                .expect("run git");
            assert!(out.status.success(), "git {:?} failed: {}", args, String::from_utf8_lossy(&out.stderr));
            String::from_utf8_lossy(&out.stdout).trim().to_owned()
        };
        git(&["init", "-q"]);
        git(&["config", "user.email", "test@example.com"]);
        git(&["config", "user.name", "Test"]);

        std::fs::create_dir_all(repo.join("sub")).unwrap();
        std::fs::write(repo.join("common.dg"), "fn base() -> u64 { 1 }\n").unwrap();
        std::fs::write(repo.join("sub/helper.dg"), "use common::base;\nfn step() -> u64 { base() }\n").unwrap();
        std::fs::write(repo.join("sub/main.dg"), "use helper::{step};\nshared x: u64 = 0;\n").unwrap();
        git(&["add", "."]);
        git(&["commit", "-qm", "initial multifile"]);
        let sha = git(&["rev-parse", "HEAD"]);

        let out_dir = TempDir::new("multifile-out").expect("out dir");
        let main_bytes = git_show_bytes(repo, &sha, "sub/main.dg").expect("main bytes");
        let mut visited = std::collections::BTreeSet::new();
        visited.insert("sub/main.dg".to_owned());
        extract_dg_dependencies(repo, &sha, "sub/main.dg", &main_bytes, &out_dir.0, &mut visited);

        assert!(out_dir.0.join("sub/helper.dg").is_file(), "expected sub/helper.dg to be extracted");
        assert!(out_dir.0.join("common.dg").is_file(), "expected transitive ancestor common.dg to be extracted");
    }
}
