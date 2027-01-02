//! `danger downstream DIR --gates CMD`: runs a downstream project's gate command twice, once with its
//! pinned Danger and once with this one, and reports each `danger` run whose verdict changed.
//!
//! ```text
//! danger downstream ../engine --gates 'python3 tools/gates.py' --pinned ~/danger-pin/danger
//! ```
//!
//! Each side puts a `danger` of its own first on `PATH` (and names it in `DANGER`): a script that runs
//! this binary as `danger downstream --shim REAL LOG ARGS..`, which runs `REAL ARGS..` with the same
//! input and output, and notes its arguments, exit code and `outcome` in `LOG`. So the gate command
//! needs no change, and a run is matched to the other side's by its directory and arguments.

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

use crate::cargo::json::Json;
use crate::cli::quoted;

const USAGE: &str = "usage: danger downstream DIR --gates CMD [--pinned BIN] [--local BIN] [--json | --brief]";

/// One `danger` run that a gate command made: where, with what, and what it said.
#[derive(Debug, Clone, PartialEq)]
struct Run {
    key: String,
    exit: i32,
    outcome: String,
}

/// What one side of the comparison did: its gate command's exit code and its runs.
struct Side {
    binary: PathBuf,
    exit: i32,
    runs: Vec<Run>,
}

pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    if options.first().is_some_and(|a| a == "--shim") {
        return shim(&options[1..]);
    }
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let mut dir: Option<PathBuf> = None;
    let (mut gates, mut pinned, mut local, mut json) = (None, None, None, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut value = |what: &str| it.next().cloned().ok_or_else(|| format!("{what} takes a value\n{USAGE}"));
        match a.as_str() {
            "--gates" => gates = Some(value("--gates")?),
            "--pinned" => pinned = Some(PathBuf::from(value("--pinned")?)),
            "--local" => local = Some(PathBuf::from(value("--local")?)),
            "--json" | "--brief" => json = true,
            other if other.starts_with('-') => return Err(format!("unknown option {other}\n{USAGE}")),
            other if dir.is_none() => dir = Some(PathBuf::from(other)),
            other => return Err(format!("one DIR, not also {other}\n{USAGE}")),
        }
    }
    let dir = dir.ok_or(USAGE)?;
    let gates = gates.ok_or_else(|| format!("--gates CMD names the downstream's gate command\n{USAGE}"))?;
    if !dir.is_dir() {
        return Err(format!("{} is not a directory", dir.display()));
    }
    let me = std::env::current_exe().map_err(|e| format!("cannot find this danger: {e}"))?;
    let local = local.unwrap_or_else(|| me.clone());
    let pinned = match pinned {
        Some(p) => p,
        None => on_path("danger", &[&me, &local]).ok_or("no other `danger` is on PATH: name the downstream's pinned one with --pinned BIN")?,
    };
    for bin in [&pinned, &local] {
        if !bin.is_file() {
            return Err(format!("{} is not a danger binary", bin.display()));
        }
    }
    let work = std::env::temp_dir().join(format!("danger-downstream-{}", std::process::id()));
    let pinned_side = side(&dir, &gates, &pinned, &me, &work.join("pinned"), json);
    let local_side = side(&dir, &gates, &local, &me, &work.join("local"), json);
    // Only what this command wrote: two scripts and two logs.
    for name in ["pinned", "local"] {
        let _ = std::fs::remove_file(work.join(name).join("danger"));
        let _ = std::fs::remove_file(work.join(name).join("runs.jsonl"));
        let _ = std::fs::remove_dir(work.join(name));
    }
    let _ = std::fs::remove_dir(&work);
    let (pinned_side, local_side) = (pinned_side?, local_side?);
    let report = compare(&pinned_side, &local_side);
    if json {
        println!("{}", report.json(&dir, &gates, &pinned_side, &local_side));
    } else {
        print!("{}", report.text(&pinned_side, &local_side));
    }
    Ok(ExitCode::from(if report.worse() { 1 } else { 0 }))
}

/// The first `name` on `PATH` that is none of `not`.
fn on_path(name: &str, not: &[&Path]) -> Option<PathBuf> {
    let same = |a: &Path, b: &Path| std::fs::canonicalize(a).ok().zip(std::fs::canonicalize(b).ok()).is_some_and(|(a, b)| a == b);
    std::env::split_paths(&std::env::var_os("PATH")?).map(|d| d.join(name)).find(|p| p.is_file() && !not.iter().any(|n| same(p, n)))
}

/// Runs the gate command in `dir` with `real` behind the shim, and reads what its runs said.
fn side(dir: &Path, gates: &str, real: &Path, me: &Path, work: &Path, json: bool) -> Result<Side, String> {
    std::fs::create_dir_all(work).map_err(|e| format!("cannot create {}: {e}", work.display()))?;
    let log = work.join("runs.jsonl");
    let script = work.join("danger");
    let q = |p: &Path| format!("'{}'", p.display().to_string().replace('\'', r"'\''"));
    std::fs::write(&script, format!("#!/bin/sh\nexec {} downstream --shim {} {} \"$@\"\n", q(me), q(real), q(&log))).map_err(|e| format!("cannot write {}: {e}", script.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    }
    let path = std::env::join_paths(std::iter::once(work.to_path_buf()).chain(std::env::var_os("PATH").map(|p| std::env::split_paths(&p).collect::<Vec<_>>()).unwrap_or_default()))
        .map_err(|e| e.to_string())?;
    let mut cmd = Command::new("sh");
    cmd.arg("-c").arg(gates).current_dir(dir).env("PATH", path).env("DANGER", &script).env("DANGER_DOWNSTREAM_ROOT", std::fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf()));
    if json {
        // The report is the only thing on stdout.
        cmd.stdout(Stdio::from(std::io::stderr()));
    }
    let status = cmd.status().map_err(|e| format!("cannot run `{gates}`: {e}"))?;
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    let exit = status.code().unwrap_or(-1);
    let mut all = runs(&text);
    all.push(Run { key: format!("gates: {gates}"), exit, outcome: String::new() });
    Ok(Side { binary: real.to_path_buf(), exit, runs: all })
}

/// The runs of a log, each keyed by where it ran and its arguments, and numbered when the same
/// key comes again.
fn runs(log: &str) -> Vec<Run> {
    let mut out: Vec<Run> = Vec::new();
    for line in log.lines() {
        let Ok(j) = Json::parse(line) else { continue };
        let base = format!("{}: danger {}", j.get("cwd").text(), j.get("args").strings().join(" "));
        let seen = out.iter().filter(|r| r.key == base || r.key.starts_with(&format!("{base} #"))).count();
        let key = if seen == 0 { base } else { format!("{base} #{}", seen + 1) };
        let exit = match j.get("exit") {
            Json::Number(n) => *n as i32,
            _ => -1,
        };
        out.push(Run { key, exit, outcome: j.get("outcome").text().to_owned() });
    }
    out
}

/// `danger downstream --shim REAL LOG ARGS..`: runs `REAL ARGS..`, passing its output on, and notes
/// the run in `LOG`.
fn shim(args: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let [real, log, rest @ ..] = args else { return Err("usage: danger downstream --shim REAL LOG ARGS..".into()) };
    let mut child = Command::new(real).args(rest).stdout(Stdio::piped()).spawn().map_err(|e| format!("cannot run {}: {e}", real.to_string_lossy()))?;
    let mut seen: Vec<u8> = Vec::new();
    if let Some(mut out) = child.stdout.take() {
        let mut stdout = std::io::stdout();
        let mut buf = [0u8; 64 * 1024];
        loop {
            match out.read(&mut buf) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    let _ = stdout.write_all(&buf[..n]);
                    let _ = stdout.flush();
                    // The answer is the last JSON object: keep the tail, not every byte of a long run.
                    seen.extend_from_slice(&buf[..n]);
                    if seen.len() > 8 << 20 {
                        seen.drain(..seen.len() - (4 << 20));
                    }
                }
            }
        }
    }
    let code = child.wait().map_err(|e| e.to_string())?.code().unwrap_or(-1);
    let cwd = std::env::current_dir().unwrap_or_default();
    let root = std::env::var_os("DANGER_DOWNSTREAM_ROOT").map(PathBuf::from).and_then(|r| std::fs::canonicalize(r).ok());
    let place = root.as_ref().and_then(|r| cwd.strip_prefix(r).ok()).map_or_else(|| cwd.display().to_string(), |p| Path::new(".").join(p).display().to_string());
    let args: Vec<String> = rest.iter().map(|a| quoted(&a.to_string_lossy())).collect();
    let line = format!(
        "{{\"cwd\":{},\"args\":[{}],\"exit\":{code},\"outcome\":{}}}\n",
        quoted(&place),
        args.join(","),
        quoted(&outcome(&String::from_utf8_lossy(&seen)))
    );
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(log) {
        let _ = f.write_all(line.as_bytes());
    }
    Ok(ExitCode::from(u8::try_from(code).unwrap_or(1)))
}

/// The `outcome` of the last JSON answer in a run's output, or none.
fn outcome(out: &str) -> String {
    let whole = Json::parse(out.trim()).ok();
    let last = whole.into_iter().chain(out.lines().rev().filter(|l| l.trim_start().starts_with('{')).filter_map(|l| Json::parse(l.trim()).ok())).find(|j| !j.get("outcome").is_null());
    last.map(|j| j.get("outcome").text().to_owned()).unwrap_or_default()
}

/// How a run's verdict moved from the pinned Danger to this one.
#[derive(Debug, PartialEq)]
enum Move {
    Worse,
    Better,
    Changed,
}

struct Report {
    changed: Vec<(String, Option<Run>, Option<Run>, Move)>,
    same: usize,
}

fn compare(pinned: &Side, local: &Side) -> Report {
    let mut changed = Vec::new();
    let mut same = 0;
    for p in &pinned.runs {
        match local.runs.iter().find(|l| l.key == p.key) {
            Some(l) if l.exit == p.exit && l.outcome == p.outcome => same += 1,
            Some(l) => {
                let how = match (p.exit, l.exit) {
                    (0, n) if n != 0 => Move::Worse,
                    (n, 0) if n != 0 => Move::Better,
                    _ => Move::Changed,
                };
                changed.push((p.key.clone(), Some(p.clone()), Some(l.clone()), how));
            }
            None => changed.push((p.key.clone(), Some(p.clone()), None, Move::Changed)),
        }
    }
    for l in local.runs.iter().filter(|l| !pinned.runs.iter().any(|p| p.key == l.key)) {
        changed.push((l.key.clone(), None, Some(l.clone()), Move::Changed));
    }
    Report { changed, same }
}

impl Report {
    /// A verdict that passed with the pinned Danger and does not with this one, or a gate command
    /// that did so.
    fn worse(&self) -> bool {
        self.changed.iter().any(|c| c.3 == Move::Worse)
    }

    fn text(&self, pinned: &Side, local: &Side) -> String {
        let said = |r: &Option<Run>| r.as_ref().map_or("not run".to_owned(), |r| if r.outcome.is_empty() { format!("exit {}", r.exit) } else { format!("{} (exit {})", r.outcome, r.exit) });
        let mut s = format!(
            "pinned {}: gates exit {}, {} danger runs\nlocal  {}: gates exit {}, {} danger runs\n",
            pinned.binary.display(),
            pinned.exit,
            pinned.runs.len(),
            local.binary.display(),
            local.exit,
            local.runs.len()
        );
        for (key, p, l, how) in &self.changed {
            let tag = match how {
                Move::Worse => "WORSE  ",
                Move::Better => "BETTER ",
                Move::Changed => "CHANGED",
            };
            s.push_str(&format!("{tag} {key}\n        pinned: {}\n        local:  {}\n", said(p), said(l)));
        }
        s.push_str(&format!("{} verdicts changed, {} the same\n", self.changed.len(), self.same));
        s
    }

    fn json(&self, dir: &Path, gates: &str, pinned: &Side, local: &Side) -> String {
        let run = |r: &Option<Run>| r.as_ref().map_or("null".to_owned(), |r| format!("{{\"exit\":{},\"outcome\":{}}}", r.exit, quoted(&r.outcome)));
        let side = |s: &Side| format!("{{\"binary\":{},\"gates_exit\":{},\"runs\":{}}}", quoted(&s.binary.display().to_string()), s.exit, s.runs.len());
        let changed: Vec<String> = self
            .changed
            .iter()
            .map(|(key, p, l, how)| format!("{{\"run\":{},\"move\":{},\"pinned\":{},\"local\":{}}}", quoted(key), quoted(&format!("{how:?}").to_lowercase()), run(p), run(l)))
            .collect();
        let worse = self.worse();
        format!(
            "{{\"version\":1,\"command\":\"downstream\",\"input\":{},\"gates\":{},\"outcome\":{},\"exit_code\":{},\"pinned\":{},\"local\":{},\"same\":{},\"changed\":[{}]}}",
            quoted(&dir.display().to_string()),
            quoted(gates),
            quoted(if worse { "worse" } else if self.changed.is_empty() { "same" } else { "changed" }),
            u8::from(worse),
            side(pinned),
            side(local),
            self.same,
            changed.join(",")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_run_is_keyed_by_where_and_how_and_numbered_when_it_comes_again() {
        let log = "{\"cwd\":\"./m\",\"args\":[\"check\",\"a.dg\"],\"exit\":0,\"outcome\":\"pass\"}\n\
                   {\"cwd\":\"./m\",\"args\":[\"check\",\"a.dg\"],\"exit\":1,\"outcome\":\"violated\"}\n";
        let all = runs(log);
        assert_eq!(all[0].key, "./m: danger check a.dg");
        assert_eq!(all[1].key, "./m: danger check a.dg #2");
        assert_eq!((all[1].exit, all[1].outcome.as_str()), (1, "violated"));
    }

    #[test]
    fn the_outcome_is_that_of_the_last_answer() {
        assert_eq!(outcome("building..\n{\"outcome\":\"pass\"}\n{\"outcome\":\"settled\"}\n"), "settled");
        assert_eq!(outcome("no answer here\n"), "");
    }

    #[test]
    fn a_pass_that_no_longer_passes_is_worse() {
        let r = |key: &str, exit, outcome: &str| Run { key: key.into(), exit, outcome: outcome.into() };
        let pinned = Side { binary: "p".into(), exit: 0, runs: vec![r("a", 0, "pass"), r("b", 2, "undecided"), r("c", 0, "pass")] };
        let local = Side { binary: "l".into(), exit: 1, runs: vec![r("a", 1, "violated"), r("b", 0, "settled"), r("c", 0, "pass")] };
        let report = compare(&pinned, &local);
        assert_eq!(report.same, 1);
        assert_eq!(report.changed.iter().map(|c| &c.3).collect::<Vec<_>>(), [&Move::Worse, &Move::Better]);
        assert!(report.worse());
    }
}
