//! Audits a program that only the MIR explorer runs, because it catches panics.
//!
//! Each broken program is written out and checked as any file is. That says whether a claim notices
//! the break, and not whether an unnoticed one makes a difference, nor what claim would notice it.

use std::path::Path;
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

fn check(file: &Path, request: &Request, audit: &Audit) -> Result<Checked, String> {
    let mut command = Command::new(std::env::current_exe().map_err(|e| format!("cannot find danger itself: {e}"))?);
    command.arg("check").arg(file).args(["--explorer", "mir"]);
    command.args(audit.variants.iter().flat_map(|v| ["--variant", v]));
    command.args(audit.model.iter().flat_map(|m| ["--model", m]));
    command.args(request.states.iter().flat_map(|n| ["--max-states".to_owned(), n.to_string()]));
    let output = command.output().map_err(|e| format!("cannot run danger: {e}"))?;
    Ok(read(&format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))))
}

pub(super) fn audit(source: &Source, request: &Request, audit: &mut Audit, why: &str) -> Result<(), String> {
    let mut stop = |how: &str, claim: &str, why: String| audit.stopped = Some((how.into(), claim.into(), why));
    if !source.program.unwinds || !source.program.not_inlined.is_empty() {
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
    let one = |number: usize, audit: &Audit| -> Result<Checked, String> {
        let Some(text) = writer.file(number) else {
            return Ok(Checked { status: Status::Undecided, detail: "the audit cannot write this program out".into(), states: 0 });
        };
        let file = named(number);
        write_if_changed(&file, &text)?;
        check(&file, request, audit)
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
