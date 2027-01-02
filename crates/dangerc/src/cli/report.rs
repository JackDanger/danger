//! A single interpretation of checker output for humans and JSON consumers.
use super::quoted;
use crate::backend::ExploreOutput;
use crate::claims::{Overall, Report as ClaimReport};
use danger_rt::claims::Status;
use crate::{verdict_of, Invocation, Verdict};
use std::io::IsTerminal;
use std::process::ExitCode;
use std::time::Duration;

/// The exit code for input or a command line that is not valid, and for a missing tool.
pub(crate) const INVALID: u8 = 4;
/// The exit code for a program that the checker refuses.
pub(crate) const REFUSED: u8 = 3;

/// Even syntax and setup errors must be readable by clients that requested
/// JSON. Arguments after -- belong to the program, test runner or checker.
pub(crate) fn error(message: &str) {
    let mut args = std::env::args_os().skip(1);
    let command = args
        .find(|a| !a.as_encoded_bytes().starts_with(b"+"))
        .unwrap_or_default();
    let name = super::projects::alias(command.to_str().unwrap_or(""));
    if matches!(name, "check" | "test" | "doctor")
        && args.take_while(|v| v != "--").any(|v| v.to_str().is_some_and(super::brief::asks_for_json))
    {
        super::brief::emit(&format!("{{\"version\":1,\"command\":{},\"outcome\":\"error\",\"verdict\":null,\"exit_code\":{INVALID},\"error\":{}}}", quoted(name), quoted(message)));
    } else {
        eprintln!("error: {message}");
    }
}

pub(crate) fn command_text(argv: &[String]) -> String {
    argv.iter()
        .map(|arg| {
            if !arg.is_empty()
                && arg
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || "_./:+-=".contains(c))
            {
                arg.clone()
            } else {
                format!("'{}'", arg.replace('\'', "'\\''"))
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

fn proof_args(args: &mut Vec<String>, inv: &Invocation) {
    if inv.prove {
        args.push("--prove".into());
    }
    if let Some(arch) = inv.arch {
        args.extend(["--arch".into(), arch.slug().into()]);
    }
    if inv.strict {
        args.push("--strict".into());
    }
    if inv.optimize {
        args.push("--optimize".into());
    }
}

pub(crate) fn unwind_notice(inv: &Invocation) -> String {
    let mut args = vec![
        "danger".into(),
        inv.command.clone(),
        inv.file.to_string_lossy().into_owned(),
        "--explorer".into(),
        "mir".into(),
    ];
    proof_args(&mut args, inv);
    for variant in &inv.variants {
        args.extend(["--variant".into(), variant.clone()]);
    }
    for (flag, value) in [
        ("--model", &inv.model),
        ("--spec", &inv.spec),
        ("--module", &inv.module),
    ] {
        if let Some(value) = value {
            args.extend([flag.into(), value.clone()]);
        }
    }
    if inv.fine {
        args.push("--fine".into());
    }
    format!(
        "The local checker cannot follow caught panics. No verdict was produced.\n  Run `{}` with the experimental MIR explorer.\n  To check your setup, run `danger doctor --backend rattle`.",
        command_text(&args)
    )
}

// Keep the initial diagnostic, which long counterexamples can push
// off the end of the twelve lines shown before a replay command.
fn excerpt(output: &str) -> Vec<&str> {
    let mut lines = output.lines().filter(|s| !s.is_empty()).collect::<Vec<_>>();
    if lines.len() > 12 {
        lines.splice(3..lines.len() - 9, ["…"]);
    }
    lines
}

pub(crate) fn interrupted(code: i32) -> Option<&'static str> {
    match code {
        124 => Some("The checker timed out. No verdict was produced."),
        129.. => Some("The checker was terminated. No verdict was produced. Check the host's resource limits or try a smaller model."),
        _ => None,
    }
}

pub(crate) struct Case {
    pub mode: &'static str,
    pub variants: Vec<String>,
    pub model: Option<String>,
    pub spec: Option<String>,
    pub expected: Verdict,
}

fn string(value: Option<&str>) -> String {
    value.map(quoted).unwrap_or_else(|| "null".to_owned())
}

fn list(values: &[String]) -> String {
    values
        .iter()
        .map(|v| quoted(v))
        .collect::<Vec<_>>()
        .join(",")
}

impl Case {
    /// The one case a `check` names on its command line.
    pub(crate) fn selected(inv: &Invocation) -> Self {
        Case {
            mode: if inv.fine { "fine" } else { "coarse" },
            variants: inv.variants.clone(),
            model: inv.model.clone(),
            spec: inv.spec.clone(),
            expected: Verdict::Pass,
        }
    }

    fn describe(&self) -> String {
        let mut parts: Vec<String> = self.variants.iter().map(|v| format!("+{v}")).collect();
        if let Some(m) = &self.model {
            parts.push(format!("model {m}"));
        }
        if let Some(s) = &self.spec {
            parts.push(format!("spec {s}"));
        }
        if parts.is_empty() {
            "default".into()
        } else {
            parts.join(" ")
        }
    }
}

pub(crate) struct Outcome {
    pub(crate) status: &'static str,
    pub(crate) verdict: Option<Verdict>,
    pub(crate) states: Option<usize>,
    pub(crate) retry_limit: Option<usize>,
    /// States the checker did not search past because they break a `constraint`.
    cut_states: usize,
    vacuous: Vec<String>,
    /// Claims whose guard no explored state made true (`UNTRIGGERED:` lines).
    untriggered: Vec<String>,
    /// `cover` goals that a state reached, and those none did (`COVERED: `, `UNCOVERED: `).
    covered: Vec<String>,
    uncovered: Vec<String>,
    /// The process exit code this run asks for.
    code: u8,
    /// `"overall":..,"claims":[..]` when the run answered for its claims.
    claims: Option<String>,
}

/// Which of two exit codes says the worst: a real failure first, then a run that never happened.
fn worse(a: u8, b: u8) -> u8 {
    let rank = |code| match code {
        0 => 0,
        2 => 1,
        3 => 2,
        1 => 4,
        _ => 3,
    };
    if rank(b) > rank(a) { b } else { a }
}

impl Outcome {
    /// Whether a MIR run took only the picks of a script. Older tools print PASS after those.
    pub(crate) fn only_replayed(&self, inv: &Invocation, output: &ExploreOutput) -> bool {
        let picks = || self.states == Some(0) && output.stdout.lines().any(|s| s == "Replay:");
        self.status == "replayed" || (self.status == "pass" && (inv.scripted_replay() || picks()))
    }

    pub(crate) fn for_run(inv: &Invocation, explorer: &str, output: &mut ExploreOutput) -> Self {
        let mut outcome = Self::read(output);
        // Change only the final summary, leaving program output inside the trace intact.
        if explorer == "mir" && outcome.status == "pass" && outcome.only_replayed(inv, output) {
            let start = output.stdout.rfind("\nRESULT: ").map_or(0, |i| i + 1);
            output.stdout.replace_range(start..start + "RESULT: PASS".len(), "RESULT: REPLAYED");
            outcome.status = "replayed";
            outcome.verdict = None;
            outcome.code = 0;
            return outcome;
        }
        let Some(report) = &output.report else { return outcome };
        let overall = report.overall();
        outcome.code = overall.code();
        outcome.states = report.states().or(outcome.states);
        outcome.claims = Some(report.json());
        (outcome.status, outcome.verdict) = match overall {
            Overall::Settled | Overall::Accepted => ("pass", Some(Verdict::Pass)),
            Overall::Broken => ("fail", outcome.verdict.filter(|v| *v != Verdict::Pass)),
            Overall::Undecided if report.vacuous() => ("vacuous", None),
            Overall::Undecided => ("incomplete", None),
            Overall::Refused => ("refused", None),
            Overall::Stale => ("error", None),
        };
        outcome
    }

    /// The last line of a report, which speaks for every engine.
    pub(crate) fn summary(&self, report: &ClaimReport) -> String {
        let word = match self.status {
            "pass" => "PASS",
            "fail" => "FAIL",
            "vacuous" => "VACUOUS",
            "refused" => "REFUSED",
            "error" => "ERROR",
            _ => "INCOMPLETE",
        };
        let states = self.states.map_or_else(String::new, |n| format!(", {n} states"));
        format!("RESULT: {word}{states}, {}", report.tally())
    }

    pub(crate) fn read(output: &ExploreOutput) -> Self {
        // Never count a compiler panic, a truncated pipe, or an incomplete
        // exploration as an expected failure. Require the final status too.
        let summary = output
            .stdout
            .lines()
            .rev()
            .find_map(|line| line.strip_prefix("RESULT: "))
            .unwrap_or("");
        let word = summary.split([',', ' ']).next().unwrap_or("");
        let (status, verdict) = match (output.exit_code, word) {
            (0, "PASS") => ("pass", Some(Verdict::Pass)),
            (0, "REPLAYED") => ("replayed", None),
            (1, "FAIL")
                if output
                    .stdout
                    .lines()
                    .any(|s| s.starts_with("the run faulted: ") || s.starts_with("  the run faulted: ")) =>
            {
                // A fault in the interpreter can include a recorded panic
                // in the trace. It cannot confirm an expected assertion.
                ("error", None)
            }
            (1, "FAIL") => (
                "fail",
                verdict_of(&output.stdout).filter(|v| *v != Verdict::Pass),
            ),
            (_, "VACUOUS") => ("vacuous", None),
            (_, "INCOMPLETE") => ("incomplete", None),
            (_, "REFUSED") => ("refused", None),
            _ => ("error", None),
        };
        let states: Option<usize> = summary
            .split(", ")
            .find_map(|field| field.strip_suffix(" states")?.parse().ok())
            .or_else(|| {
                output.stdout.lines().find_map(|line| {
                    let numbers = line
                        .strip_prefix("explored ")
                        .or_else(|| line.strip_prefix("stopped after "))?;
                    numbers.split_whitespace().next()?.parse().ok()
                })
            });
        // Preemption bounds and partial replays can also be INCOMPLETE.
        // Suggest a larger search only for an actual state cutoff.
        let state_cutoff = status == "incomplete"
            && (summary.starts_with("INCOMPLETE, the state bound was reached")
                || output.stdout.lines().any(|s| {
                    s.starts_with("stopped after ")
                        && (s.contains(" states; the newest is reached by")
                            || s.ends_with(" states, the bound that --max-states sets"))
                }));
        let retry_limit = states
            .filter(|_| state_cutoff)
            .and_then(|n| n.checked_add(1)?.checked_next_power_of_two());
        let cut_states = output
            .stdout
            .lines()
            .find_map(|line| line.split_once(" of these states broke a `constraint`")?.0.parse().ok())
            .unwrap_or(0);
        let vacuous = output
            .stdout
            .lines()
            .filter_map(|line| line.strip_prefix("VACUOUS: ").map(str::to_owned))
            .collect();
        let untriggered = output
            .stdout
            .lines()
            .filter_map(|line| line.strip_prefix("UNTRIGGERED: ").map(str::to_owned))
            .collect();
        let goals = |prefix: &str| output.stdout.lines().filter_map(|line| line.strip_prefix(prefix).map(str::to_owned)).collect::<Vec<_>>();
        let (covered, uncovered) = (goals("COVERED: "), goals("UNCOVERED: "));
        let code = match status {
            "pass" | "replayed" => 0,
            "fail" => 1,
            "incomplete" | "vacuous" => 2,
            "refused" => REFUSED,
            _ if interrupted(output.exit_code).is_some() => 2,
            _ => INVALID,
        };
        Self {
            status,
            verdict,
            states,
            retry_limit,
            cut_states,
            vacuous,
            untriggered,
            covered,
            uncovered,
            code,
            claims: None,
        }
    }
    pub(crate) fn json(&self, output: &ExploreOutput, trace: bool) -> String {
        let state = self.states.map_or_else(|| "null".into(), |n| n.to_string());
        let verdict = self.verdict.as_ref().map(ToString::to_string);
        let mut json = format!(
            "\"outcome\":{},\"verdict\":{},\"states\":{state},\"exit_code\":{}",
            quoted(self.status),
            string(verdict.as_deref()),
            self.code
        );
        if let Some(claims) = &self.claims {
            json.push_str(&format!(",{claims}"));
        }
        if self.cut_states > 0 {
            json.push_str(&format!(",\"cut_states\":{}", self.cut_states));
        }
        if !self.vacuous.is_empty() {
            json.push_str(&format!(",\"vacuous\":[{}]", list(&self.vacuous)));
        }
        if !self.untriggered.is_empty() {
            json.push_str(&format!(",\"untriggered\":[{}]", list(&self.untriggered)));
        }
        if !self.covered.is_empty() || !self.uncovered.is_empty() {
            json.push_str(&format!(",\"covered\":[{}],\"uncovered\":[{}]", list(&self.covered), list(&self.uncovered)));
        }
        if let Some(reason) = interrupted(output.exit_code) {
            json.push_str(&format!(",\"error\":{}", quoted(reason)));
        }
        if trace {
            json.push_str(&format!(
                ",\"stdout\":{},\"stderr\":{}",
                quoted(&output.stdout),
                quoted(&output.stderr)
            ));
        }
        json
    }
}

/// Keep JSON replay arguments exact. In a human report a repeat with the
/// same limit would just stop at the same state.
/// The word for a test run's exit code, as `check` says it.
fn test_outcome(exit: u8) -> &'static str {
    match exit {
        0 => "pass",
        1 => "fail",
        2 => "incomplete",
        REFUSED => "refused",
        _ => "error",
    }
}

fn replay_hint(mut args: Vec<String>, retry_limit: Option<usize>) -> String {
    let Some(limit) = retry_limit else {
        return format!("Replay with {}", command_text(&args));
    };
    let split = args
        .iter()
        .position(|arg| arg == "--")
        .unwrap_or(args.len());
    let mut options = args.split_off(split).into_iter().skip(1);
    let mut keep = Vec::new();
    while let Some(arg) = options.next() {
        if arg == "--max-states" {
            options.next();
        } else if !arg.starts_with("--max-states=") {
            keep.push(arg);
        }
    }
    args.extend(["--max-states".into(), limit.to_string()]);
    if !keep.is_empty() {
        args.push("--".into());
        args.extend(keep);
    }
    format!(
        "No verdict. Try a higher state limit with {}",
        command_text(&args)
    )
}

/// A successful type check must never be mistaken for a schedule verdict.
pub(crate) fn type_check(
    inv: &Invocation,
    backend: crate::Backend,
    library: bool,
    source: &std::path::Path,
    output: std::process::Output,
) -> ExitCode {
    let error = if output.status.success() {
        None
    } else {
        let message = if backend == crate::Backend::Rustc {
            super::projects::standalone_error(
                format!("rustc rejected {}", source.display()),
                source,
                "check",
            )
        } else {
            format!("Rattle library check failed ({})", output.status)
        };
        Some(message)
    };
    let code = if error.is_some() { INVALID } else { 0 };
    type_result(
        &inv.file,
        backend.name(),
        Some(library),
        &inv.variants,
        output,
        code,
        error,
    )
}

/// Cargo may check many kinds of targets in one invocation. Only --lib
/// selects a library unambiguously. Keep the actual Cargo exit code.
pub(crate) fn cargo_check(
    manifest: &std::path::Path,
    library: bool,
    output: std::process::Output,
) -> ExitCode {
    let code = output
        .status
        .code()
        .and_then(|c| u8::try_from(c).ok())
        .unwrap_or(INVALID);
    let error =
        (!output.status.success()).then(|| format!("cargo check failed ({})", output.status));
    type_result(
        manifest,
        "cargo",
        library.then_some(true),
        &[],
        output,
        code,
        error,
    )
}

fn type_result(
    input: &std::path::Path,
    compiler: &str,
    library: Option<bool>,
    variants: &[String],
    output: std::process::Output,
    code: u8,
    error: Option<String>,
) -> ExitCode {
    let outcome = if output.status.success() {
        "type_checked"
    } else {
        "error"
    };
    let library = match library {
        Some(true) => "true",
        Some(false) => "false",
        None => "null",
    };
    println!(
        "{{\"version\":1,\"command\":\"check\",\"kind\":\"type_check\",\"input\":{},\"compiler\":{},\"library\":{},\"variants\":[{}],\"outcome\":{},\"verdict\":null,\"states\":null,\"exit_code\":{},\"stdout\":{},\"stderr\":{},\"error\":{}}}",
        quoted(&input.to_string_lossy()), quoted(compiler), library, list(variants),
        quoted(outcome), code, quoted(&String::from_utf8_lossy(&output.stdout)),
        quoted(&String::from_utf8_lossy(&output.stderr)), string(error.as_deref())
    );
    ExitCode::from(code)
}

/// A deliberately bad variant is useful on the first run. Point to its
/// declaration without deciding the outcome before the checker runs.
pub(crate) fn local_intro(inv: &Invocation, source: &crate::Source) {
    if inv.json {
        return;
    }
    if let Some(module) = &inv.module {
        eprintln!("Checking {module} locally in isolation, without Cargo dependencies.");
    }
    if inv.variants.is_empty() || inv.spec.is_some() {
        return;
    }
    let selected = inv
        .variants
        .iter()
        .collect::<std::collections::BTreeSet<_>>();
    let Some(expectation) = source
        .program
        .expectations
        .iter()
        .find(|case| inv.model == case.model && selected == case.variants.iter().collect())
    else {
        return;
    };
    let expected = expectation.expected(true);
    if expected == &Verdict::Pass {
        return;
    }
    let file = std::env::current_dir()
        .ok()
        .and_then(|dir| source.file.strip_prefix(dir).ok())
        .unwrap_or(&source.file);
    let show = file.to_string_lossy();
    if show.chars().any(char::is_control) {
        return;
    }
    let replay = format!("danger test {}", super::shell_arg(&show));
    eprintln!(
        "{} expects `{}` for {}.",
        show.escape_default(),
        expected,
        inv.variants.join(" + ")
    );
    eprintln!(
        "A failure still exits with code 1. Use `{replay}` to check the expected outcomes.\n"
    );
}

pub(crate) fn check(inv: &Invocation, explorer: &str, output: ExploreOutput) -> ExitCode {
    checked_model(inv, explorer, output, None)
}

/// A static analysis that finds fault with a program refuses it: no search can overrule that, and
/// a PASS after it would contradict it. A batch still checks each unaffected sibling.
pub(crate) fn start_analysis(
    inv: &Invocation, analysis: Option<&crate::formal::Analysis>, batch: bool,
) -> Option<ExitCode> {
    let analysis = analysis?;
    let failure = analysis.failure(inv.strict, None).filter(|_| !batch);
    // What an analysis merely observed says nothing that a reader has to act on.
    let telling = !inv.prove && analysis.report.all_findings().any(|f| f.severity != crate::formal::Severity::Info);
    if !inv.json && (telling || inv.verbose || inv.optimize || failure.is_some()) {
        print!("{}", analysis.report.to_text(inv.optimize || inv.verbose));
    } else if !inv.json {
        for finding in analysis.report.all_findings().filter(|f| f.analysis == "saved-proof") {
            println!("warning: {}", finding.message);
        }
    }
    if inv.optimize && failure.is_none() {
        if let Some(out_path) = &inv.output {
            let pfacts = analysis.report.emit_proof_facts();
            let result = std::fs::File::create_new(out_path)
                .and_then(|mut file| std::io::Write::write_all(&mut file, pfacts.as_bytes()));
            if let Err(e) = result {
                error(&format!("cannot write {}: {e}", out_path.display()));
                return Some(ExitCode::from(INVALID));
            }
        }
    }
    let failure = failure?;
    if inv.json {
        super::brief::emit(&format!("{{\"version\":1,\"command\":\"check\",\"input\":{},\"outcome\":\"refused\",\"verdict\":null,\"exit_code\":{REFUSED},\"error\":{},\"formal\":{}}}",
            quoted(&inv.file.to_string_lossy()), quoted(&failure), analysis.report.to_json()));
    } else {
        println!("\nRESULT: REFUSED, a static analysis finds fault with the program\n  {}", failure.replace('\n', "\n  "));
    }
    Some(ExitCode::from(REFUSED))
}

/// The commands that test a pass further: what its claims miss, and runs of every length.
fn further(inv: &Invocation, explorer: &str, result: &Outcome, report: &ClaimReport) -> Vec<(String, &'static str)> {
    let whole = inv.variants.is_empty() && inv.spec.is_none() && inv.module.is_none() && inv.trace.is_none();
    if result.status != "pass" || explorer != "local" || !whole || inv.file.extension().is_none_or(|e| e != "dg") {
        return Vec::new();
    }
    let command = |name: &str| {
        let mut args = vec!["danger".into(), name.into(), inv.file.to_string_lossy().into_owned()];
        args.extend(inv.model.iter().flat_map(|m| ["--model".to_owned(), m.clone()]));
        command_text(&args)
    };
    let mut out = vec![(command("audit"), "finds bugs that these claims would miss")];
    if report.rows().iter().any(|r| matches!(r.claim.status, Status::Checked { .. })) {
        out.push((command("prove"), "looks for a proof that covers runs of every length"));
    }
    out
}

fn analysis_json(inv: &Invocation, analysis: Option<&crate::formal::Analysis>) -> Result<String, String> {
    let Some(analysis) = analysis else { return Ok(String::new()) };
    if inv.prove {
        analysis.ensure_current()?;
    }
    let name = if inv.prove { "proof" } else { "formal" };
    Ok(if inv.json { format!(",\"{name}\":{}", analysis.report.to_json()) } else { String::new() })
}

pub(crate) fn checked_model(
    inv: &Invocation,
    explorer: &str,
    mut output: ExploreOutput,
    analysis: Option<&crate::formal::Analysis>,
) -> ExitCode {
    let shown = !inv.json && explorer == "local" && inv.trace.is_none();
    let result = Outcome::for_run(inv, explorer, &mut output);
    // Induction cannot stand in for an explorer that returned no verdict.
    if inv.prove && output.exit_code == 0 && result.status == "error" && output.report.is_none() {
        error("--prove: the explorer exited successfully without a passing verdict");
        return ExitCode::from(INVALID);
    }
    let details = match analysis_json(inv, analysis) {
        Ok(field) => field,
        Err(message) => {
            error(&message);
            return ExitCode::from(INVALID);
        }
    };
    let further = output.report.as_ref().map_or_else(Vec::new, |report| further(inv, explorer, &result, report));
    if let Some(receipt_path) = &inv.receipt {
        let mut claims = Vec::new();
        let (mut settled, mut open, mut broken) = (0usize, 0usize, 0usize);
        let mut scopes = std::collections::BTreeSet::new();
        if let Some(report) = &output.report {
            for row in report.rows() {
                let c = &row.claim;
                let scope_str = match &c.status {
                    danger_rt::claims::Status::Proved { scope, .. }
                    | danger_rt::claims::Status::Checked { scope } => scope.slug().to_owned(),
                    _ => "none".to_owned(),
                };
                if scope_str != "none" {
                    scopes.insert(scope_str.clone());
                }
                match row.outcome {
                    danger_rt::claims::Outcome::Settled | danger_rt::claims::Outcome::Accepted => settled += 1,
                    danger_rt::claims::Outcome::Undecided => open += 1,
                    danger_rt::claims::Outcome::Broken => broken += 1,
                }
                claims.push(super::receipt::ClaimSummary {
                    id: c.id.clone(),
                    kind: c.kind.slug().to_owned(),
                    status: c.status.slug().to_owned(),
                    scope: scope_str,
                });
            }
        }
        let scope = if scopes.is_empty() {
            "none".to_owned()
        } else {
            scopes.into_iter().collect::<Vec<_>>().join("+")
        };
        let r_input = super::receipt::ReceiptInput {
            command: "check".into(),
            input_path: inv.file.clone(),
            second_solver: None,
            antt_audit: super::receipt::AnttAudit { axioms: 0, proof_holes: 0, unproved: open + broken },
            claims,
            settled,
            open,
            broken,
            scope,
            exit_code: result.code,
            arm64_validate_digest: None,
            relink_deterministic: None,
            limits: Vec::new(),
        };
        if let Err(msg) = super::receipt::write(receipt_path, &r_input) {
            error(&msg);
            return ExitCode::from(INVALID);
        }
    }
    if inv.json {
        let commands: Vec<String> = further.into_iter().map(|(command, _)| command).collect();
        super::brief::emit(&format!("{{\"version\":1,\"command\":\"check\",\"input\":{},\"explorer\":{},\"variants\":[{}],\"model\":{},\"module\":{},\"spec\":{},\"trace\":{},\"fine\":{},\"options\":[{}],{}{details},\"next\":[{}] }}",
            quoted(&inv.file.to_string_lossy()),quoted(explorer),list(&inv.variants),string(inv.model.as_deref()),string(inv.module.as_deref()),string(inv.spec.as_deref()),string(inv.trace.as_ref().map(|p| p.to_string_lossy()).as_deref()),inv.fine,list(&inv.passthrough),result.json(&output,true),list(&commands)));
        return ExitCode::from(result.code);
    }
    match &output.report {
        Some(report) => {
            if !shown {
                // One RESULT line speaks for the whole run, so the explorer's own gives way.
                for line in output.stdout.lines().filter(|l| !l.starts_with("RESULT: ")) {
                    println!("{line}");
                }
            }
            print!("{}", report.text());
            println!("\n{}", result.summary(report));
            for (command, what) in &further {
                println!("  next: {command}  ({what})");
            }
        }
        None if !shown => print!("{}", output.stdout),
        None => {}
    }
    if let Some(reason) = interrupted(output.exit_code) {
        eprintln!("danger: {reason}");
    } else if output.report.is_none() && result.status == "error" {
        eprintln!("error: the explorer ended without an answer (exit code {})", output.exit_code);
    }
    ExitCode::from(result.code)
}

/// A transient status line only on an interactive terminal. Captured
/// output and JSON must contain completed results only.
pub(crate) struct Progress(pub bool);
impl Drop for Progress {
    fn drop(&mut self) {
        if self.0 {
            eprint!("\r\x1b[2K");
        }
    }
}

pub(crate) struct Report<'a> {
    inv: &'a Invocation,
    explorer: &'static str,
    /// The models that the MIR explorer runs where others run locally.
    in_package: Vec<String>,
    color: bool,
    results: Vec<String>,
    total: usize,
    failed: usize,
    missing_verdicts: usize,
    pub skipped: usize,
    pub deferred: usize,
    /// The worst exit code of a case that did not match.
    /// What the claims of a single file fail to notice.
    audit: Option<crate::audit::report::Short>,
    exit: u8,
}

impl<'a> Report<'a> {
    pub fn start(inv: &'a Invocation, explorer: &'static str) -> Self {
        let color = std::io::stdout().is_terminal()
            && std::env::var_os("NO_COLOR").is_none()
            && std::env::var_os("TERM").is_none_or(|t| t != "dumb");
        if !inv.json {
            let engine = if explorer == "mir" {
                "MIR explorer"
            } else if explorer == "mixed" {
                "local checker, and the MIR explorer for models that need their package"
            } else if crate::cargo::manifest_of(&inv.file).is_some() {
                "standalone .dg files, without Cargo dependencies"
            } else {
                "local checker"
            };
            let action = if inv.list { "Test plan for" } else { "Testing" };
            if inv.command == "test" {
                println!("{action} {}  ({engine})", inv.file.display());
            }
        }
        Self {
            inv,
            explorer,
            in_package: Vec::new(),
            color,
            results: Vec::new(),
            total: 0,
            failed: 0,
            missing_verdicts: 0,
            skipped: 0,
            deferred: 0,
            audit: None,
            exit: 0,
        }
    }

    /// Names the models that the MIR explorer runs, where a package has both kinds.
    pub fn in_package(&mut self, modules: &[(String, std::path::PathBuf)]) {
        self.in_package = modules.iter().map(|(name, _)| crate::cargo::models::label(name).to_owned()).collect();
    }

    fn explorer_of(&self, module: Option<&str>) -> &'static str {
        match self.explorer {
            "mixed" if module.is_some_and(|m| self.in_package.iter().any(|p| p == m)) => "mir",
            "mixed" => "local",
            one => one,
        }
    }

    // Assemble argv directly, without flattening paths and options into a shell string.
    fn replay(&self, module: Option<&str>, case: &Case) -> Vec<String> {
        let inv = self.inv;
        let mut args = vec![
            "danger".into(),
            "check".into(),
            inv.file.to_string_lossy().into_owned(),
        ];
        if self.explorer_of(module) == "mir" {
            args.extend(["--explorer".into(), "mir".into()]);
        } else if module.is_some() {
            args.extend(["--explorer".into(), "local".into()]);
        }
        proof_args(&mut args, inv);
        if case.mode == "fine" || (case.spec.is_some() && inv.fine) {
            args.push("--fine".into());
        }
        if inv.lib {
            args.push("--lib".into());
        }
        args.extend(inv.selection.arguments());
        for (flag, value) in [
            ("--module", module),
            ("--model", case.model.as_deref()),
            ("--spec", case.spec.as_deref()),
            ("--bin", inv.bin.as_deref()),
        ] {
            if let Some(value) = value {
                args.extend([flag.into(), value.into()]);
            }
        }
        for variant in &case.variants {
            args.extend(["--variant".into(), variant.clone()]);
        }
        if !inv.passthrough.is_empty() {
            args.push("--".into());
            args.extend(inv.passthrough.iter().cloned());
        }
        args
    }

    fn fields(&self, module: Option<&str>, case: &Case) -> String {
        format!("\"module\":{},\"mode\":{},\"variants\":[{}],\"model\":{},\"spec\":{},\"expected\":{},\"replay\":[{}]",
            string(module),quoted(case.mode),list(&case.variants),string(case.model.as_deref()),string(case.spec.as_deref()),
            quoted(&case.expected.to_string()),list(&self.replay(module,case)))
    }

    /// A default run has no expected failures. Report every module, including
    /// setup errors, without losing counterexamples from earlier modules.
    pub fn begin_defaults(&self, total: usize) {
        let inv = self.inv;
        let mode = if inv.fine { "fine" } else { "coarse" };
        if !inv.json {
            println!("Checking {total} models  ·  default variants  ·  {mode} steps");
            match self.explorer {
                "local" => println!("Running each model locally. This checks its schedules in isolation.\n"),
                "mir" => println!("Running each model in its Cargo package with the MIR explorer.\n"),
                _ => println!("Running each model locally, except those that need their package: the MIR explorer runs {}.\n", self.in_package.join(", ")),
            }
        }
    }

    pub fn defaults(
        mut self,
        modules: &[(String, std::path::PathBuf)],
        analysis: Option<&crate::formal::Analysis>,
        mut run: impl FnMut(&str, &std::path::Path) -> Result<ExploreOutput, String>,
    ) -> ExitCode {
        let inv = self.inv;
        let local = self.explorer == "local";
        let mode = if inv.fine { "fine" } else { "coarse" };
        let case = Case {
            mode,
            variants: Vec::new(),
            model: None,
            spec: None,
            expected: Verdict::Pass,
        };
        let total = modules.len();
        let short = !inv.json && crate::cargo::models::current_package(&inv.file);
        let mut status = "pass";
        let mut exit = 0u8;
        let mut passed = 0;
        let mut complete = true;
        for (module, path) in modules {
            let name = crate::cargo::models::label(module);
            let progress = Progress(
                self.color && std::io::stderr().is_terminal() && !inv.json && !inv.verbose,
            );
            if progress.0 {
                eprint!("  Checking {name}");
            }
            let started = std::time::Instant::now();
            let refusal = analysis.and_then(|a| a.failure(inv.strict, Some(name)));
            let run_result = match &refusal {
                Some(failure) => Err(failure.clone()),
                None => run(module, path),
            };
            let mut output = run_result.unwrap_or_else(|message| ExploreOutput {
                exit_code: INVALID.into(),
                stdout: String::new(),
                stderr: message,
                report: None,
            });
            let elapsed = started.elapsed();
            drop(progress);
            let mut outcome = Outcome::for_run(inv, self.explorer_of(Some(name)), &mut output);
            let ok = outcome.verdict == Some(Verdict::Pass);
            passed += usize::from(ok);
            complete &= outcome.verdict.is_some();
            if outcome.status == "replayed" {
                // A replay answers for the picks it took, and a package needs a search.
                outcome.code = 2;
            }
            if refusal.is_some() {
                (outcome.status, outcome.code) = ("refused", REFUSED);
            }
            if worse(exit, outcome.code) != exit {
                status = if outcome.status == "replayed" { "incomplete" } else { outcome.status };
                exit = outcome.code;
            }
            let mut replay = self.replay(Some(name), &case);
            if inv.json {
                self.results.push(format!(
                    "{{\"module\":{},\"mode\":{},\"elapsed_ms\":{},\"replay\":[{}],{}}}",
                    quoted(name),
                    quoted(mode),
                    elapsed.as_millis(),
                    list(&replay),
                    outcome.json(&output, !ok)
                ));
                continue;
            }
            let mark = match outcome.status {
                "pass" => "PASS",
                "fail" => "FAIL",
                "refused" => "REFUSED",
                "incomplete" => "INCOMPLETE",
                "vacuous" => "VACUOUS",
                "replayed" => "REPLAYED",
                _ => "ERROR",
            };
            let states = outcome
                .states
                .map_or(String::new(), |n| format!("  {n} states"));
            let timing = if inv.verbose {
                format!("  {:.2}s", elapsed.as_secs_f64())
            } else {
                String::new()
            };
            let color = if self.color {
                if ok {
                    "\x1b[32m"
                } else {
                    "\x1b[31m"
                }
            } else {
                ""
            };
            let reset = if self.color { "\x1b[0m" } else { "" };
            println!("  {color}{mark}{reset}  {name}{states}{timing}");
            if !ok {
                // At the state limit MIR calls its path to the newest state a
                // counterexample. It hasn't found a failing schedule.
                if outcome.retry_limit.is_none() || inv.verbose {
                    for line in output
                        .stdout
                        .lines()
                        .chain(output.stderr.lines())
                        .filter(|s| !s.trim().is_empty())
                    {
                        println!("        {line}");
                    }
                }
                if let Some(report) = &output.report {
                    for line in report.text().lines().filter(|l| !l.is_empty()) {
                        println!("        {line}");
                    }
                }
                if let Some(reason) = interrupted(output.exit_code) {
                    println!("        {reason}");
                }
                if short {
                    replay.remove(2);
                }
                println!("        {}", replay_hint(replay, outcome.retry_limit));
            }
        }
        let failed = total - passed;
        let details = match analysis_json(inv, analysis) {
            Ok(field) => field,
            Err(message) => {
                error(&message);
                return ExitCode::from(INVALID);
            }
        };
        if inv.json {
            let verdict = if exit == 0 { Some("pass") } else { None };
            super::brief::emit(&format!("{{\"version\":1,\"command\":\"check\",\"kind\":\"model_checks\",\"input\":{},\"explorer\":{},\"outcome\":{},\"verdict\":{},\"states\":null,\"exit_code\":{exit},\"passed\":{passed},\"failed\":{failed},\"complete\":{complete},\"results\":[{}]{details}}}",
                quoted(&inv.file.to_string_lossy()),quoted(self.explorer),quoted(status),string(verdict),self.results.join(",")));
        } else {
            println!("\n{passed} of {total} models passed within the checked bounds.");
            if exit == 0 {
                let path = if short {
                    String::new()
                } else {
                    format!(
                        " {}",
                        command_text(&[inv.file.to_string_lossy().into_owned()])
                    )
                };
                let explorer = if inv.explorer.is_some() {
                    format!(" --explorer {}", self.explorer)
                } else {
                    String::new()
                };
                println!(
                    "Run `danger test{path}{explorer}` to check expected results for each variant."
                );
                if local {
                    println!("Run `danger check{path} --cargo` to type-check the Rust package.");
                }
            }
        }
        ExitCode::from(exit)
    }

    pub fn plan(&mut self, module: Option<&str>, case: &Case) {
        self.total += 1;
        if self.inv.json {
            self.results
                .push(format!("{{{}}}", self.fields(module, case)));
        } else {
            println!(
                "  {}  →  {}",
                command_text(&self.replay(module, case)),
                case.expected
            );
        }
    }

    pub fn batch(
        &mut self,
        module: Option<&str>,
        cases: &[Case],
        check: impl FnOnce() -> Result<crate::backend::CheckResults, String>,
    ) -> Result<(), String> {
        let active = self.color && std::io::stderr().is_terminal() && !self.inv.json;
        let progress = Progress(active);
        if active {
            eprint!(
                "  Checking {} expectations with the MIR explorer",
                cases.len()
            );
        }
        let outputs = check()?;
        drop(progress);
        for (case, (output, elapsed)) in cases.iter().zip(outputs) {
            self.record(module, case, output, elapsed);
        }
        Ok(())
    }

    /// Whether somebody watches the status line.
    pub fn watched(&self) -> bool {
        self.color && std::io::stderr().is_terminal() && !self.inv.json && !self.inv.verbose
    }

    pub fn checking(&self, case: &Case) -> Progress {
        let active = self.watched();
        if active {
            eprint!("  Checking {}  {}", case.describe(), case.mode);
        }
        Progress(active)
    }

    pub fn record(
        &mut self,
        module: Option<&str>,
        case: &Case,
        mut output: ExploreOutput,
        elapsed: Duration,
    ) {
        let outcome = Outcome::for_run(self.inv, self.explorer_of(module), &mut output);
        let mut outcome = outcome;
        if let (Verdict::Proved { claim, every_size, given }, Some(report)) = (&case.expected, &output.report) {
            // The search may still be open, but it must not have found a failure.
            let exact = |(g, all): (&std::collections::BTreeSet<String>, bool)| {
                (all || !every_size) && g.iter().eq(given.iter().collect::<std::collections::BTreeSet<_>>())
            };
            if report.overall() != Overall::Broken && report.proofs(claim).any(exact) {
                outcome.verdict = Some(case.expected.clone());
            }
        }
        // `unproved CLAIM`: the prover answered, and has no proof of the claim, on any facts.
        if let (Verdict::Unproved(claim), Some(report)) = (&case.expected, &output.report) {
            if report.refuted(claim) {
                outcome.verdict = Some(case.expected.clone());
            }
        }
        // The run's own verdict is the first failure. The search goes on, so the report has the rest.
        let broken = output.report.as_ref().map(|r| r.broken()).unwrap_or_default();
        let mut unbroken = Vec::new();
        if let (Verdict::Violates(named), Some(Verdict::Violates(first))) = (&case.expected, &outcome.verdict) {
            if first.iter().all(|f| named.contains(f)) {
                unbroken = named.iter().filter(|n| !first.contains(n) && !broken.contains(n)).cloned().collect();
                if unbroken.is_empty() {
                    outcome.verdict = Some(case.expected.clone());
                }
            }
        }
        let ok = outcome.verdict.as_ref() == Some(&case.expected);
        self.total += 1;
        if !ok {
            self.failed += 1;
            // A case that passes where a failure was expected is a broken expectation.
            self.exit = worse(self.exit, if outcome.code == 0 { 1 } else { outcome.code });
        }
        if outcome.verdict.is_none() {
            self.missing_verdicts += 1;
        }
        if self.inv.json {
            self.results.push(format!(
                "{{{},\"matched\":{ok},\"elapsed_ms\":{},{} }}",
                self.fields(module, case),
                elapsed.as_millis(),
                outcome.json(&output, !ok)
            ));
            return;
        }
        let mark = match (ok, self.color) {
            (true, true) => "\x1b[32mok\x1b[0m",
            (true, false) => "ok",
            (false, true) => "\x1b[31mFAIL\x1b[0m",
            (false, false) => "FAIL",
        };
        let mut name = case.describe();
        if let Some(module) = module {
            name = format!("{module}  {name}");
        }
        let mode = if case.spec.is_some() { "" } else { case.mode };
        let actual = outcome
            .verdict
            .map(|v| v.to_string())
            .unwrap_or_else(|| outcome.status.into());
        let verdict = if ok {
            actual
        } else {
            format!("expected {}, got {actual}", case.expected)
        };
        let states = outcome
            .states
            .map_or_else(String::new, |n| format!("  {n} states"));
        let timing = if self.inv.verbose {
            format!("  {:.2}s", elapsed.as_secs_f64())
        } else {
            String::new()
        };
        println!("  {mark}  {name:<12}  {mode:<6}  {verdict}{states}{timing}");
        if !ok {
            for name in &unbroken {
                println!("    No run that this search made breaks `{name}`.");
            }
            if outcome.retry_limit.is_none() || self.inv.verbose {
                let combined = format!("{}\n{}", output.stdout.trim_end(), output.stderr.trim_end());
                for line in excerpt(&combined) {
                    println!("    | {line}");
                }
            }
            if let Some(report) = output.report.as_ref().filter(|_| outcome.status != "pass") {
                for line in report.text().lines().filter(|l| !l.is_empty()) {
                    println!("    {line}");
                }
            }
            if let Some(reason) = interrupted(output.exit_code) {
                println!("    {reason}");
            }
            println!(
                "    {}",
                replay_hint(self.replay(module, case), outcome.retry_limit)
            );
        }
    }

    /// Whether every case ran and matched, so that what is left to ask is what the claims say.
    pub fn matched(&self) -> bool {
        !self.inv.list && self.total > 0 && self.failed == 0
    }

    pub fn audit(&mut self, audit: Option<crate::audit::report::Short>) {
        self.audit = audit;
    }

    pub fn finish(self) -> ExitCode {
        let semantic_digest = crate::digest::semantic_file(&self.inv.file);
        let semantic_json = semantic_digest.as_deref().map_or_else(|| "null".into(), quoted);
        if self.inv.list {
            if self.inv.json {
                super::brief::emit(&format!("{{\"version\":1,\"command\":\"test\",\"input\":{},\"semantic_digest\":{semantic_json},\"explorer\":{},\"outcome\":\"planned\",\"exit_code\":0,\"planned\":{},\"skipped\":{},\"deferred\":{},\"cases\":[{}]}}",
                    quoted(&self.inv.file.to_string_lossy()),quoted(self.explorer),self.total,self.skipped,self.deferred,self.results.join(",")));
            } else {
                println!(
                    "{} planned, {} skipped, {} deferred. No checks were run.",
                    self.total, self.skipped, self.deferred
                );
            }
            return ExitCode::SUCCESS;
        }
        let passed = self.total - self.failed;
        let complete = self.missing_verdicts == 0 && self.skipped == 0 && self.deferred == 0;
        if self.inv.json {
            super::brief::emit(&format!("{{\"version\":1,\"command\":\"test\",\"input\":{},\"semantic_digest\":{semantic_json},\"explorer\":{},\"outcome\":{},\"exit_code\":{},\"passed\":{passed},\"failed\":{},\"skipped\":{},\"deferred\":{},\"complete\":{complete},\"audit\":{},\"results\":[{}]}}",
                quoted(&self.inv.file.to_string_lossy()),quoted(self.explorer),quoted(test_outcome(self.exit)),self.exit,self.failed,self.skipped,self.deferred,
                self.audit.as_ref().map_or("null", |a| a.json.as_str()),self.results.join(",")));
        } else {
            let mut summary = format!("{passed} matched, {} failed", self.failed);
            if self.skipped > 0 {
                summary.push_str(&format!(", {} skipped by --quick", self.skipped));
            }
            if self.deferred > 0 {
                summary.push_str(&format!(", {} deferred", self.deferred));
            }
            if let Some(audit) = self.audit.as_ref().filter(|a| !a.text.is_empty()) {
                println!("{}", audit.text);
            }
            println!("{summary}");
            if self.deferred > 0 {
                println!("{}", unwind_notice(self.inv));
            }
        }
        if let Some(receipt_path) = &self.inv.receipt {
            let r_input = super::receipt::ReceiptInput {
                command: "test".into(),
                input_path: self.inv.file.clone(),
                second_solver: None,
                antt_audit: super::receipt::AnttAudit {
                    axioms: 0,
                    proof_holes: 0,
                    unproved: self.failed + self.skipped + self.deferred,
                },
                claims: Vec::new(),
                settled: passed,
                open: self.skipped + self.deferred,
                broken: self.failed,
                scope: if complete { "all expectations".into() } else { "partial expectations".into() },
                exit_code: self.exit,
                arm64_validate_digest: None,
                relink_deterministic: None,
                limits: Vec::new(),
            };
            if let Err(msg) = super::receipt::write(receipt_path, &r_input) {
                error(&msg);
                return ExitCode::from(INVALID);
            }
        }
        ExitCode::from(self.exit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_failures_keep_the_diagnostic_and_the_summary() {
        assert_eq!(excerpt("\nreason\n\nresult\n"), ["reason", "result"]);
        let output = format!("reason\n{}result", "line\n".repeat(14));
        let kept = excerpt(&output);
        assert_eq!(kept[0], "reason");
        assert_eq!(kept[3], "…");
        assert_eq!(kept.last(), Some(&"result"));
    }

    #[test]
    fn only_a_state_cutoff_suggests_a_larger_limit() {
        let retry = |text: &str| {
            Outcome::read(&ExploreOutput {
                exit_code: 1,
                stdout: text.into(),
                stderr: String::new(),
                report: None,
            })
            .retry_limit
        };
        assert_eq!(
            retry("stopped after 200001 states; the newest is reached by\nRESULT: INCOMPLETE, 200001 states"),
            Some(262144)
        );
        assert_eq!(
            retry("stopped after 32 states, the bound that --max-states sets\nRESULT: INCOMPLETE, 32 states"),
            Some(64)
        );
        assert_eq!(
            retry("stopped after 2 states, the bound that --max-states sets\nRESULT: INCOMPLETE, the state bound was reached (0.1s)"),
            Some(4)
        );
        for reason in [
            "stopped after the script's 10 picks",
            "explored 100 distinct states, every run with at most 4 preemptions",
        ] {
            assert_eq!(
                retry(&format!("{reason}\nRESULT: INCOMPLETE, 100 states")),
                None
            );
        }
    }

    #[test]
    fn retry_preserves_other_options_and_replaces_the_limit_once() {
        let args = [
            "danger",
            "check",
            "my crate",
            "--module",
            "queue",
            "--",
            "--max-states=2",
            "--depth-first",
            "--max-states",
            "9",
        ]
        .map(String::from)
        .to_vec();
        let exact = replay_hint(args.clone(), None);
        assert!(exact.ends_with("--max-states=2 --depth-first --max-states 9"));
        let retry = replay_hint(args, Some(16));
        assert!(
            retry.ends_with(
                "danger check 'my crate' --module queue --max-states 16 -- --depth-first"
            ),
            "{retry}"
        );
    }

    #[test]
    fn unwind_barriers_are_distinct_from_panics_and_interpreter_faults() {
        let read = |reason: &str| {
            Outcome::read(&ExploreOutput {
            exit_code: 1,
            stdout: format!("{reason}\nCounterexample:\ndanger: expect barrier\npanicked at handler.dg:3:5\nRESULT: FAIL, 5 states"),
            stderr: String::new(),
            report: None,
        })
        };
        let abort = "the run aborted (UserAbort), as a failed assertion or a panic does";
        let barrier = read(&format!(
            "{abort}; a panic aborts at a barrier: a linear value is live at the call"
        ));
        assert_eq!(barrier.verdict, Some(Verdict::Barrier));
        assert_eq!(read(abort).verdict, Some(Verdict::Assertion));
        let fault = read("the run faulted: MisplacedCheck");
        assert_eq!(fault.status, "error");
        assert_eq!(fault.verdict, None);
    }

    #[test]
    fn incomplete_or_failed_tool_never_counts_as_an_expected_violation() {
        for (code, text) in [
            (1, "thread 'main' panicked at compiler.rs"),
            (1, "RESULT: PASS, 10 states"),
            (1, "Replay:\nRESULT: REPLAYED, 0 states"),
            (1, "BARRIER ABORT: linear value\nRESULT: INCOMPLETE"),
            (0, "INVARIANT VIOLATED: `foo`\nRESULT: FAIL"),
            (2, "ASSERTION FAILED\nRESULT: INCOMPLETE, 23 states"),
            (1, "RESULT: PASS\nRESULT: INCOMPLETE, 1 states"),
        ] {
            let out = ExploreOutput {
                exit_code: code,
                stdout: text.into(),
                stderr: "".into(),
                report: None,
            };
            assert_eq!(Outcome::read(&out).verdict, None);
        }
    }
}
