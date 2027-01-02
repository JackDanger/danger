//! `danger prove`: finds the facts that a proof needs and keeps them, or tries the ones it is given.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use std::collections::{BTreeMap, BTreeSet};

use danger_rt::claims::{Claims, Kind, Outcome, Status};

use super::super::{alongside, entire, races, relates_weak, stated, Effort, Fate, Halt, Job, Offer, Report, BUDGET, OFFERING, REDUCING};
use super::clause::general::{general, Reach, Set};
use super::super::solver::recent;
use super::settled::Settled;
use super::{BUILT_IN, beside, clause, package, searched, sorted, trail, write, Block, Book, ByClaim, Fact, Seeds};
use super::super::solver::scale;
use super::super::solver::second::{self, Replayed, Second};
use crate::cli::brief;
use crate::ast::{Only, Program, Temporal};
use crate::cli::quoted;
use crate::formal::{claims, translation_val, unbounded, Finding, Severity};

const USAGE: &str = "usage: danger prove FOLDER [--check] [--fresh] [--protect-specs REF] [--json | --brief | --sarif], danger prove --compare LEFT RIGHT [--json | --brief | --sarif], or danger prove FILE.dg|FILE.rs [--spec NAME] [--try 'FACT']... [--variant NAME]... [--model NAME] [--check] [--certificate] [--solver PROGRAM] [--dual-kernel] [--fresh] [--cases [--no-split]] [--only CLAIM [--assume LEMMA]...] [--protect-specs REF] [--receipt FILE] [--timeout SECS] [--json | --brief | --sarif]";

/// How many characters of a reason the list of unproved claims keeps.
const MOST_REASON: usize = 160;

pub const SETTLED: u8 = 0;
pub const BROKEN: u8 = 1;
pub const UNDECIDED: u8 = 2;
pub const REFUSED: u8 = 3;
pub const INVALID: u8 = 4;

#[derive(Clone, Default)]
struct Request {
    file: PathBuf,
    tries: Vec<Fact>,
    variants: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
    check: bool,
    /// Export or verify a self-contained RUP certificate (`FILE.rs.alethe`).
    certificate: bool,
    /// Another solver that has to agree with every step of the proof.
    solver: Option<String>,
    /// Independently recheck AnTT proofs with `antt-core` (fail closed if missing or rejected).
    dual_kernel: bool,
    fresh: bool,
    /// Prove a spec case by case, as `split on` does.
    cases: bool,
    /// Leave the cases that z3 gives up on as they are, not split.
    no_split: bool,
    /// Prove only these claims, built-in ones too, with the lemmas of `assume`, which this run proves
    /// as well.
    only: Vec<String>,
    assume: Vec<String>,
    protect_specs: Option<String>,
    receipt: Option<PathBuf>,
    json: bool,
    /// The work that may go into the suggested facts before the whole search starts from them.
    offering: u64,
    /// `--timeout SECS` (or `DANGER_PROVE_TIMEOUT`): give up then, with a verdict.
    timeout: Option<u64>,
}

/// ` --spec NAME` when this command proves a spec.
fn spec_flag() -> String {
    super::SPEC.get().map_or_else(String::new, |s| format!(" --spec {s}"))
}

/// The command that tries `facts` together on the program at `path`.
pub fn try_line(path: &Path, variants: &[String], model: Option<&str>, facts: &[&str]) -> String {
    let variants: String = variants.iter().map(|v| format!(" --variant {v}")).chain(model.map(|m| format!(" --model {m}"))).collect();
    let path = if path.as_os_str().is_empty() { Path::new("FILE.dg") } else { path };
    let tries: String = facts.iter().map(|f| format!(" --try '{}'", f.replace('\'', "'\\''"))).collect();
    format!("danger prove {}{}{variants}{tries}", path.display(), spec_flag())
}

/// The command that searches the runs of the program at `path` for a broken claim.
pub fn check_line(path: &Path, variants: &[String], model: Option<&str>) -> String {
    let variants: String = variants.iter().map(|v| format!(" --variant {v}")).chain(model.map(|m| format!(" --model {m}"))).collect();
    let path = if path.as_os_str().is_empty() { Path::new("FILE.dg") } else { path };
    format!("danger check {}{}{variants}", path.display(), spec_flag())
}

/// The request for every model of a folder, if the arguments are one.
fn every(args: &[OsString]) -> Option<package::Request> {
    let has = |name: &str| args.iter().any(|a| a == name);
    let mut protect_specs = None;
    let mut paths = Vec::new();
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let s = arg.to_str()?;
        match s {
            "--check" | "--fresh" | "--json" | "--brief" | "--sarif" => {}
            "--protect-specs" => {
                protect_specs = Some(iter.next()?.to_str()?.to_owned());
            }
            _ if s.starts_with('-') => return None,
            _ => paths.push(arg),
        }
    }
    let [path] = paths[..] else { return None };
    let folder = package::folder(Path::new(path)).filter(|_| !(has("--check") && has("--fresh")))?;
    Some(package::Request {
        folder,
        check: has("--check"),
        fresh: has("--fresh"),
        protect_specs,
        json: has("--json") || has("--brief") || has("--sarif"),
    })
}

fn parse(args: &[OsString]) -> Result<Request, String> {
    let mut out = Request { offering: OFFERING, ..Request::default() };
    let mut args = args.iter().map(|a| a.to_str().ok_or("arguments must be UTF-8"));
    while let Some(arg) = args.next() {
        let arg = arg?;
        let mut value = |what: &str| args.next().transpose()?.map(str::to_owned).ok_or(format!("{arg} takes {what}"));
        match arg {
            "--try" => {
                let text = value("a fact")?;
                let fact = Fact::parse(&text).map_err(|why| format!("--try '{text}': {why}"))?;
                out.tries.push(Fact { tried: true, ..fact });
            }
            "--variant" => out.variants.push(value("a name")?),
            "--model" => out.model = Some(value("a name")?),
            "--spec" => out.spec = Some(value("a name")?),
            "--check" => out.check = true,
            "--certificate" => out.certificate = true,
            "--solver" => out.solver = Some(value("a program, such as cvc5")?),
            "--dual-kernel" => out.dual_kernel = true,
            "--fresh" => out.fresh = true,
            "--cases" => out.cases = true,
            "--no-split" => out.no_split = true,
            "--only" => out.only.push(value("a claim")?),
            "--assume" => out.assume.push(value("a lemma")?),
            "--protect-specs" => out.protect_specs = Some(value("a git ref")?),
            "--receipt" => out.receipt = Some(PathBuf::from(value("a file path")?)),
            "--json" | "--brief" | "--sarif" => out.json = true,
            "--timeout" => {
                let text = value("a number of seconds")?;
                out.timeout = Some(text.parse().ok().filter(|n: &u64| *n > 0).ok_or(format!("--timeout takes a positive number of seconds, not `{text}`"))?);
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`. {USAGE}")),
            _ if out.file.as_os_str().is_empty() => out.file = PathBuf::from(arg),
            _ => return Err(format!("one file at a time. {USAGE}")),
        }
    }
    let is_rs = out.file.extension().is_some_and(|e| e == "rs");
    if out.file.extension().is_none_or(|e| !matches!(e.to_str(), Some("dg" | "rs"))) {
        return Err(USAGE.into());
    }
    if !out.assume.is_empty() && out.only.is_empty() {
        return Err("--assume names the lemmas of a claim that --only names".into());
    }
    if out.check && !out.only.is_empty() {
        return Err("--check reads the whole saved proof, so it takes no --only".into());
    }
    if out.check && (out.fresh || !out.tries.is_empty()) {
        return Err("--check only reads the saved proof, so it takes neither --try nor --fresh".into());
    }
    if out.certificate {
        if !is_rs {
            return Err("--certificate requires a .rs contract file".into());
        }
        if !out.only.is_empty() || !out.variants.is_empty() {
            return Err("--certificate cannot be combined with --only or --variant".into());
        }
    }
    if out.solver.is_some() && !out.check && !is_rs {
        // Allow `--solver` with `--check`, or directly on `.rs` contract files (and `.dg` contract-only files).
        let contracts_only = std::fs::read_to_string(&out.file)
            .ok()
            .and_then(|text| crate::lexer::lex(&text).ok())
            .and_then(|toks| crate::parser::parse(toks).ok())
            .is_some_and(|p| p.procs.is_empty() && p.invariants.is_empty() && p.transitions.is_empty() && super::super::contracts::has_contracts(&p));
        if !contracts_only {
            return Err("--solver replays a saved proof, so it goes with --check".into());
        }
    }
    out.variants = sorted(&out.variants);
    if out.timeout.is_none() {
        out.timeout = std::env::var("DANGER_PROVE_TIMEOUT").ok().and_then(|v| v.trim().parse().ok()).filter(|n| *n > 0);
    }
    Ok(out)
}

/// How often a proof that is still at work says so.
const HEARTBEAT: u64 = 30;

/// Says, every [`HEARTBEAT`] seconds on stderr, that the proof is still at work, and at the timeout
/// prints a verdict that names the claims left open and ends the run with exit 2: a proof never
/// hangs without a word. Z3 ends with it (`danger_rt::lifeline`).
fn watch(request: &Request) {
    let (file, spec, json, timeout) = (request.file.clone(), request.spec.clone(), request.json, request.timeout);
    let only = request.only.clone();
    let started = std::time::Instant::now();
    std::thread::spawn(move || loop {
        let left = timeout.map(|t| t.saturating_sub(started.elapsed().as_secs()));
        std::thread::sleep(std::time::Duration::from_secs(left.map_or(HEARTBEAT, |l| l.min(HEARTBEAT))));
        let spent = started.elapsed().as_secs();
        if timeout.is_some_and(|t| spent >= t) {
            let open = if only.is_empty() { claims_of(&file, spec.as_deref()) } else { only.clone() };
            let reason = format!("the proof ran out of its {spent} s (--timeout) before it settled this claim");
            let next = format!("prove one claim at a time with --only CLAIM, or give it longer with --timeout {}", spent.saturating_mul(4));
            if json {
                let open: Vec<String> =
                    open.iter().map(|c| format!("{{\"claim\":{},\"outcome\":\"undecided\",\"reason\":{},\"next\":{}}}", quoted(c), quoted(&reason), quoted(&next))).collect();
                brief::emit(&format!(
                    "{{\"version\":1,\"command\":\"prove\",\"input\":{},\"outcome\":\"undecided\",\"verdict\":\"timeout\",\"exit_code\":2,\"seconds\":{spent},\"open\":[{}]}}",
                    quoted(&file.display().to_string()),
                    open.join(",")
                ));
            } else {
                println!("UNDECIDED: danger prove ran out of its {spent} s (--timeout) with {} still open: {}", open.len(), open.join(", "));
                println!("  next: {next}");
            }
            std::process::exit(2);
        }
        let limit = timeout.map_or_else(|| " (--timeout SECS gives up then, with a verdict)".to_owned(), |t| format!(", and gives up at {t} s"));
        eprintln!("danger prove: still at work on {} after {spent} s{limit}", file.display());
    });
}

/// The claims that a proof of `file` (of `spec` in it) settles, by name, for a verdict that has no
/// findings to read them from.
fn claims_of(file: &Path, spec: Option<&str>) -> Vec<String> {
    let Some(program) = std::fs::read_to_string(file).ok().and_then(|text| crate::parsed(&text, file).ok()) else { return Vec::new() };
    match spec.and_then(|s| program.specs.iter().find(|x| x.name == s)).or_else(|| (program.procs.is_empty() && program.specs.len() == 1).then(|| &program.specs[0])) {
        Some(spec) => spec.invariants.iter().chain(&spec.lemmas).map(|i| i.name.clone()).collect(),
        None => program.invariants.iter().chain(&program.lemmas).chain(&program.transitions).map(|i| i.name.clone()).collect(),
    }
}

/// What the command found, for both ways to print it.
#[derive(Default)]
struct Answer {
    code: u8,
    cause: Option<danger_rt::claims::Cause>,
    headline: String,
    findings: Vec<Finding>,
    /// Each suggested fact, its result in one word, and the explanation.
    tries: Vec<(String, &'static str, String)>,
    /// The values of the params in the run that contradicts a suggested fact.
    runs: BTreeMap<String, Vec<(String, u64)>>,
    facts: Vec<(String, Vec<String>)>,
    added: Vec<String>,
    removed: Vec<String>,
    /// The file, if it was written.
    wrote: Option<PathBuf>,
    /// What the file is worth, for `--check` and after a proof.
    saved: Option<&'static str>,
    /// Each claim that is proved but not settled, and what its proof rests on.
    open: Vec<Open>,
    /// The claims that no proof here speaks of, such as each `property`.
    not_checked: Vec<String>,
    /// A fact to try next, which `next` includes.
    offer: Option<Offer>,
    /// Proved claims whose implication guard is unsatisfiable.
    untriggered: Vec<(String, String)>,
    /// `cover` goals that hold in no reachable state allowed by proved invariants.
    unreachable_covers: Vec<String>,
    /// Suggested `by` dependency lists for proved lemmas/invariants that omitted `by`. They take a search of their own,
    /// so they come with new facts and not with a check of saved ones.
    suggested_by: Vec<(String, String, Vec<String>)>,
    /// Declared lemmas contradicted by a counterexample state when a proof is undecided.
    contradicted_lemmas: Vec<String>,
    notes: Vec<String>,
    next: Option<String>,
}

/// A claim whose proof counts only once other claims are settled.
struct Open {
    claim: String,
    given: Vec<String>,
    why: String,
}

/// What the findings leave to say of the claims.
struct Rest {
    /// What the proof of each claim rests on.
    on: BTreeMap<String, BTreeSet<String>>,
    open: Vec<Open>,
    not_checked: Vec<String>,
}

fn rests(program: &Program, variants: &[String], findings: &[Finding]) -> Rest {
    let mut all = Claims::default();
    let mut on: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for mut claim in claims::answers(findings, program, variants) {
        claim.accepted = program.acceptances.iter().find(|a| a.claim == claim.id).map(|a| a.reason.clone());
        if let Status::Proved { given, .. } = &claim.status {
            if on.get(&claim.id).is_none_or(|known| given.len() < known.len()) {
                on.insert(claim.id.clone(), given.clone());
            }
        }
        all.add(claim);
    }
    let bounded = asked(program);
    let declared = program.invariants.iter().chain(&program.transitions).map(|c| c.name.as_str()).chain(bounded.iter().copied());
    let missing = |claim| if self::bounded(program).contains(&claim) { "no proof shows that it comes within its steps" } else { "nothing proves it" };
    let open = declared.filter(|c| all.outcome(c) >= Outcome::Undecided).map(|claim| Open {
        claim: claim.to_owned(),
        given: on.get(claim).into_iter().flatten().filter(|g| all.settled(g).is_none()).cloned().collect(),
        why: all.telling(claim).map_or_else(|| missing(claim).to_owned(), |c| c.reason.clone()),
    });
    let open = open.collect();
    let proves = |kind| matches!(kind, Kind::Invariant | Kind::Transition);
    let accepted = |id: &str| program.acceptances.iter().any(|a| a.claim == id);
    let others = crate::claims::declared(program, None).into_iter().filter(|c| !proves(c.kind) && !bounded.contains(&c.id.as_str()) && !accepted(&c.id));
    let not_checked = others.filter(|c| all.outcome(&c.id) == Outcome::Undecided).map(|c| c.id).collect();
    Rest { on, open, not_checked }
}

fn listed(claims: impl IntoIterator<Item = impl std::fmt::Display>) -> String {
    let all: Vec<String> = claims.into_iter().map(|c| format!("`{c}`")).collect();
    if all.is_empty() { "nothing".into() } else { all.join(" and ") }
}

pub fn run(args: &[OsString]) -> Result<ExitCode, String> {
    if let Some(all) = every(args) {
        return Ok(package::run(&all));
    }
    if args.iter().any(|a| a == "--compare") {
        return Ok(run_compare(args));
    }
    struct SummaryGuard;
    impl Drop for SummaryGuard {
        fn drop(&mut self) {
            if let Some(summary) = super::super::solver::trace_summary() {
                eprintln!("{summary}");
            }
        }
    }
    super::super::solver::reset_trace_stats();
    let _summary_guard = SummaryGuard;
    let mut settled = None;
    let mut receipt_ctx: Option<(PathBuf, PathBuf, Option<String>)> = None;
    let (json, answer) = match parse(args) {
        Err(why) => (args.iter().filter_map(|a| a.to_str()).any(brief::asks_for_json), Err(why)),
        Ok(request) => {
            watch(&request);
            if let Some(rp) = &request.receipt {
                receipt_ctx = Some((rp.clone(), request.file.clone(), request.solver.clone()));
            }
            if let Some(git_ref) = &request.protect_specs {
                match crate::protect_specs::check_file(&request.file, git_ref) {
                    Ok(rep) if !rep.is_ok() => {
                        return Ok(crate::protect_specs::emit_failure("prove", &request.file, &rep, request.json));
                    }
                    Ok(_) => (request.json, answer(&request, &format!("{args:?}"), &mut settled)),
                    Err(why) => (request.json, Err(why)),
                }
            } else {
                (request.json, answer(&request, &format!("{args:?}"), &mut settled))
            }
        }
    };
    recent::end();
    if let Some((code, said)) = settled.as_mut().and_then(|s| s.said.take()) {
        say(json, &said);
        return Ok(ExitCode::from(code));
    }
    let mut answer = answer.unwrap_or_else(|why| Answer { code: INVALID, headline: why, ..Answer::default() });
    if let Some(spec) = super::SPEC.get() {
        answer.in_words_of(spec);
    }
    if let Some((receipt_path, input_path, second_solver)) = receipt_ctx {
        let mut claims = Vec::new();
        let (mut settled_n, mut open_n, mut broken_n) = (0usize, 0usize, 0usize);
        for f in &answer.findings {
            let id = f
                .subject
                .as_ref()
                .map(|s| s.id.clone())
                .or_else(|| f.certificate.as_ref().map(|c| c.invariant.clone()));
            let Some(id) = id else { continue };
            let status = match f.severity {
                Severity::Pass => {
                    settled_n += 1;
                    "proved"
                }
                Severity::Error => {
                    if answer.code == BROKEN {
                        broken_n += 1;
                        "broken"
                    } else {
                        open_n += 1;
                        "unproved"
                    }
                }
                Severity::Warning => {
                    open_n += 1;
                    "unproved"
                }
                Severity::Info => continue,
            };
            claims.push(crate::cli::receipt::ClaimSummary {
                id,
                kind: f.analysis.to_owned(),
                status: status.to_owned(),
                scope: "all values".to_owned(),
            });
        }
        for o in &answer.open {
            if !claims.iter().any(|c| c.id == o.claim) {
                open_n += 1;
                claims.push(crate::cli::receipt::ClaimSummary {
                    id: o.claim.clone(),
                    kind: "claim".into(),
                    status: "open".into(),
                    scope: if o.given.is_empty() {
                        "all values".into()
                    } else {
                        format!("given {}", o.given.join(", "))
                    },
                });
            }
        }
        let scope = if answer.open.is_empty() && answer.code == SETTLED {
            "all values".into()
        } else if !answer.open.is_empty() {
            "partial proof".into()
        } else {
            "unproved".into()
        };
        let limits = answer
            .findings
            .iter()
            .filter_map(|f| f.certificate.as_ref())
            .filter(|c| !super::super::whole(c))
            .map(crate::formal::limits::ProofLimit::from_certificate)
            .collect();
        let r_input = crate::cli::receipt::ReceiptInput {
            command: "prove".into(),
            input_path,
            second_solver,
            antt_audit: crate::cli::receipt::AnttAudit {
                axioms: 0,
                proof_holes: 0,
                unproved: open_n + broken_n,
            },
            claims,
            settled: settled_n,
            open: open_n,
            broken: broken_n,
            scope,
            exit_code: answer.code,
            arm64_validate_digest: None,
            relink_deterministic: None,
            limits,
        };
        if let Err(why) = crate::cli::receipt::write(&receipt_path, &r_input) {
            eprintln!("danger: {why}");
            return Ok(ExitCode::from(INVALID));
        }
    }
    if !json && answer.code == INVALID {
        eprintln!("danger: {}", answer.headline);
        return Ok(ExitCode::from(answer.code));
    }
    let said = if json { answer.json() } else { answer.text() };
    if let Some(settled) = settled.filter(|_| matches!(answer.code, SETTLED | UNDECIDED) && answer.wrote.is_none()) {
        settled.keep(answer.code, &said);
    }
    say(json, &said);
    Ok(ExitCode::from(answer.code))
}

fn say(json: bool, said: &str) {
    if json { brief::emit(said) } else { print!("{said}") }
}

fn run_compare(args: &[OsString]) -> ExitCode {
    let mut json = false;
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut err: Option<String> = None;
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let Some(s) = arg.to_str() else {
            err = Some("arguments must be UTF-8".into());
            break;
        };
        match s {
            "--compare" => {
                match (iter.next(), iter.next()) {
                    (Some(a), Some(b)) => {
                        paths.push(PathBuf::from(a));
                        paths.push(PathBuf::from(b));
                    }
                    _ => {
                        err = Some("--compare takes two files: LEFT RIGHT".into());
                        break;
                    }
                }
            }
            "--json" | "--brief" | "--sarif" => json = true,
            _ if s.starts_with('-') => {
                err = Some(format!("unknown option `{s}` with --compare. {USAGE}"));
                break;
            }
            _ => {
                err = Some(format!("unexpected argument `{s}` with --compare. {USAGE}"));
                break;
            }
        }
    }
    let result = match err {
        Some(why) => Err(why),
        None if paths.len() != 2 => Err("--compare takes two files: LEFT RIGHT".into()),
        None => {
            let left = crate::formal::limits::ProofProfile::load(&paths[0]);
            let right = crate::formal::limits::ProofProfile::load(&paths[1]);
            left.and_then(|l| right.map(|r| crate::formal::limits::compare(&l, &r)))
        }
    };
    match result {
        Ok(report) => {
            let code = if report.compatible { SETTLED } else { BROKEN };
            if json {
                brief::emit(&crate::formal::limits::render_json(&report));
            } else {
                print!("{}", crate::formal::limits::render_text(&report));
            }
            ExitCode::from(code)
        }
        Err(why) => {
            if json {
                brief::emit(&format!(
                    "{{\"version\":1,\"command\":\"prove\",\"mode\":\"compare\",\"outcome\":\"error\",\"exit_code\":{INVALID},\"error\":{}}}",
                    quoted(&why)
                ));
            } else {
                eprintln!("danger: {why}");
            }
            ExitCode::from(INVALID)
        }
    }
}

/// Decides, unless `settled` is left with what the same command said before.
fn answer(request: &Request, options: &str, settled: &mut Option<Settled>) -> Result<Answer, String> {
    let is_rs = request.file.extension().is_some_and(|e| e == "rs");
    if is_rs {
        return answer_contracts_file(request);
    }
    let mut source = crate::Source::load(&request.file)?;
    source.quiet_stderr = request.json;
    if let Some(r) = &source.program.restarts {
        return Err(format!("{}:{}: `restarts` is checked by `danger check` and `danger test`; no proof models a restart yet", request.file.display(), r.line));
    }
    source.validate_case(&request.variants, request.model.as_deref(), request.spec.as_deref())?;
    if let Some(r) = request.spec.as_deref().and_then(|name| source.program.spec_refinements.iter().find(|r| r.from.as_deref() == Some(name))) {
        return Ok(Answer {
            code: REFUSED,
            headline: format!("{}:{}: `refines {} from {}` is checked by `danger check --spec {}`; no proof covers a spec that refines another spec yet", request.file.display(), r.line, r.spec, r.from.as_deref().unwrap_or_default(), r.from.as_deref().unwrap_or_default()),
            next: Some(format!("danger check {} --spec {}", request.file.display(), r.from.as_deref().unwrap_or_default())),
            ..Answer::default()
        });
    }
    // A spec is lowered into processes and invariants only below, so a file whose spec calls contracted functions
    // still has none here: it is not a contracts-only file. Its contracts are proved first, then the spec's claims
    // with them as summaries (contracts::with_proved).
    if source.program.procs.is_empty()
        && source.program.invariants.is_empty()
        && source.program.transitions.is_empty()
        && source.program.specs.is_empty()
        && super::super::contracts::has_contracts(&source.program)
    {
        return answer_contracts_program(request, &source.stem, &source.program);
    }
    let spec = crate::spec_proof::chosen(&source.program, request.spec.as_deref()).map_err(|why| format!("{}: {why}", source.display))?.cloned();
    let wide_spec = spec.as_ref().is_some_and(|s| {
        let mut p = source.program.clone();
        let _ = p.apply_model(request.model.as_deref());
        crate::model::wide_spec_domain(&p, Some(&s.name)).is_some()
    });
    WIDE_SPEC.store(wide_spec, std::sync::atomic::Ordering::Relaxed);
    let unlowered = spec.as_ref().map(|_| source.program.clone());
    if let Some(name) = spec.as_ref().map(|s| s.name.clone()) {
        crate::spec_proof::enter(&mut source, &name)?;
    }
    let locate = |e| crate::located(&source.display, &source.text, e);
    let with_sources = crate::helpers::with_sources(&source.program, &source.file).map_err(locate)?;
    crate::formal::judge_as_written(&with_sources, request.model.as_deref()).map_err(locate)?;
    let mut program = with_sources.for_build(Only::Model);
    program.apply_model(request.model.as_deref()).map_err(locate)?;
    crate::formal::dormant::settle(&mut program).map_err(locate)?;
    crate::sema::analyze(&program).map_err(locate)?;
    source.shows_its_state()?;
    let mut findings = Vec::new();
    let program = translation_val::discharge(&source.stem, &program, &mut findings);
    if let Some(f) = findings.iter().find(|f| f.severity == Severity::Error) {
        return Ok(Answer { code: UNDECIDED, headline: f.message.clone(), ..Answer::default() });
    }
    let program = if request.only.is_empty() { program } else { std::borrow::Cow::Owned(only(request, program.into_owned())?) };
    let shown = if request.tries.is_empty() {
        None
    } else {
        let mut shown = with_sources.told(request.tries.iter().map(|f| &f.expr)).for_build(Only::Model);
        shown.apply_model(request.model.as_deref()).map_err(locate)?;
        crate::formal::dormant::settle(&mut shown).map_err(locate)?;
        let shown = translation_val::discharge(&source.stem, &shown, &mut Vec::new()).into_owned();
        let shown = if request.only.is_empty() { shown } else { only(request, shown)? };
        Some(shown).filter(|shown| !crate::moments::alike(shown, &program))
    };
    let alone = request.only.is_empty() && request.assume.is_empty() && request.tries.is_empty() && request.solver.is_none() && !request.dual_kernel && !request.fresh && request.receipt.is_none() && request.timeout.is_none();
    if alone {
        *settled = Settled::of(&source, options, beside(&request.file), &program, searched(&request.file, &request.variants));
        if settled.as_ref().is_some_and(|s| s.said.is_some()) {
            return Ok(Answer::default());
        }
    }
    recent::begin(&source.home.work, &request.file);
    let ledger = Ledger::of(&source, request);
    if !request.assume.is_empty() {
        let proved = ledger.read();
        if let Some(missing) = request.assume.iter().find(|a| !proved.contains(*a)) {
            return Err(format!(
                "--assume {missing}: no run of {} as it is now proved `{missing}`. Run `{}` first: a lemma is assumed only once it is proved, and a proof under --only rests on the claims it assumed, so it is not recorded on its own, nor is one that holds only up to an overflow or a panic or for some sizes",
                request.file.display(),
                try_line(&request.file, &request.variants, request.model.as_deref(), &[]),
            ));
        }
        let _ = super::ASSUMED.set(request.assume.clone());
    }
    let by_cases = spec.as_ref().is_some_and(|s| request.cases || crate::spec_proof::splits(s));
    if by_cases {
        let plan = crate::spec_proof::PLAN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).clone().unwrap_or_default();
        // The spec again, with some of its cases in cells, through all that made `program`.
        let relower = |cells: &crate::spec_proof::Cells| -> Result<(Program, crate::spec_proof::Plan), String> {
            let (Some(unlowered), Some(spec)) = (unlowered.as_ref(), spec.as_ref()) else { return Err("no spec to split".into()) };
            let lowered = crate::spec_proof::lower_cells(unlowered, spec, cells).map_err(|why| format!("{}: {why}", source.display))?;
            let plan = crate::spec_proof::PLAN.lock().unwrap_or_else(std::sync::PoisonError::into_inner).clone().unwrap_or_default();
            let mut program = lowered.for_build(Only::Model);
            program.apply_model(request.model.as_deref()).map_err(locate)?;
            crate::formal::dormant::settle(&mut program).map_err(locate)?;
            crate::sema::analyze(&program).map_err(locate)?;
            let mut findings = Vec::new();
            let program = translation_val::discharge(&source.stem, &program, &mut findings).into_owned();
            if let Some(f) = findings.iter().find(|f| f.severity == Severity::Error) {
                return Err(f.message.clone());
            }
            let program = if request.only.is_empty() { program } else { only(request, program)? };
            Ok((program, plan))
        };
        let relower: Option<&super::super::cases::Relower<'_>> = (!request.no_split).then_some(&relower);
        let mut out = by_case(request, &source.stem, &program, &plan, &spec.as_ref().map(|s| s.name.clone()).unwrap_or_default(), relower)?;
        if out.code == SETTLED {
            out.untriggered = super::super::unsatisfiable_guards(&program, &request.variants, &out.findings);
            out.unreachable_covers = super::super::unreachable_covers(&program, &request.variants, &out.findings);
            if request.fresh || out.wrote.is_some() {
                out.suggested_by = super::super::suggest_by(&program, &request.variants, &out.findings);
            }
        } else if out.code == UNDECIDED {
            out.contradicted_lemmas = super::super::contradicted_lemmas(&program, &request.variants, &out.findings);
        }
        ledger.record(&program, request, &out);
        return Ok(narrowed(request, out, &ledger.lacks()));
    }
    let second = request.solver.as_deref().map(Second::find).transpose()?;
    if second.is_some() {
        second::record();
    }
    let contract_report = crate::formal::antt::with_dual_kernel(request.dual_kernel, || {
        super::super::contracts::verify_at(&source.stem, &request.file, &program, &request.variants)
    });
    if request.dual_kernel {
        if let Some(msg) = crate::formal::antt::recheck_project_dual_kernel(&request.file)? {
            findings.push(Finding::pass(&source.stem, "antt", None, msg));
        }
    }
    let run = crate::Invocation { command: "prove".into(), file: request.file.clone(), variants: request.variants.clone(), model: request.model.clone(), ..crate::Invocation::default() };
    let whole = request.only.is_empty() && request.tries.is_empty() && spec.is_none();
    let saved = !request.fresh && searched(&request.file, &request.variants);
    let mut found = if whole && saved { by_search(request, &source, &run, &program)? } else { None };
    if found.is_none() {
        let out = super::super::contracts::with_proved(&contract_report.proved, || {
            match &shown {
                Some(shown) => decide_shown(request, &source.stem, shown, &program),
                None => decide(request, &source.stem, &program),
            }
        })?;
        if whole && !saved && !request.check && out.code == UNDECIDED {
            found = by_search(request, &source, &run, &program)?;
            if found.is_some() {
                *settled = None;
            }
        }
        found.get_or_insert(out);
    }
    let mut out = found.expect("one of the two answered");
    if !contract_report.findings.is_empty() {
        out.findings.extend(contract_report.findings);
        if let Some(broken) = contract_report.results.iter().find_map(|r| match &r.verdict {
            super::super::contracts::ContractVerdict::Broken { reason, counterexample, .. } => Some((&r.name, reason, counterexample)),
            _ => None,
        }) {
            out.code = BROKEN;
            out.headline = format!("contract `{}` is broken: {} (counterexample: {})", broken.0, broken.1, broken.2);
        } else if out.code == SETTLED && contract_report.results.iter().any(|r| matches!(r.verdict, super::super::contracts::ContractVerdict::Undecided { .. })) {
            out.code = UNDECIDED;
            out.headline = "one or more function contracts are undecided".to_owned();
        }
    }
    if out.code == SETTLED {
        out.untriggered = super::super::unsatisfiable_guards(&program, &request.variants, &out.findings);
        out.unreachable_covers = super::super::unreachable_covers(&program, &request.variants, &out.findings);
        if request.fresh || out.wrote.is_some() {
            out.suggested_by = super::super::suggest_by(&program, &request.variants, &out.findings);
        }
    } else if out.code == UNDECIDED {
        out.contradicted_lemmas = super::super::contradicted_lemmas(&program, &request.variants, &out.findings);
    }
    ledger.record(&program, request, &out);
    let mut out = narrowed(request, out, &ledger.lacks());
    if let Some(second) = second.filter(|_| out.code == SETTLED) {
        agreed(&mut out, &second);
    }
    if out.findings.iter().any(|f| f.subject.as_ref().is_some_and(|about| about.run.is_some())) {
        *settled = None;
    }
    claims::confirm(&mut out.findings, &source, &run);
    claims::left_open(&mut out.findings, &program);
    if out.code == SETTLED && out.open.iter().any(|o| program.discipline.unheard.iter().any(|u| u.claim == o.claim)) {
        out.code = UNDECIDED;
    }
    if let Some(limit) = program.discipline.unheard.iter().find(|u| out.code == SETTLED && request.only.contains(&u.claim)) {
        out.headline = format!("`{}` is accepted, not proved", limit.claim);
    }
    for (fact, result, why) in out.tries.iter_mut().filter(|t| t.1 == "false") {
        let values = out.runs.get(fact).cloned().unwrap_or_default();
        let known = request.tries.iter().find(|t| t.text == *fact).map(|t| &t.expr);
        if let Err(doubt) = claims::contradicts(&source, &run, &values, known) {
            *result = "not_confirmed";
            *why = format!("it may be true: the prover names a run that contradicts it, but {doubt}, so it is not known to be one\n{}", why.split_once('\n').map_or("", |w| w.1));
        }
    }
    let has_confirmed_break = out.findings.iter().any(|f| {
        f.subject.as_ref().is_some_and(|about| about.run.is_some() || (about.taken && about.kind == Kind::Contract))
    });
    if out.code == BROKEN && !has_confirmed_break {
        out.code = UNDECIDED;
    }
    if !request.check && matches!(out.code, SETTLED | UNDECIDED) {
        let accepted = |id: &str| program.acceptances.iter().any(|a| a.claim == id);
        let broken = out.findings.iter().filter_map(|f| f.subject.as_ref()).find(|about| about.run.is_some() && !accepted(&about.id));
        if let Some(about) = broken {
            out.code = BROKEN;
            out.headline = format!("`{}` is broken: {}", about.id, about.reason);
            out.next = (!wide_spec).then(|| again(&request.file, &request.variants).replacen("danger prove", "danger check", 1));
        }
    }
    Ok(out)
}

fn answer_contracts_file(request: &Request) -> Result<Answer, String> {
    let text = std::fs::read_to_string(&request.file)
        .map_err(|e| format!("cannot read {}: {e}", request.file.display()))?;
    let display = request.file.display().to_string();
    let locate = |e| crate::located(&display, &text, e);
    let tokens = crate::lexer::lex(&text).map_err(locate)?;
    let program = crate::parser::parse(tokens).map_err(locate)?;
    crate::deprecations::record(&display, &program.deprecations);
    let stem = request
        .file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");
    let mut out = answer_contracts_program(request, stem, &program)?;
    if request.certificate && out.code == SETTLED {
        let cert_path = request.file.with_added_extension("alethe");
        if request.check {
            match std::fs::read_to_string(&cert_path) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    out.code = UNDECIDED;
                    out.saved = Some("missing");
                    out.headline = format!("{} is missing", cert_path.display());
                    out.next = Some(format!("danger prove {} --certificate", request.file.display()));
                }
                Err(e) => return Err(format!("cannot read {}: {e}", cert_path.display())),
                Ok(proof) => match crate::cli::alethe::verify_source(&request.file, &text, &proof) {
                    Ok(checked) => {
                        out.saved = Some("current");
                        out.notes.push(format!(
                            "{} verified ({} obligations)",
                            cert_path.display(),
                            checked.obligations.len()
                        ));
                    }
                    Err(why) => {
                        out.code = UNDECIDED;
                        out.saved = Some("stale");
                        out.headline = format!("{} is stale: {why}", cert_path.display());
                        out.next = Some(format!("danger prove {} --certificate", request.file.display()));
                    }
                },
            }
        } else {
            let (obligations, bundle) = crate::cli::alethe::export_rup_bundle(&request.file, &text)?;
            write(&cert_path, &bundle)?;
            out.saved = Some("current");
            out.notes.push(format!(
                "wrote {} ({} obligations)",
                cert_path.display(),
                obligations.len()
            ));
            if out.wrote.is_none() {
                out.wrote = Some(cert_path);
            }
        }
    }
    Ok(out)
}

fn answer_contracts_program(request: &Request, module: &str, program: &Program) -> Result<Answer, String> {
    use super::super::contracts::{self, ContractVerdict};
    let second = request.solver.as_deref().map(Second::find).transpose()?;
    if second.is_some() {
        second::record();
    }
    let report = crate::formal::antt::with_dual_kernel(request.dual_kernel, || {
        contracts::verify_at(module, &request.file, program, &request.variants)
    });
    if report.results.is_empty() {
        return Err(contracts::none_in(&request.file.display().to_string()));
    }
    let total = report.results.len();
    let proved = report.proved.len();
    let broken = report.results.iter().find_map(|r| match &r.verdict {
        ContractVerdict::Broken { reason, counterexample, .. } => Some((&r.name, reason, counterexample)),
        _ => None,
    });
    let undecided = report
        .results
        .iter()
        .any(|r| matches!(r.verdict, ContractVerdict::Undecided { .. }));
    let (code, headline, next) = if let Some((name, reason, cex)) = broken {
        (
            BROKEN,
            format!("contract `{name}` is broken: {reason} (counterexample: {cex})"),
            Some(format!("fix `{name}` or strengthen its `#[requires]` preconditions")),
        )
    } else if undecided {
        (
            UNDECIDED,
            format!("not proved: {proved} of {total} function contracts proved"),
            None,
        )
    } else {
        (
            SETTLED,
            format!("proved {proved} of {total} function contract{}", if total == 1 { "" } else { "s" }),
            None,
        )
    };
    let mut out = Answer {
        code,
        headline,
        findings: report.findings,
        next,
        ..Answer::default()
    };
    if let Some(second) = second.filter(|_| out.code == SETTLED) {
        agreed(&mut out, &second);
    }
    if out.code == SETTLED && request.variants.is_empty() && request.only.is_empty() {
        let mut facts = BTreeMap::<String, Vec<Fact>>::new();
        for result in &report.results {
            if let ContractVerdict::Proved { inferred, .. } = &result.verdict {
                for (line, text) in inferred {
                    let claim = format!("{}__loop_{line}", result.name);
                    facts.entry(claim).or_default().push(Fact::parse(text)?);
                }
            }
        }
        loop_proof(request, &mut out, facts)?;
    }
    Ok(out)
}

/// Contract-only files can share a stem with a model. Keep the extension so
/// proving `foo.rs` can never replace the proof of `foo.dg`. Reproduce the
/// complete proof before comparing it. No terms from disk enter the solver.
fn loop_proof(request: &Request, out: &mut Answer, facts: BTreeMap<String, Vec<Fact>>) -> Result<(), String> {
    const MARKER: &str = "// Danger loop invariants v1\n";
    let file = request.file.with_added_extension("proof");
    let exists = file.try_exists().map_err(|e| format!("cannot inspect {}: {e}", file.display()))?;
    if facts.is_empty() && !exists {
        return Ok(());
    }
    let mut book = Book::default();
    for (claim, facts) in facts {
        book.blocks.push(Block {
            claim, facts, variants: Vec::new(), held: Vec::new(), given: Vec::new(), bounded: false,
            open: None, solver: Some(super::solver()),
        });
    }
    let text = format!("{MARKER}{}", book.text(&request.file));
    let old = if exists {
        let size = std::fs::metadata(&file).map_err(|e| format!("cannot inspect {}: {e}", file.display()))?.len();
        if size > super::MOST_BYTES {
            return Err(format!("{} exceeds the proof size limit", file.display()));
        }
        std::fs::read_to_string(&file).map_err(|e| format!("cannot read {}: {e}", file.display()))?
    } else {
        String::new()
    };
    if text.len() as u64 > super::MOST_BYTES {
        return Err("the inferred loop proof exceeds the proof size limit".into());
    }
    if old == text {
        out.saved = Some("current");
    } else if request.check {
        out.code = UNDECIDED;
        out.saved = Some(if exists { "stale" } else { "missing" });
        out.headline = format!("{} does not match the inferred loop invariants", file.display());
        out.next = Some(again(&request.file, &request.variants));
    } else if exists && !old.starts_with(MARKER) {
        return Err(format!("{} is not a generated loop proof, refusing to overwrite it", file.display()));
    } else {
        write(&file, &text)?;
        out.saved = Some("current");
        out.wrote = Some(file);
    }
    Ok(())
}

/// Settles every claim by a search of all states of a copy whose loops may stop at any turn, or nothing
/// if that settles too little. The search is the proof, so a file that names it lists no fact.
fn by_search(request: &Request, source: &crate::Source, run: &crate::Invocation, program: &Program) -> Result<Option<Answer>, String> {
    let case = crate::cli::report::Case::selected(run);
    let Some(reached) = crate::search::beyond(source, run, &case) else { return Ok(None) };
    let goals: Vec<&String> = program.invariants.iter().chain(&program.transitions).map(|c| &c.name).collect();
    if goals.is_empty() || !program.properties.iter().all(|p| !matches!(p.formula, Temporal::Within { .. })) || !goals.iter().all(|g| reached.claims.iter().any(|c| c.id == **g)) {
        return Ok(None);
    }
    let held: Vec<String> = program.params.iter().map(|p| p.name.clone()).filter(|p| !reached.free.contains(p)).collect();
    let mut out = Answer { saved: Some("current"), ..Answer::default() };
    let findings = reached.claims.iter().map(|c| Finding::searched(&source.stem, c, &reached.free, program, &request.variants)).collect();
    concluded(request, &mut out, program, findings);
    let blocks: Vec<Block> = goals
        .iter()
        .map(|g| Block { variants: super::sorted(&request.variants), claim: (*g).clone(), held: held.clone(), given: Vec::new(), bounded: false, facts: Vec::new(), open: None, solver: Some(super::SEARCH.into()) })
        .collect();
    let book = Book::load(&request.file).unwrap_or_default();
    if !request.check {
        keep(request, &mut out, book, blocks)?;
        return Ok(Some(out));
    }
    let known = book.select(&request.variants).unwrap_or_default();
    let same = book.problems.is_empty() && known.held.iter().eq(held.iter().collect::<BTreeSet<_>>()) && known.claims.keys().eq(goals.into_iter().collect::<BTreeSet<_>>()) && known.facts.is_empty();
    if out.code == SETTLED {
        out.headline = format!("{} is current", beside(&request.file).display());
    }
    if !same {
        (out.code, out.saved) = (UNDECIDED, Some("stale"));
        out.headline = format!("{} does not list the claims and params of this program", beside(&request.file).display());
        out.next = Some(again(&request.file, &request.variants));
    }
    Ok(Some(out))
}

/// Decides about the program as it stands, and then, if some claim has no proof, about its copy whose
/// weak words are read in one order. A saved proof says which of the two it is of.
static WIDE_SPEC: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Decides about `shown`, whose steps show what the suggested facts ask about. What it saves then has to
/// prove `program` too, whose steps the next command takes.
fn decide_shown(request: &Request, module: &str, shown: &Program, program: &Program) -> Result<Answer, String> {
    let out = decide(request, module, shown)?;
    if out.saved != Some("current") {
        return Ok(out);
    }
    let own = Request { tries: Vec::new(), fresh: false, ..request.clone() };
    let after = decide(&own, module, program)?;
    if after.code == SETTLED && after.wrote.is_none() {
        return Ok(out);
    }
    Ok(Answer { tries: out.tries, runs: out.runs, ..after })
}

fn decide(request: &Request, module: &str, program: &Program) -> Result<Answer, String> {
    let known = Book::load(&request.file).and_then(|b| b.select(&request.variants));
    if let Some(copy) = races::saved(known.as_ref()).then(|| races::in_order(program, &request.variants)).flatten() {
        return decide_as(request, module, &copy);
    }
    let mut why = None;
    if !request.check && (known.is_none() || request.fresh) && races::read(program, &request.variants) {
        match decide_ordered(request, module, program)? {
            Ok(ordered) => return Ok(ordered),
            Err(gap) => why = Some(gap),
        }
    }
    let plain = decide_as(request, module, program)?;
    if request.check || plain.code == SETTLED || plain.code == BROKEN || plain.saved == Some("current") {
        return Ok(plain);
    }
    let why = match why {
        Some(why) => why,
        None => match decide_ordered(request, module, program)? {
            Ok(ordered) => return Ok(ordered),
            Err(why) => why,
        },
    };
    let notes = why.map(|why| format!("reads weaker than `seqcst` keep their values only where no two accesses race, and that is not proved: {why}"));
    Ok(Answer { notes: plain.notes.iter().cloned().chain(notes).collect(), ..plain })
}

/// Decides about the copy, or says why its proof would not hold of the program, if that is known.
fn decide_ordered(request: &Request, module: &str, program: &Program) -> Result<Result<Answer, Option<String>>, String> {
    let copy = match races::calm(program, &request.variants) {
        Ok(copy) => copy,
        Err(why) => return Ok(Err(why)),
    };
    let ordered = decide_as(request, module, &copy)?;
    if ordered.code == SETTLED || ordered.saved == Some("current") || races::ruled_out(&copy, &ordered.findings) {
        return Ok(Ok(ordered));
    }
    Ok(Err(ordered.findings.iter().find(|f| f.severity == Severity::Error).map(|f| f.message.clone())))
}

fn decide_as(request: &Request, module: &str, program: &Program) -> Result<Answer, String> {
    let file = beside(&request.file);
    let book = Book::load(&request.file);
    match &book {
        Some(book) if !request.fresh => {
            trail::follow(&book.trail);
            trail::grant(if request.check { book.granted(&request.variants) } else { Vec::new() });
        }
        _ => trail::forget(),
    }
    let goals = stated(program);
    if goals.is_empty() && program.properties.is_empty() {
        return Err(format!("{} declares no invariant, lemma, transition or property to prove", request.file.display()));
    }
    let known = book.as_ref().and_then(|b| b.select(&request.variants));
    if request.tries.is_empty() && program.transitions.is_empty() {
        if let Err(why) = crate::formal::z3::prepare() {
            return Ok(Answer { code: REFUSED, headline: Halt::Failed(why).to_string(), ..Answer::default() });
        }
        let lowered = unbounded::lower_program_with_variants(program, &request.variants);
        let scalar = unbounded::analyze_with_smt(module, program, Some(&lowered), &request.variants);
        if scalar.iter().all(|f| f.severity != Severity::Error) && !relates_weak(program, lowered.is_ok()) {
            let mut out = Answer { saved: Some("not_needed"), ..Answer::default() };
            let mut scalar = scalar;
            let job = Job::new(module, program, &request.variants, scale(BUDGET));
            if request.solver.is_some() {
                // The other engine keeps no questions to put to a second solver.
                let report = entire(&job).map_err(|halt| halt.to_string())?;
                if !report.proved {
                    return Ok(unsettled(out, report, "the proof without helper facts is not one that another solver can replay"));
                }
                scalar = report.findings;
            } else {
                scalar.extend(alongside(&job));
            }
            concluded(request, &mut out, program, scalar);
            if request.check {
                out.code = SETTLED;
                out.headline = "every proof stands without helper facts".into();
                out.next = None;
            }
            if known.is_some() {
                if request.check {
                    out.code = UNDECIDED;
                    out.saved = Some("stale");
                    out.notes.push(format!("{} still lists facts for them", file.display()));
                    out.next = Some(again(&request.file, &request.variants));
                } else {
                    keep(request, &mut out, book.unwrap_or_default(), Vec::new())?;
                }
            }
            return Ok(out);
        }
    }
    let mut seeds = if request.fresh { None } else { known.clone() };
    if !request.tries.is_empty() {
        seeds.get_or_insert_with(Seeds::default).add(&request.tries);
    }
    let wide_spec = WIDE_SPEC.load(std::sync::atomic::Ordering::Relaxed);
    let mut job = Job { path: &request.file, seeds: seeds.as_ref(), reduce: (!request.check).then_some(REDUCING), search: Effort::None, model: request.model.as_deref(), wide_spec, shared: (!request.check).then(|| &*Box::leak(Box::default())), ..Job::new(module, program, &request.variants, scale(BUDGET)) };
    if request.check {
        let mut out = checked(request, &job, book.as_ref());
        let others: Vec<&String> = seeds.iter().flat_map(|s| &s.solvers).filter(|s| **s != super::solver()).collect();
        if !others.is_empty() {
            out.notes.push(format!("warning: {} was checked with {}, and this run uses {}", file.display(), listed(others), super::solver()));
        }
        return Ok(out);
    }
    if !request.fresh
        && request.tries.is_empty()
        && request.only.is_empty()
        && known.as_ref().is_some_and(|s| book.as_ref().is_some_and(|b| b.problems.is_empty()) && s.solvers.iter().all(|sol| sol == &super::solver()))
    {
        let check_job = Job { reduce: None, ..job.clone() };
        let current = checked(request, &check_job, book.as_ref());
        if current.saved == Some("current") {
            let mut out = Answer { saved: Some("current"), ..Answer::default() };
            concluded(request, &mut out, program, current.findings);
            let declared: BTreeSet<&str> = stated(program).into_iter().map(|g| g.name).collect();
            let selected = super::sorted(&request.variants);
            if let Some(book) = &book {
                out.facts = book
                    .blocks
                    .iter()
                    .filter(|b| b.variants == selected && declared.contains(b.claim.as_str()))
                    .map(|b| (b.claim.clone(), b.facts.iter().map(|f| f.text.clone()).collect()))
                    .collect();
            }
            out.notes.push(format!("{} is unchanged", file.display()));
            return Ok(out);
        }
    }
    let mut out = Answer::default();
    if !request.tries.is_empty() {
        for effort in [Effort::None, Effort::Quick, Effort::Full] {
            (job.search, job.most) = (effort, request.offering);
            let report = match entire(&job) {
                Ok(report) => report,
                Err(Halt::Failed(_) | Halt::Work) => continue,
                Err(halt) => return Ok(Answer { code: if matches!(halt, Halt::Failed(_)) { REFUSED } else { UNDECIDED }, cause: matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit), headline: halt.to_string(), ..Answer::default() }),
            };
            out.tries = tried(&report);
            out.runs = report.fates.iter().filter_map(|(fact, fate)| Some((fact.text.clone(), contradicting(fate)?))).collect();
            if report.proved {
                return settle(request, &job, out, report, book);
            }
            if out.tries.iter().all(|t| t.1 == "holds") {
                break;
            }
            let hopeless = out.tries.iter().any(|t| matches!(t.1, "false" | "refused"));
            if effort == Effort::Full || hopeless {
                (out.offer, out.next) = if hopeless { (None, None) } else { (report.offer, report.next) };
                return Ok(Answer { code: UNDECIDED, headline: "not proved: a suggested fact is not".into(), ..out });
            }
        }
    }
    (job.search, job.most) = (Effort::Full, scale(BUDGET));
    match entire(&job) {
        Err(halt) => Ok(Answer { code: if matches!(halt, Halt::Failed(_)) { REFUSED } else { UNDECIDED }, cause: matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit), headline: halt.to_string(), ..out }),
        Ok(report) => {
            if out.tries.is_empty() {
                out.tries = tried(&report);
            }
            if report.proved {
                return settle(request, &job, out, report, book);
            }
            for (_, result, _) in out.tries.iter_mut().filter(|t| t.1 == "holds") {
                *result = "insufficient";
            }
            Ok(unsettled(out, report, "not proved"))
        }
    }
}

/// The command that brings the saved proof of the program at `path` up to date.
pub fn again(path: &Path, variants: &[String]) -> String {
    let variants: String = variants.iter().map(|v| format!(" --variant {v}")).collect();
    format!("danger prove {}{}{variants}", path.display(), spec_flag())
}

fn unsettled(out: Answer, report: Report, headline: &str) -> Answer {
    let next = report.next.filter(|_| !report.broken);
    Answer { code: if report.broken { BROKEN } else { UNDECIDED }, headline: headline.into(), findings: report.findings, offer: report.offer, next, ..out }
}

/// Counts a proof only if `second` answers every question that it rests on as z3 did.
fn agreed(out: &mut Answer, second: &Second) {
    let Replayed { asked, abstracted, against, open } = second.replay();
    let first = super::solver();
    if asked == 0 {
        out.notes.push(format!("the proof asks no solver anything, so {} had nothing to replay", second.name));
        return;
    }
    let name = &second.name;
    let question = against.first().or(open.first().map(|(q, _)| q)).map(|q| super::super::solver::keep(q));
    let kept = question.flatten().map_or_else(String::new, |f| format!("; the first of them is in {}", f.display()));
    if !against.is_empty() {
        (out.code, out.saved) = (UNDECIDED, Some("contradicted"));
        out.headline = format!("{name} contradicts {first} on {} of {asked} questions, so this proof does not count{kept}", against.len());
        out.next = None;
    } else if let Some((_, why)) = open.first() {
        (out.code, out.saved) = (UNDECIDED, Some("not_replayed"));
        out.headline = format!("{name} does not confirm {} of {asked} questions: {why}{kept}", open.len());
        out.next = None;
    } else if abstracted > 0 {
        out.notes.push(format!("{name} agrees with {first} on all {asked} questions that the proof rests on ({abstracted} via linear-integer abstraction)"));
    } else {
        out.notes.push(format!("{name} agrees with {first} on all {asked} questions that the proof rests on"));
    }
}

/// Whether the saved proof alone still proves every claim.
fn checked(request: &Request, job: &Job<'_>, book: Option<&Book>) -> Answer {
    let file = beside(&request.file);
    let next = Some(again(&request.file, &request.variants));
    let stale = |headline: String, findings| Answer { code: UNDECIDED, headline, findings, saved: Some("stale"), next: next.clone(), ..Answer::default() };
    let Some(seeds) = job.seeds else {
        return Answer { saved: Some("missing"), ..stale(format!("{} has no saved proof for this selection", file.display()), Vec::new()) };
    };
    if let Some((line, why)) = book.and_then(|b| b.problems.first()) {
        return stale(format!("{}:{line}: {why}", file.display()), Vec::new());
    }
    let report = match entire(job) {
        Ok(report) => report,
        Err(halt) => return Answer { code: if matches!(halt, Halt::Failed(_)) { REFUSED } else { UNDECIDED }, cause: matches!(halt, Halt::Work).then_some(danger_rt::claims::Cause::WorkLimit), headline: halt.to_string(), next, ..Answer::default() },
    };
    if !report.proved {
        return stale(format!("{} no longer proves every claim", file.display()), report.findings);
    }
    if report.more {
        return stale(format!("{} does not hold what `panic`, `overflow` and `deadlock` need", file.display()), report.findings);
    }
    if let Some((fact, fate)) = report.fates.iter().find(|(_, fate)| !matches!(fate, Fate::Proved { .. })) {
        let why = if let Fate::Refused(why) = fate { format!(", since {why}") } else { String::new() };
        return stale(format!("{}:{}: this fact no longer holds: {}{why}", file.display(), fact.line, fact.text), Vec::new());
    }
    let names: Vec<&str> = stated(job.program).iter().map(|g| g.name).collect();
    let promised = |name: &str| job.program.properties.iter().any(|p| p.name == name);
    if let Some(gone) = seeds.claims.keys().find(|c| !names.contains(&c.as_str()) && !promised(c) && !BUILT_IN.contains(&c.as_str())) {
        return stale(format!("{} has a proof of `{gone}`, which the program does not state", file.display()), Vec::new());
    }
    if report.held.iter().collect::<BTreeSet<_>>() != seeds.held.iter().collect() {
        let (now, was) = (listed(&report.held), listed(&seeds.held));
        return stale(format!("{} holds {was} at the model's value, and its facts now prove the claims with {now} held", file.display()), report.findings);
    }
    let Rest { on, open, not_checked } = rests(job.program, job.selected, &report.findings);
    for claim in job.program.invariants.iter().chain(&job.program.transitions).map(|c| &c.name) {
        let Some(was) = seeds.claims.get(claim) else {
            return stale(format!("{} has no proof of `{claim}`", file.display()), report.findings);
        };
        let now = on.get(claim).cloned().unwrap_or_default();
        if now != *was {
            return stale(format!("{} says that the proof of `{claim}` rests on {}, and now it rests on {}", file.display(), listed(was), listed(now)), report.findings);
        }
    }
    let asked_names = asked(job.program);
    if let Some(first) = open.iter().find(|o| asked_names.contains(&o.claim.as_str())) {
        return stale(format!("{} leaves `{}` open: {}", file.display(), first.claim, first.why), report.findings);
    }
    for (prop, saved_unless) in &seeds.open {
        if !promised(prop) && !BUILT_IN.contains(&prop.as_str()) {
            return stale(format!("{} has an entry for `{prop}`, which the program does not state", file.display()), report.findings);
        }
        if saved_unless.is_empty() {
            continue;
        }
        if let Some(bad) = saved_unless.iter().find(|h| !job.program.params.iter().any(|p| p.name == **h)) {
            return stale(format!("{} holds unknown parameter `{bad}` for `{prop}`", file.display()), report.findings);
        }
        let Some(cert) = report.findings.iter().find_map(|f| f.certificate.as_ref().filter(|c| c.invariant == *prop)) else {
            return stale(format!("{} says `{prop}` holds unless {} are free, but `{prop}` is no longer proved", file.display(), listed(saved_unless)), report.findings);
        };
        let saved_set: BTreeSet<&str> = saved_unless.iter().map(String::as_str).collect();
        let cert_held: BTreeSet<&str> = cert
            .params
            .iter()
            .filter(|(_, scope)| matches!(scope, super::super::ParamScope::Only(_)))
            .map(|(name, _)| name.as_str())
            .collect();
        if saved_set != cert_held {
            return stale(format!("{} says `{prop}` holds with {} held, which no longer matches what was proved", file.display(), listed(saved_unless)), report.findings);
        }
    }
    for (prop, now_unless) in &report.open {
        if now_unless.is_empty() {
            continue;
        }
        let now_set: BTreeSet<&str> = now_unless.iter().map(String::as_str).collect();
        let saved_set = seeds.open.get(prop).map(|v| v.iter().map(String::as_str).collect::<BTreeSet<_>>());
        if saved_set.as_ref() != Some(&now_set) {
            return stale(format!("{} does not record that `{prop}` holds only with {} held", file.display(), listed(now_unless)), report.findings);
        }
    }
    Answer { code: SETTLED, headline: format!("{} is current", file.display()), findings: report.findings, saved: Some("current"), open, not_checked, ..Answer::default() }
}

/// Each `property` that bounds its steps.
fn bounded(program: &Program) -> Vec<&str> {
    program.properties.iter().filter(|p| matches!(p.formula, Temporal::Within { .. })).map(|p| p.name.as_str()).collect()
}

/// The properties that the command has to prove: those with a bound, and all of them where nothing else
/// is declared.
fn asked(program: &Program) -> Vec<&str> {
    if program.invariants.is_empty() && program.transitions.is_empty() {
        return program.properties.iter().map(|p| p.name.as_str()).collect();
    }
    bounded(program)
}

/// Says whether `findings`, which prove every claim, also settle it.
fn concluded(request: &Request, out: &mut Answer, program: &Program, findings: Vec<Finding>) {
    Rest { open: out.open, not_checked: out.not_checked, .. } = rests(program, &request.variants, &findings);
    out.findings = findings;
    if out.open.is_empty() {
        out.code = SETTLED;
        let some = if program.transitions.is_empty() { "invariant" } else { "invariant and transition" };
        let proved = if program.discipline.unheard.is_empty() { "proved" } else { "proved or accepted" };
        out.headline = format!("every {} is {proved}", if out.not_checked.is_empty() { "claim" } else { some });
    } else {
        out.code = UNDECIDED;
        let proved = out.open.iter().all(|o| !o.given.is_empty());
        out.headline = if proved { "every claim has a proof, but not every claim is settled" } else { "not every claim is proved" }.into();
    }
    if out.open.is_empty() && out.not_checked.is_empty() {
        return;
    }
    let variants: String = request.variants.iter().map(|v| format!(" --variant {v}")).collect();
    let model = request.model.as_ref().map_or_else(String::new, |m| format!(" --model {m}"));
    out.next = Some(format!("danger check {}{variants}{model} --prove", request.file.display()));
}

/// Whether a proof rests on `fact`, on its own or merged with others.
fn used(facts: &ByClaim, fact: &str) -> bool {
    facts.values().flatten().any(|f| f.text == fact || clause::parts(&f.text).iter().any(|p| p == fact))
}

/// The values of the params in the run that contradicts a fact.
fn contradicting(fate: &Fate) -> Option<Vec<(String, u64)>> {
    match fate {
        Fate::Failed { run: Some(run), .. } => Some(run.values.clone()),
        Fate::Failed { failure, .. } if failure.real => Some(failure.values.clone()),
        _ => None,
    }
}

fn tried(report: &Report) -> Vec<(String, &'static str, String)> {
    report.fates.iter().filter(|(f, _)| f.tried).map(|(fact, fate)| judged(fact, fate, report)).collect()
}

const UNNEEDED: &str = ". The proof does not need it";

fn judged(fact: &Fact, fate: &Fate, report: &Report) -> (String, &'static str, String) {
    let (result, why) = match fate {
        Fate::Proved { scope } => {
            let holds = format!("it holds in every run{}", scope.strip_prefix(super::super::PROVED).unwrap_or_default());
            if !report.proved {
                ("holds", holds)
            } else if report.facts.as_ref().is_some_and(|all| used(all, &fact.text)) {
                ("completes", format!("{holds}. It completes the proof"))
            } else {
                ("holds", format!("{holds}{UNNEEDED}"))
            }
        }
        Fate::Refused(why) => ("refused", format!("it says nothing about this program: {why}")),
        Fate::Failed { run: Some(run), .. } => ("false", format!("this run contradicts it:\n{}", run.text())),
        Fate::Failed { failure, .. } if failure.real => {
            let state = failure.example.as_deref().unwrap_or_default();
            ("false", format!("a run reaches a state that contradicts it:\n{state}"))
        }
        Fate::Failed { failure, .. } => {
            let step = failure.example.as_ref().map_or_else(String::new, |e| format!("\n{e}"));
            if failure.round > 0 {
                ("depends", format!("it holds as long as every claim does, so it is no use until the claims are proved. Without them, {}{step}", failure.reason))
            } else {
                ("not_inductive", format!("it may be true, but {}{step}", failure.reason))
            }
        }
    };
    (fact.text.clone(), result, why)
}

/// Saves the facts of a proof that succeeded.
fn settle(request: &Request, job: &Job<'_>, mut out: Answer, report: Report, book: Option<Book>) -> Result<Answer, String> {
    let program = job.program;
    let on = rests(program, &request.variants, &report.findings).on;
    let mut shown = report.findings.iter().filter_map(|f| f.certificate.as_ref()).peekable();
    let bounded = shown.peek().is_some() && shown.all(|c| !(c.assumptions.is_empty() && c.bounds.is_empty()));
    concluded(request, &mut out, program, report.findings);
    let Some(facts) = report.facts else {
        out.saved = Some("missing");
        let why = report.unsaved.unwrap_or_else(|| "the search kept no facts".into());
        out.notes.push(format!("nothing saved, so each check must search again: {why}"));
        out.next.get_or_insert_with(|| format!("state what the proof needs as a lemma about messages and locals, then run {}", again(&request.file, &request.variants)));
        return Ok(out);
    };
    out.saved = Some("current");
    for (fact, result, why) in out.tries.iter_mut().filter(|t| t.1 == "holds") {
        let holds = why.strip_suffix(UNNEEDED).unwrap_or(why).to_owned();
        *why = format!("{holds}{UNNEEDED}");
        if used(&facts, fact) {
            (*result, *why) = ("completes", format!("{holds}. With what the search found, it completes the proof"));
        }
    }
    let mut blocks = Vec::new();
    for goal in stated(program) {
        let mine = facts.get(goal.name).cloned().unwrap_or_default();
        let lemma = program.lemmas.iter().any(|l| l.name == goal.name);
        let until = report.until.contains(goal.name);
        if !lemma || !mine.is_empty() || until {
            let given = on.get(goal.name).into_iter().flatten().cloned().chain(until.then(|| "overflow".to_owned())).collect();
            blocks.push(Block { variants: request.variants.clone(), claim: goal.name.to_owned(), held: report.holds.get(goal.name).unwrap_or(&report.held).clone(), given, bounded, facts: mine, open: None, solver: Some(super::solver()) });
        }
    }
    let none = Vec::new();
    for name in program.properties.iter().map(|p| p.name.as_str()).chain(BUILT_IN) {
        let open = report.open.get(name).cloned();
        if let Some(mine) = facts.get(name).or_else(|| open.as_ref().map(|_| &none)) {
            blocks.push(Block { variants: request.variants.clone(), claim: name.into(), held: report.held.clone(), given: Vec::new(), bounded: bounded && open.is_none(), facts: mine.clone(), open, solver: Some(super::solver()) });
        }
    }
    let blocks = in_general(request, job, blocks, &report.refused);
    if request.only.is_empty() && trail::note_whole() {
        // Asked as a check will ask, for the trail.
        trail::follow(&trail::walked(&trail::Trail::new(), false));
        let seeds = Book { blocks: blocks.clone(), ..Book::default() }.select(&request.variants);
        checked(request, &Job { seeds: seeds.as_ref(), reduce: None, search: Effort::None, every: true, ..job.clone() }, None);
    }
    out.facts = blocks.iter().map(|b| (b.claim.clone(), b.facts.iter().map(|f| f.text.clone()).collect())).collect();
    keep(request, &mut out, book.unwrap_or_default(), blocks)?;
    Ok(out)
}

/// The facts of a proof with those about each process of a set written once, the boldest reading first.
/// Nothing says that they still prove the claims.
pub fn wider(program: &Program, facts: &ByClaim) -> Vec<ByClaim> {
    let joined = |tokens: &crate::ast::Tokens| tokens.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join(" ");
    let ranges = program.procs.iter().filter_map(|p| Some((&p.name, p.index.as_ref()?)));
    let sets: Vec<Set> = ranges.filter(|(_, (_, from, _))| joined(from) == "0").map(|(name, (_, _, end))| Set { name: name.clone(), end: joined(end) }).collect();
    let element = |ty: &crate::ast::Tokens| ty.iter().find(|t| t.is_ident()).map(|t| t.text.clone());
    let types: BTreeMap<String, String> = program.shared.iter().filter_map(|s| Some((s.name.clone(), element(&s.ty)?))).collect();
    let texts = |facts: &[Fact]| -> Vec<String> { facts.iter().map(|f| f.text.clone()).collect() };
    let same = |a: &ByClaim, b: &ByClaim| a.values().map(|f| texts(f)).eq(b.values().map(|f| texts(f)));
    let mut out: Vec<ByClaim> = Vec::new();
    for reach in [Reach::Further, Reach::Same] {
        let written = |facts: &Vec<Fact>| {
            let all = general(&texts(facts), &sets, &types, reach)?;
            all.iter().map(|f| Fact::parse(f).ok()).collect::<Option<Vec<_>>>()
        };
        let new: ByClaim = facts.iter().map(|(claim, facts)| (claim.clone(), written(facts).unwrap_or_else(|| facts.clone()))).collect();
        if !same(&new, facts) && !out.iter().any(|o| same(o, &new)) {
            out.push(new);
        }
    }
    out
}

/// The same proofs with [`wider`] facts for the declared claims, if those still prove the claims. A
/// wording that is among `refused` does not.
fn in_general(request: &Request, job: &Job<'_>, blocks: Vec<Block>, refused: &[BTreeSet<String>]) -> Vec<Block> {
    let facts: ByClaim = blocks.iter().map(|b| (b.claim.clone(), b.facts.clone())).collect();
    for mut wide in wider(job.program, &facts) {
        let declared = |all: &ByClaim| super::super::texts(&all.iter().filter(|(claim, _)| !BUILT_IN.contains(&claim.as_str())).map(|(c, f)| (c.clone(), f.clone())).collect());
        // The others were tried where they were found.
        wide.extend(facts.iter().filter(|(claim, _)| BUILT_IN.contains(&claim.as_str())).map(|(c, f)| (c.clone(), f.clone())));
        if refused.contains(&declared(&wide)) || declared(&wide) == declared(&facts) {
            continue;
        }
        let written: Vec<Block> = blocks.iter().map(|b| Block { facts: wide[&b.claim].clone(), ..b.clone() }).collect();
        let book = Book { blocks: written.clone(), ..Book::default() };
        let seeds = book.select(&request.variants);
        let again = Job { seeds: seeds.as_ref(), reduce: None, search: Effort::None, every: true, ..job.clone() };
        if checked(request, &again, Some(&book)).saved == Some("current") {
            return written;
        }
    }
    blocks
}

fn keep(request: &Request, out: &mut Answer, mut book: Book, blocks: Vec<Block>) -> Result<(), String> {
    let file = beside(&request.file);
    if !request.only.is_empty() {
        out.notes.push(format!("{} is left as it is: --only proves a part of the file", file.display()));
        return Ok(());
    }
    let lines = |b: &Book| -> Vec<String> {
        let of = |b: &Block| -> Vec<String> {
            let held = b.held.iter().map(|p| format!("{}: hold {p}", b.claim));
            let given = b.given.iter().map(|c| format!("{}: given {c}", b.claim));
            let bounded = b.bounded.then(|| format!("{}: given {}", b.claim, super::CONSTRAINT));
            held.chain(given).chain(bounded).chain(b.facts.iter().map(|f| format!("{}: {}", b.claim, f.text))).collect()
        };
        b.blocks.iter().flat_map(of).collect()
    };
    let before = lines(&book);
    out.notes.extend(book.problems.iter().map(|(line, why)| format!("{}:{line}: dropped, {why}", file.display())));
    book.replace(&request.variants, blocks);
    let after = lines(&book);
    out.added = after.iter().filter(|l| !before.contains(l)).cloned().collect();
    out.removed = before.iter().filter(|l| !after.contains(l)).cloned().collect();
    if book.blocks.is_empty() {
        if file.exists() {
            std::fs::remove_file(&file).map_err(|e| format!("cannot remove {}: {e}", file.display()))?;
            out.notes.push(format!("removed {}: no claim needs it", file.display()));
        }
        return Ok(());
    }
    let alone = book.blocks.iter().all(|b| b.variants == sorted(&request.variants));
    book.trail = trail::walked(&book.trail, alone);
    let text = book.text(&request.file);
    if std::fs::read_to_string(&file).is_ok_and(|old| old == text) {
        out.notes.push(format!("{} is unchanged", file.display()));
        return Ok(());
    }
    write(&file, &text)?;
    out.wrote = Some(file);
    Ok(())
}

/// Whether the explorer can evaluate the fact too, so that it can stand in the source.
fn as_lemma(fact: &str) -> bool {
    !["at(\"", "locked(", ".added(", "total("].iter().any(|only| fact.contains(only))
}

impl Answer {
    /// The answer about a spec's lowered program, as the spec would say it.
    fn in_words_of(&mut self, spec: &str) {
        let tidy = |text: &mut String| *text = crate::spec_proof::tidy(text, spec);
        tidy(&mut self.headline);
        crate::spec_proof::tidied(&mut self.findings, spec);
        for (_, _, why) in &mut self.tries {
            tidy(why);
        }
        for open in &mut self.open {
            tidy(&mut open.why);
        }
        let file = "--prove";
        if let Some(next) = self.next.as_mut() {
            if next.starts_with("danger check ") && next.ends_with(file) {
                if WIDE_SPEC.load(std::sync::atomic::Ordering::Relaxed) {
                    self.next = None;
                } else {
                    *next = format!("{} --spec {spec}", next.trim_end_matches(file).trim_end());
                }
            }
        }
    }

    fn text(&self) -> String {
        let mut out = String::new();
        for (fact, result, why) in &self.tries {
            out.push_str(&format!("--try '{fact}'\n  {result}: {why}\n"));
            if matches!(*result, "completes" | "insufficient") && as_lemma(fact) {
                out.push_str(&format!("  to keep it in the source instead: lemma NAME: {fact};\n"));
            }
            if *result == "insufficient" {
                out.push_str("  it is not saved, so `next` passes it again\n");
            }
        }
        for f in &self.findings {
            let line = f.line.map_or_else(String::new, |l| format!("line {l}: "));
            if f.severity != Severity::Info {
                out.push_str(&format!("{}: {line}{}\n", f.severity.label(), f.message));
            }
        }
        for (claim, facts) in &self.facts {
            out.push_str(&format!("{claim} needs {} fact{}\n", facts.len(), if facts.len() == 1 { "" } else { "s" }));
            facts.iter().for_each(|f| out.push_str(&format!("    {f}\n")));
        }
        if let Some(file) = &self.wrote {
            out.push_str(&format!("wrote {}\n", file.display()));
            self.added.iter().for_each(|l| out.push_str(&format!("  + {l}\n")));
            self.removed.iter().for_each(|l| out.push_str(&format!("  - {l}\n")));
        }
        self.notes.iter().for_each(|n| out.push_str(&format!("{n}\n")));
        for (claim, guard) in &self.untriggered {
            out.push_str(&format!("UNTRIGGERED: `{claim}`: its guard `{guard}` is unsatisfiable, so the claim was proved vacuously\n"));
        }
        for goal in &self.unreachable_covers {
            out.push_str(&format!("UNREACHABLE: cover `{goal}` holds in no reachable state\n"));
        }
        out.push_str(&format!("{}\n", self.headline));
        for open in &self.open {
            out.push_str(&match open.given.as_slice() {
                [] => format!("open: `{}`, {}\n", open.claim, open.why),
                given => format!("open: `{}` is proved given {}, which this command does not settle\n", open.claim, listed(given)),
            });
        }
        if !self.not_checked.is_empty() {
            let all: Vec<String> = self.not_checked.iter().map(|c| format!("`{c}`")).collect();
            out.push_str(&format!("not settled here: {}, which `danger check` settles for the model's values\n", all.join(", ")));
        }
        if !self.suggested_by.is_empty() {
            out.push_str("suggested `by` lists:\n");
            for (kind, name, deps) in &self.suggested_by {
                if deps.is_empty() {
                    out.push_str(&format!("  {kind} {name} by ()\n"));
                } else {
                    out.push_str(&format!("  {kind} {name} by {}\n", deps.join(", ")));
                }
            }
        }
        if !self.contradicted_lemmas.is_empty() {
            let names: Vec<String> = self.contradicted_lemmas.iter().map(|n| format!("`{n}`")).collect();
            out.push_str(&format!("last counterexample contradicts lemmas: {}\n", names.join(", ")));
        }
        if let Some(Offer { fact, holds }) = &self.offer {
            let worth = if *holds { "it holds, but does not complete the proof" } else { "no run tried contradicts it, but it is not proved" };
            out.push_str(&format!("suggested: {fact}\n  {worth}\n"));
        }
        if let Some(next) = &self.next {
            out.push_str(&format!("next: {next}\n"));
        }
        out
    }

    fn json(&self) -> String {
        let list = |all: &[String]| format!("[{}]", all.iter().map(|s| quoted(s)).collect::<Vec<_>>().join(","));
        let status = match self.code {
            SETTLED if self.open.is_empty() => "settled",
            SETTLED => "undecided",
            BROKEN => "broken",
            UNDECIDED => "undecided",
            REFUSED => "refused",
            _ => "invalid",
        };
        // Keep restrictions even when --brief drops the individual findings.
        // Use the certificates themselves, never a substring of a translated message.
        let limits = self.findings.iter().filter_map(|f| f.certificate.as_ref())
            .filter(|c| !super::super::whole(c))
            .map(|c| crate::formal::limits::ProofLimit::from_certificate(c).to_json())
            .collect::<Vec<_>>();
        let mut headline = self.headline.clone();
        if !limits.is_empty() && self.code == SETTLED && headline.starts_with("every ") {
            headline.push_str(" within the listed proof limits");
        }
        let findings = self.findings.iter().map(|f| {
            let subject = f.subject.as_ref();
            let field = |v: Option<&String>| v.map_or_else(|| "null".into(), |v| quoted(v));
            let cause = subject.and_then(|s| s.cause).map_or_else(|| "null".into(), |c| quoted(c.slug()));
            format!(
                "{{\"severity\":{},\"analysis\":{},\"claim\":{},\"line\":{},\"message\":{},\"counterexample\":{},\"stuck\":{},\"cause\":{cause},\"next\":{}}}",
                quoted(f.severity.label()),
                quoted(f.analysis),
                field(subject.map(|s| &s.id).or(f.certificate.as_ref().map(|c| &c.invariant))),
                f.line.map_or_else(|| "null".into(), |l| l.to_string()),
                quoted(&f.message),
                field(subject.and_then(|s| s.trace.as_ref())),
                field(subject.and_then(|s| s.stuck.as_ref())),
                field(subject.map(|s| &s.next)),
            )
        });
        let tries = self.tries.iter().map(|(fact, result, why)| format!("{{\"fact\":{},\"result\":{},\"reason\":{}}}", quoted(fact), quoted(result), quoted(why)));
        let facts = self.facts.iter().map(|(claim, facts)| format!("{{\"claim\":{},\"facts\":{}}}", quoted(claim), list(facts)));
        let open = self.open.iter().map(|o| format!("{{\"claim\":{},\"given\":{},\"reason\":{}}}", quoted(&o.claim), list(&o.given), quoted(&o.why)));
        // Last and short, so that whoever keeps only the end of the output has each of them.
        let mut unproved: Vec<(Option<&str>, &str, Option<danger_rt::claims::Cause>)> = Vec::new();
        for f in self.findings.iter().filter(|f| f.severity != Severity::Pass && f.severity != Severity::Info) {
            unproved.push(f.subject.as_ref().map_or((None, f.message.as_str(), None), |about| (Some(about.id.as_str()), about.reason.as_str(), about.cause)));
        }
        for open in &self.open {
            if !unproved.iter().any(|(id, _, _)| *id == Some(&open.claim)) {
                unproved.push((Some(&open.claim), &open.why, None));
            }
        }
        let unproved = unproved.into_iter().map(|(id, reason, cause)| {
            let reason = reason.lines().next().unwrap_or_default();
            let short: String = reason.chars().take(MOST_REASON).collect();
            let more = if short.len() < reason.len() { "…" } else { "" };
            let cause_field = cause.map_or_else(String::new, |c| format!(",\"cause\":{}", quoted(c.slug())));
            format!("{{\"claim\":{},\"reason\":{}{cause_field}}}", id.map_or_else(|| "null".into(), quoted), quoted(&format!("{short}{more}")))
        });
        let top_cause = self.cause.map_or_else(String::new, |c| format!(",\"cause\":{}", quoted(c.slug())));
        let untriggered_items: Vec<String> = self
            .untriggered
            .iter()
            .map(|(claim, guard)| format!("`{claim}`: its guard `{guard}` is unsatisfiable"))
            .collect();
        let untriggered_field = if untriggered_items.is_empty() {
            String::new()
        } else {
            format!(",\"untriggered\":{}", list(&untriggered_items))
        };
        let unreachable_covers_field = if self.unreachable_covers.is_empty() {
            String::new()
        } else {
            format!(",\"unreachable_covers\":{}", list(&self.unreachable_covers))
        };
        let suggested_by_field = if self.suggested_by.is_empty() {
            String::new()
        } else {
            let items: Vec<String> = self
                .suggested_by
                .iter()
                .map(|(kind, claim, deps)| {
                    format!("{{\"kind\":{},\"claim\":{},\"by\":{}}}", quoted(kind), quoted(claim), list(deps))
                })
                .collect();
            format!(",\"suggested_by\":[{}]", items.join(","))
        };
        let contradicted_field = if self.contradicted_lemmas.is_empty() {
            String::new()
        } else {
            format!(",\"contradicted_lemmas\":{}", list(&self.contradicted_lemmas))
        };
        format!(
            "{{\"version\":1,\"command\":\"prove\",\"outcome\":{},\"status\":{},\"exit_code\":{}{top_cause},\"message\":{},\"saved\":{},\"open\":[{}],\"tries\":[{}],\"limits\":[{}],\"findings\":[{}],\"proof\":[{}],\"wrote\":{},\"added\":{},\"removed\":{},\"notes\":{},\"suggested\":{},\"next\":{},\"not_checked\":{},\"unproved\":[{}]{untriggered_field}{unreachable_covers_field}{suggested_by_field}{contradicted_field}}}",
            quoted(status),
            quoted(status),
            self.code,
            quoted(&headline),
            self.saved.map_or_else(|| "null".into(), quoted),
            open.collect::<Vec<_>>().join(","),
            tries.collect::<Vec<_>>().join(","),
            limits.join(","),
            findings.collect::<Vec<_>>().join(","),
            facts.collect::<Vec<_>>().join(","),
            self.wrote.as_ref().map_or_else(|| "null".into(), |f| quoted(&f.display().to_string())),
            list(&self.added),
            list(&self.removed),
            list(&self.notes),
            self.offer.as_ref().map_or_else(|| "null".into(), |o| format!("{{\"fact\":{},\"proved\":{}}}", quoted(&o.fact), o.holds)),
            self.next.as_ref().map_or_else(|| "null".into(), |n| quoted(n)),
            list(&self.not_checked),
            unproved.collect::<Vec<_>>().join(","),
        )
    }
}

/// `finding`, of the built-in claim `id`, which a proof by cases did not prove.
fn builtin(finding: Finding, id: &str, reason: &str, cause: Option<danger_rt::claims::Cause>) -> Finding {
    let kind = if id == "panic" { danger_rt::claims::Kind::Panic } else { danger_rt::claims::Kind::Overflow };
    finding.about(crate::formal::claims::Subject {
        kind,
        id: id.to_owned(),
        reason: reason.to_owned(),
        stuck: None,
        elsewhere: false,
        run: None,
        movers: Vec::new(),
        taken: false,
        declined: cause.is_some(),
        cause,
        trace: None,
        next: "add a `lemma` to the spec that rules out the state before".to_owned(),
    })
}

/// `danger prove --spec` case by case: see [`super::super::cases`].
fn by_case(request: &Request, module: &str, program: &Program, plan: &crate::spec_proof::Plan, spec: &str, relower: Option<&super::super::cases::Relower<'_>>) -> Result<Answer, String> {
    use super::super::cases::Fate;
    if request.check || !request.tries.is_empty() {
        return Err("a proof by cases saves no facts, so it takes neither --check nor --try: state a fact as a `lemma` in the spec".into());
    }
    if let Err(why) = crate::formal::z3::prepare() {
        return Ok(Answer { code: REFUSED, headline: Halt::Failed(why).to_string(), ..Answer::default() });
    }
    // Overflows are a claim of their own, which `--only` may leave out.
    let overflows = request.only.is_empty() || request.only.iter().any(|o| o == "overflow");
    let outcome = super::super::cases::prove_split(program, &request.variants, plan, spec, overflows, relower)?;
    let mut findings = Vec::new();
    let analysis = "z3-cases";
    let covered = outcome.covers.is_empty();
    let mut cause = None;
    for (action, split, state) in &outcome.covers {
        let why = match state {
            Ok(values) => {
                let shown: Vec<String> = values.iter().take(48).map(|(n, v)| format!("{n} = {v}")).collect();
                format!("a state where every claim holds and the guard does, but a split word is outside its domain:\n    before (words that are not 0): {}", if shown.is_empty() { "nothing".to_owned() } else { shown.join(", ") })
            }
            Err(why) => {
                if why.contains("gave up") {
                    cause = Some(danger_rt::claims::Cause::GaveUp);
                }
                why.clone()
            }
        };
        findings.push(Finding::error(module, analysis, None, format!("the split of `{action}` on {split} does not cover its steps: {why}")));
    }
    for cti in &outcome.panics {
        findings.push(builtin(Finding::error(module, analysis, None, format!("`panic` is not proved: a step may panic, from a state where every claim holds:\n{}", cti.text("    "))), "panic", "a step may panic", None));
    }
    for cti in &outcome.overflows {
        findings.push(builtin(Finding::error(module, analysis, None, format!("`overflow` is not proved: a step may overflow, from a state where every claim holds:\n{}", cti.text("    "))), "overflow", "a step may overflow", None));
    }
    let giveup_detail = match &outcome.largest_giveup {
        Some((_, total, Some((desc, line, delta)))) => {
            format!("too large, not refuted ({total} terms; largest sub-term: {desc} at line {line}, {delta} terms)")
        }
        Some((_, total, None)) => format!("too large, not refuted ({total} terms)"),
        None => "too large, not refuted".to_owned(),
    };
    let gave_up = |what: &str, steps: &[String]| format!("`{what}` is not proved: z3 gave up on it across {} step{}: {} ({giveup_detail})", steps.len(), if steps.len() == 1 { "" } else { "s" }, steps.iter().take(8).map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", "));
    if !outcome.unknown_panics.is_empty() {
        findings.push(builtin(Finding::error(module, analysis, None, gave_up("panic", &outcome.unknown_panics)), "panic", "z3 gave up on it", Some(danger_rt::claims::Cause::GaveUp)));
    }
    if !outcome.unknown_overflows.is_empty() {
        findings.push(builtin(Finding::error(module, analysis, None, gave_up("overflow", &outcome.unknown_overflows)), "overflow", "z3 gave up on it", Some(danger_rt::claims::Cause::GaveUp)));
    }
    // From states where every claim holds, which is every reachable state once each claim is proved.
    let all_proved = outcome.settled && outcome.claims.iter().all(|c| matches!(c.3, Fate::Proved)) && outcome.covers.is_empty();
    let builtins_hold = |ctis: &[super::super::cases::Cti], unknown: &[String]| all_proved && ctis.is_empty() && unknown.is_empty();
    let within = outcome.limits.text(program);
    let panic_proved = builtins_hold(&outcome.panics, &outcome.unknown_panics);
    if panic_proved {
        findings.push(Finding::pass(module, analysis, None, format!("`panic`: no step panics, for runs of every length{within}, by cases (z3)")));
    }
    let overflow_proved = overflows && builtins_hold(&outcome.overflows, &outcome.unknown_overflows);
    if overflow_proved {
        findings.push(Finding::pass(module, analysis, None, format!("`overflow`: no step overflows, for runs of every length{within}, by cases (z3)")));
    }
    let mut proved = 0;
    for (name, line, lemma, fate) in &outcome.claims {
        let kind = if *lemma { "lemma" } else { "invariant" };
        let finding = match fate {
            Fate::Proved => {
                proved += 1;
                Finding::pass(module, analysis, Some(*line), format!("{kind} `{name}`: proved for runs of every length{within}, by cases, whatever its arithmetic overflows to (z3)"))
            }
            Fate::Broken(_, Some(run)) => Finding::error(
                module,
                analysis,
                Some(*line),
                format!("{kind} `{name}` is broken: a run reaches a state that violates it:\n{}", run.text()),
            ),
            Fate::Broken(ctis, None) => Finding::error(
                module,
                analysis,
                Some(*line),
                format!(
                    "{kind} `{name}` is not proved: it is not inductive. {} counterexample{} to induction, which a run may never reach:\n{}",
                    ctis.len(),
                    if ctis.len() == 1 { "" } else { "s" },
                    ctis.iter().map(|c| c.text("    ")).collect::<Vec<_>>().join("\n")
                ),
            ),
            Fate::Initial(why) => Finding::error(module, analysis, Some(*line), format!("{kind} `{name}` is broken: {why}")),
            Fate::Unknown(steps) => Finding::error(module, analysis, Some(*line), format!("{kind} `{name}` is not proved: z3 gave up on it across {} step{}: {} ({giveup_detail})", steps.len(), if steps.len() == 1 { "" } else { "s" }, steps.iter().take(8).map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", "))),
            Fate::Unsettled(why) => Finding::error(module, analysis, Some(*line), format!("{kind} `{name}` is not proved: {why}")),
        };
        findings.push(crate::formal::by_cases_of(finding, name, fate, covered, &request.variants, program, &outcome.limits));
    }
    let all = outcome.claims.len();
    let settled = proved == all && covered && panic_proved && (overflow_proved || !overflows);
    let broken = outcome.claims.iter().any(|c| matches!(c.3, Fate::Initial(_) | Fate::Broken(_, Some(_))));
    // A spec's actions are processes that each take one lock and never wait inside it.
    findings.push(Finding::pass(module, analysis, None, "`deadlock`: no state is stuck, since each step of a spec is one action under one lock that waits for nothing".to_owned()));
    let open: Vec<&str> = [("`panic`", !panic_proved), ("`overflow`", overflows && !overflow_proved)].into_iter().filter(|o| o.1).map(|o| o.0).collect();
    let headline = if settled {
        format!("proved by cases: {all} claims, and that no step panics{}", if overflows { " or overflows" } else { "" })
    } else if proved == all && covered {
        format!("not proved: {}, though the {all} claims are proved by cases", open.join(" and "))
    } else {
        format!("not proved: {proved} of {all} claims by cases")
    };
    let has_cti = !outcome.panics.is_empty()
        || !outcome.overflows.is_empty()
        || !outcome.covers.is_empty()
        || outcome.claims.iter().any(|c| matches!(c.3, Fate::Broken(..) | Fate::Initial(_)));
    let next = (!settled).then(|| {
        if !has_cti && !outcome.gave_up.is_empty() {
            format!("too large, not refuted (no counterexample): split on a deciding word or action parameter (`split on ...`), or shrink the largest sub-term ({giveup_detail})")
        } else {
            "add a `lemma` to the spec that rules out each counterexample's state before, then run this again".to_owned()
        }
    });
    // Each claim is proved from states where every claim holds, so one stands only when they all do.
    let facts = if all_proved { outcome.claims.iter().map(|c| (c.0.clone(), Vec::new())).collect() } else { Vec::new() };
    Ok(Answer { code: if settled { SETTLED } else if broken { BROKEN } else { UNDECIDED }, cause, headline, findings, facts, notes: outcome.notes, next, ..Answer::default() })
}

/// The name of the claim that stands in for the declared ones when `--only` names built-in claims
/// alone, since a proof needs one.
const ONLY_TRUE: &str = "__dg_only";

/// `program` with only the claims that `--only` and `--assume` name **as obligations**. F6.10:
/// `--only` limits what is reported, not what is assumed — every other declared claim stays in the
/// program and is assumed at both endpoints of each consecution this run asks (recorded in
/// [`super::ONLY_GIVEN`]), the standard rule for a claim of a conjunction proved claim by claim.
fn only(request: &Request, program: Program) -> Result<Program, String> {
    let declared: Vec<&str> = program.invariants.iter().chain(&program.lemmas).chain(&program.transitions).map(|c| c.name.as_str()).collect();
    for name in request.only.iter().chain(&request.assume) {
        if !declared.contains(&name.as_str()) && !BUILT_IN.contains(&name.as_str()) {
            return Err(format!("--only {name}: no claim of {} has that name; its claims are {}", request.file.display(), declared.iter().chain(&BUILT_IN).map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ")));
        }
    }
    if let Some(name) = request.assume.iter().find(|a| !program.lemmas.iter().chain(&program.invariants).any(|l| l.name == **a)) {
        return Err(format!("--assume {name}: assume an invariant or a lemma"));
    }
    let kept = |name: &str| request.only.iter().chain(&request.assume).any(|n| n == name);
    // The claims the flag leaves out of the proof stay hypotheses at both endpoints of every step.
    let given = program.invariants.iter().chain(&program.lemmas).chain(&program.transitions).filter(|c| !kept(&c.name)).map(|c| c.name.clone());
    let _ = super::ONLY_GIVEN.set(given.collect());
    let mut out = program;
    let first = out.invariants.first().or(out.lemmas.first()).cloned();
    out.acceptances.retain(|a| kept(&a.claim) || BUILT_IN.contains(&a.claim.as_str()));
    let obligation = |c: &crate::ast::Invariant| request.only.contains(&c.name);
    if !out.invariants.iter().chain(&out.lemmas).chain(&out.transitions).any(obligation) {
        let Some(mut stand_in) = first else { return Ok(out) };
        stand_in.name = ONLY_TRUE.to_owned();
        let line = stand_in.expr.first().map_or(1, |f| f.line);
        stand_in.expr = crate::lexer::lex("true").unwrap_or_default().into_iter().map(|t| crate::lexer::Token { line, ..t }).collect();
        out.invariants.push(stand_in);
    }
    Ok(out)
}

/// Whether some finding is a proof of `claim`, and not of a claim that rests on it.
fn proves(findings: &[Finding], claim: &str) -> bool {
    findings.iter().any(|f| f.severity == Severity::Pass && is_of(f, claim))
}

/// `out` with only what it says of the claims that `--only` and `--assume` name, and its verdict
/// theirs. `lacks` has the claims that the proof assumed and no run has proved.
fn narrowed(request: &Request, mut out: Answer, lacks: &[String]) -> Answer {
    if request.only.is_empty() {
        return out;
    }
    let names: Vec<&String> = request.only.iter().chain(&request.assume).collect();
    let about = |f: &Finding| names.iter().any(|n| f.message.contains(&format!("`{n}`")) || f.subject.as_ref().is_some_and(|s| s.id == **n));
    out.findings.retain(|f| about(f) || f.severity == Severity::Info || (f.severity == Severity::Error && !f.message.contains('`')));
    out.findings.retain(|f| !f.message.contains(&format!("`{ONLY_TRUE}`")));
    out.open.retain(|o| request.only.contains(&o.claim));
    out.untriggered.retain(|(claim, _)| request.only.contains(claim));
    if !request.assume.is_empty() {
        out.notes.push(format!("assumed {}, which an earlier run of this file proved", request.assume.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(" and ")));
    }
    if let Some(given) = super::ONLY_GIVEN.get().filter(|g| !g.is_empty()) {
        let word = if given.len() == 1 { "claim is" } else { "claims are" };
        out.notes.push(format!("the file's other {} {word} assumed at both ends of every step: --only limits what is reported, not what is assumed", given.len()));
    }
    out.facts.retain(|(claim, _)| claim != ONLY_TRUE);
    let failing = out.findings.iter().any(|f| matches!(f.severity, Severity::Error | Severity::Warning));
    let silent: Vec<String> = request.only.iter().filter(|c| !proves(&out.findings, c)).map(|c| format!("`{c}`")).collect();
    let listed = request.only.iter().map(|c| format!("`{c}`")).collect::<Vec<_>>().join(" and ");
    if !failing && !silent.is_empty() && matches!(out.code, SETTLED | UNDECIDED) {
        out.code = UNDECIDED;
        let why = if out.headline.is_empty() || out.headline.starts_with("every ") { "this run gave no proof of it".into() } else { out.headline };
        out.headline = format!("{}: not proved: {why}", silent.join(" and "));
    } else if !failing && out.open.is_empty() && out.code != INVALID && out.code != REFUSED {
        out.code = SETTLED;
        out.headline = format!("{listed} {} proved", if request.only.len() == 1 { "is" } else { "are" });
        out.next = None;
        if !lacks.is_empty() {
            let given = self::listed(lacks);
            for f in out.findings.iter_mut().filter(|f| f.severity == Severity::Pass) {
                f.message = format!("{}, given {given}", f.message);
                if let Some(c) = &mut f.certificate {
                    c.given.extend(lacks.iter().cloned());
                }
            }
            out.code = UNDECIDED;
            out.headline = format!("{listed} {} proved only given {given}, which no run of this file has proved", if request.only.len() == 1 { "is" } else { "are" });
            out.open = request.only.iter().map(|claim| Open { claim: claim.clone(), given: lacks.to_vec(), why: format!("its proof assumes {given}") }).collect();
            out.next = Some(again(&request.file, &request.variants));
        }
    } else if out.code == SETTLED {
        out.code = UNDECIDED;
        out.headline = format!("{listed}: not proved");
    }
    out
}

/// The claims that runs of `danger prove` proved of a file exactly as it is now, for `--assume`. A
/// claim proved while assuming others is proved with them: every claim of the ledger holds at the start
/// and is kept by every step from a state where the claims it assumed hold, and those are in the
/// ledger too, so together they are inductive.
struct Ledger {
    path: Option<PathBuf>,
}

impl Ledger {
    fn of(source: &crate::Source, request: &Request) -> Ledger {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        // The binary too: a lemma is assumed only once this prover proved it, so a fixed prover
        // never takes the word of the one it replaces.
        let said = format!("{}\0{:?}\0{:?}\0{:?}\0{}\0{}", source.text, request.variants, request.model, request.spec, crate::home::RUNTIME_HASH, crate::daemon::current_exe_stamp());
        for b in said.bytes() {
            hash ^= u64::from(b);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        Ledger { path: Some(source.home.work.join("proved").join(format!("{}-{hash:016x}", source.stem))) }
    }

    fn read(&self) -> Vec<String> {
        self.path.as_ref().and_then(|p| std::fs::read_to_string(p).ok()).map(|t| t.lines().map(str::to_owned).collect()).unwrap_or_default()
    }

    /// The claims that `--only` assumes and that are not here.
    fn lacks(&self) -> Vec<String> {
        let all = self.read();
        super::ONLY_GIVEN.get().into_iter().flatten().filter(|g| !all.contains(g)).cloned().collect()
    }

    /// Adds each declared claim that `out` proves.
    fn record(&self, program: &Program, request: &Request, out: &Answer) {
        let Some(path) = &self.path else { return };
        if request.check || !request.tries.is_empty() {
            return;
        }
        let mut all = self.read();
        // A claim proved with `--only` rests on the claims the flag assumed but this run did not
        // prove (F6.10); it joins the ledger only once they are there, so a later `--assume` never
        // takes an unproved assumption's word.
        if !request.only.is_empty() && !self.lacks().is_empty() {
            return;
        }
        let declared = program.invariants.iter().chain(&program.lemmas).map(|c| c.name.as_str()).filter(|n| *n != ONLY_TRUE);
        let proved: Vec<&str> = declared
            .filter(|n| out.findings.iter().any(|f| f.severity == Severity::Pass && is_of(f, n) && is_unlimited(program, f)))
            .filter(|n| !out.findings.iter().any(|f| f.severity == Severity::Error && f.message.contains(&format!("`{n}`"))))
            .collect();
        if proved.is_empty() {
            return;
        }
        all.extend(proved.into_iter().map(str::to_owned).filter(|n| request.assume.iter().all(|a| a != n)));
        all.sort();
        all.dedup();
        if let Some(dir) = path.parent() {
            let _ = std::fs::create_dir_all(dir);
        }
        let _ = write(path, &(all.join("\n") + "\n"));
    }
}

/// Whether `found` tells of the claim `name`: by its certificate, or by its words if it has none.
fn is_of(found: &Finding, name: &str) -> bool {
    found.certificate.as_ref().is_some_and(|c| c.invariant == name) || found.message.contains(&format!("`{name}`:"))
}

/// Whether the proof that `found` tells of covers every run, past any overflow and panic and for every
/// size that the program allows. Another proof may assume only such a claim, since it would not say
/// where the claim stops. Only a lemma outside a spec has no certificate, so its words decide.
fn is_unlimited(program: &Program, found: &Finding) -> bool {
    use crate::formal::{claims::are_stated, Arithmetic, ParamScope};
    if let Some(c) = &found.certificate {
        let every = c.params.iter().all(|(_, scope)| *scope == ParamScope::Every);
        return every && c.arithmetic == Arithmetic::Wraps && c.outlives_panics && c.given.is_empty() && are_stated(program, &c.bounds);
    }
    let said = &found.message;
    if [", up to the first ", ", only with ", ", provided "].iter().any(|limit| said.contains(limit)) {
        return false;
    }
    let Some((_, limits)) = said.split_once(" where ") else { return true };
    let limits = limits.trim_end_matches(" (z3)").split(';').next().unwrap_or_default();
    are_stated(program, &limits.split(" and ").map(str::to_owned).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`is_unlimited`] knows the limits of a lemma by the words of its finding, so each way to put a
    /// limit in words is held to it here, as the prover prints it.
    #[test]
    fn a_proof_with_any_limit_is_not_unlimited() {
        use crate::formal::{claims::covers, Arithmetic, Certificate, Engine, MemoryOrder, ParamScope};
        let read = |source: &str| crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap().for_build(Only::Model);
        let program = read("param N: usize = 3; model { constraint N <= 9; } shared x: usize = 0; proc p { store x = N; } invariant c: x <= N;");
        let whole = Certificate {
            kind: Kind::Invariant,
            invariant: "c".into(),
            engine: Engine::Control,
            variants: Vec::new(),
            params: vec![("N".into(), ParamScope::Every)],
            assumptions: Vec::new(),
            bounds: Vec::new(),
            order: MemoryOrder::SequentiallyConsistent,
            arithmetic: Arithmetic::Wraps,
            outlives_panics: true,
            given: Vec::new(),
        };
        let both = |c: &Certificate| {
            let by_words = Finding::pass("m", "lemma", None, format!("`c`: {}", covers(c, &program)));
            let by_data = Finding { certificate: Some(c.clone()), ..Finding::pass("m", "lemma", None, "`c`: proved") };
            [is_unlimited(&program, &by_words), is_unlimited(&program, &by_data)]
        };
        assert_eq!(both(&whole), [true; 2]);
        assert_eq!(both(&Certificate { bounds: vec!["N <= 9".into()], ..whole.clone() }), [true; 2], "the model says so itself");
        for limited in [
            Certificate { params: vec![("N".into(), ParamScope::Only("3".into()))], ..whole.clone() },
            Certificate { bounds: vec!["N <= 4".into()], ..whole.clone() },
            Certificate { arithmetic: Arithmetic::UntilOverflow, ..whole.clone() },
            Certificate { outlives_panics: false, ..whole.clone() },
        ] {
            assert_eq!(both(&limited), [false; 2], "{}", covers(&limited, &program));
        }
        if !super::super::super::super::live_z3() {
            return;
        }
        for (limit, source) in [
            ("an overflow", "shared x: u8 = 0; shared s: u8 = 0; proc p { loop { fetch x += 1; store s = 1; } } lemma c: s == 0 || x >= 1; invariant d: s <= 1;"),
            ("a panic", "shared x: u64 = 0; proc p { let v: u64 = choose(0..9); assert!(v < 5); store x = v; } lemma c: x < 5; invariant d: x < 9;"),
        ] {
            let program = read(source);
            let found = super::super::super::findings(&program, BUDGET);
            let of_lemma = |f: &&Finding| f.severity == Severity::Pass && f.message.starts_with("lemma `");
            let told: Vec<&Finding> = found.iter().filter(of_lemma).collect();
            assert!(!told.is_empty(), "up to {limit}: {found:?}");
            for f in told {
                let by_words = Finding { certificate: None, ..f.clone() };
                assert!(!is_unlimited(&program, &by_words), "up to {limit}: {}", f.message);
            }
        }
    }

    #[test]
    fn a_chosen_claim_that_no_finding_proves_is_not_called_proved() {
        let request = Request { only: vec!["a".into(), "b".into()], ..Request::default() };
        let pass = |name: &str| Finding::pass("m", "unbounded", None, format!("lemma `{name}`: proved for runs of every length"));
        let told = |findings: Vec<Finding>, code| {
            let out = narrowed(&request, Answer { code, findings, headline: "the limit is spent".into(), ..Answer::default() }, &[]);
            (out.code, out.headline)
        };
        for code in [SETTLED, UNDECIDED] {
            assert_eq!(told(vec![pass("a"), pass("b")], code), (SETTLED, "`a` and `b` are proved".into()));
            assert_eq!(told(vec![pass("a")], code), (UNDECIDED, "`b`: not proved: the limit is spent".into()));
            assert_eq!(told(Vec::new(), code), (UNDECIDED, "`a` and `b`: not proved: the limit is spent".into()));
            let rests = Finding::pass("m", "induction", None, "`a`: proved, provided `b` holds".to_owned());
            assert_eq!(told(vec![rests], code).0, UNDECIDED);
            let out = narrowed(&request, Answer { code, findings: vec![pass("a"), pass("b")], ..Answer::default() }, &["c".into()]);
            assert_eq!((out.code, out.open.len()), (UNDECIDED, 2));
            assert!(out.findings.iter().all(|f| f.message.ends_with("every length, given `c`")), "{:?}", out.findings);
        }
    }

    #[test]
    fn facts_too_costly_to_try_by_themselves_start_the_whole_search() {
        if !super::super::super::super::live_z3() {
            return;
        }
        let source = "shared a: u32 = 0; shared b: u32 = 0; proc p { loop { fetch a += 2; fetch b += 2; } } invariant seven: a != 7 && b != 7;";
        let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap().for_build(Only::Model);
        let tries = ["a % 2 == 0", "b % 2 == 0"].map(|f| Fact { tried: true, ..Fact::parse(f).unwrap() });
        let file = std::env::temp_dir().join(format!("danger-costly-{}.dg", std::process::id()));
        let request = Request { file: file.clone(), tries: tries.to_vec(), offering: 1, ..Request::default() };
        let answer = decide(&request, "test", &program).unwrap();
        std::fs::remove_file(beside(&file)).unwrap();
        assert_eq!((answer.code, answer.headline.as_str()), (SETTLED, "every invariant is proved"));
        assert!(answer.tries.len() == 2 && answer.tries.iter().all(|t| t.1 == "completes"), "{:?}", answer.tries);
    }
}
