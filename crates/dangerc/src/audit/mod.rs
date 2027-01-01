//! `danger audit`: breaks the program on purpose and reports each break that no claim notices.

pub mod breaks;
pub mod cheat;
mod explored;
mod gen;
pub mod lemmas;
mod mutate;
pub mod report;
mod written;
#[cfg(test)]
mod tests;

use std::ffi::OsString;
use std::io::{BufRead, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::ast::{Expectation, Program, Property, StmtKind, Tokens, Verdict};
use crate::backend::{code_of, ExploreOutput};
use crate::lexer::render;
use crate::sema::{self, free_identifiers};
use crate::{helpers, lexer, located, quick, write_if_changed, Source, CHECKER_PROFILE};
use breaks::Break;

/// How a broken program differs from the original, step by step.
#[derive(Debug, Clone)]
pub struct Taken {
    pub who: String,
    pub from: String,
    pub changes: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Status {
    /// A claim fails on a real run of it.
    Noticed,
    /// The checker gives it no pass, though no claim fails.
    Refused,
    /// No process, end or claim can tell it from the original.
    Same,
    /// It shows nothing new, and can no longer end in every way the original can.
    Fewer,
    /// Only messages that nobody receives differ.
    Unreceived,
    /// No claim notices it. It gives shared state new values, and no process reads them.
    Unread,
    /// No claim notices it, though a process, the end or the progress of the program differs.
    Unnoticed,
    /// A comparison in a claim is turned around, and the claim still holds.
    Untested,
    Undecided,
    /// The model never runs the statement.
    Unreached,
}

impl Status {
    /// Whether no claim notices the break, and it is not one that makes no difference.
    fn is_gap(&self) -> bool {
        matches!(self, Status::Unnoticed | Status::Unread | Status::Fewer | Status::Unreceived | Status::Untested)
    }
}

#[derive(Debug, Clone)]
pub struct Finding {
    pub made: Break,
    pub status: Status,
    pub detail: String,
    pub run: Vec<Taken>,
    /// What to do about a gap for which no claim could be worked out.
    pub hint: String,
    pub accepted: Option<String>,
}

/// A claim that the original keeps and the named breaks do not.
#[derive(Debug, Clone)]
pub struct Suggestion {
    pub line: String,
    /// The line of the file it goes before, or nothing when it is an item of its own.
    pub before: Option<u32>,
    /// The lines that need a label ahead of them, which the claim names [`label`].
    pub labels: Vec<Mark>,
    pub breaks: Vec<usize>,
}

/// A statement or a state of a machine that a suggested claim asks about.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Mark {
    line: u32,
    state: bool,
}

impl Mark {
    fn read(text: &str) -> Option<Self> {
        let line = text.strip_prefix('s');
        Some(Mark { line: line.unwrap_or(text).parse().ok()?, state: line.is_some() })
    }

    fn label(self) -> String {
        format!("{SUGGESTED}at_{}", self.line)
    }

    /// What to write for it, and where.
    fn code(self) -> String {
        if self.state { format!("entry {{ label {}; }}", self.label()) } else { format!("label {};", self.label()) }
    }

    pub fn told(self) -> String {
        format!("`{}` {} line {}", self.code(), if self.state { "after" } else { "before" }, self.line)
    }
}

/// Something about the claims themselves that a reader can see without running anything.
#[derive(Debug, Clone)]
pub struct Remark {
    pub id: String,
    pub line: u32,
    pub reason: String,
    pub next: String,
    pub accepted: Option<String>,
}

#[derive(Debug, Default)]
pub struct Audit {
    pub variants: Vec<String>,
    pub model: Option<String>,
    pub states: usize,
    /// What stopped the search of the original before its end: `states` or `memory`.
    pub cut: Option<String>,
    /// The bytes of one state, and the bytes the original's states may take.
    pub bound: Option<(usize, usize)>,
    /// The states the original may keep, and what sets that number: `max-states`, `memory-mb`,
    /// `memory` (the fixed memory bound), `quick` or `default`.
    pub budget: Option<(usize, String)>,
    pub findings: Vec<Finding>,
    pub suggestions: Vec<Suggestion>,
    /// Claims to try for a break whose suggestion does not stand.
    spares: Vec<Suggestion>,
    lasts: Vec<Suggestion>,
    pub remarks: Vec<Remark>,
    /// Ablation results for declared `lemma`s (empty when the model has no lemmas or in `--quick` mode).
    pub lemmas: Vec<lemmas::LemmaAudit>,
    /// Precondition ablation and postcondition weakness results for contracted `fn` items.
    pub contracts: Vec<crate::formal::control::contracts::ContractAudit>,
    /// Adversarial "cheat" synthesis results for contracted `fn` items with `#[ensures]`.
    pub cheats: Vec<cheat::CheatAudit>,
    /// Why the original itself could not be audited: `broken`, `refused`, `vacuous` or `undecided`, the
    /// claim, and the reason.
    pub stopped: Option<(String, String, String)>,
    /// Why the audit has nothing to break, when the model has no process: its breaks are of
    /// processes' statements, so a spec alone gets none, and no break is not a strong claim.
    pub nothing: Option<String>,
    /// `cover` goals reached and not reached while exploring the original program.
    pub covered: Vec<String>,
    pub uncovered: Vec<String>,
    /// Acceptances of a gap that is not there, each with its line and what is so instead.
    pub stale: Vec<(String, u32, String)>,
    pub build_seconds: f64,
    pub run_seconds: f64,
    /// Whether the unoptimized checker took longer than building an optimized one does.
    long: bool,
}

/// How long an unoptimized checker runs before we decide whether to finish it or build an optimized
/// one instead: at least this long, and never shorter than its own build took.
const SOON: Duration = Duration::from_secs(2);
/// A quick audit is bounded by its states.
const UNBOUNDED: Duration = Duration::from_secs(600);

/// How the checker is built. A quick one compiles in a fraction of the time and runs slower. What it
/// answers is the same.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Build {
    Quick,
    Optimized,
}

#[derive(Debug, Default, Clone)]
pub struct Request {
    pub file: PathBuf,
    /// The package whose models are audited, one after the other. Then `file` is one of them.
    pub package: Option<PathBuf>,
    pub json: bool,
    pub verbose: bool,
    pub variants: Vec<String>,
    pub model: Option<String>,
    pub states: Option<usize>,
    /// `--memory-mb N`: what the states may take, in place of the fixed bound.
    pub memory_mb: Option<usize>,
    /// `--protect-specs <git-ref>`: fail if claims/specs were weakened relative to `<git-ref>`.
    pub protect_specs: Option<String>,
    /// `--receipt <file.json>`: emit a tamper-evident verification proof receipt.
    pub receipt: Option<PathBuf>,
    /// `--suggest`: print Z3-verified contract-strengthening suggestions for `cheat_accepted` findings.
    pub suggest: bool,
    /// `--refuse <file.json>`: persist rejected cheat counterexamples and fail if any previously refused cheat is still accepted.
    pub refuse: Option<PathBuf>,
    /// Feature selection flags forwarded to Cargo contract linking.
    pub selection: crate::cargo::Selection,
    /// For `danger test`: a quick audit or none, and no claims to add.
    pub quick: bool,
}

/// The runtime library keeps the settings it has in every other checker, so it is built once.
const QUICK_PROFILE: &str = "[profile.release]\ndebug = 0\nopt-level = 0\npanic = \"unwind\"\noverflow-checks = true\n\n[profile.release.package.danger-rt]\ndebug = 1\nopt-level = 3\noverflow-checks = false\n";

/// How the name of every suggested claim starts.
const SUGGESTED: &str = "suggested_";

const USAGE: &str = "See `danger help audit`.";

fn request(args: &[OsString]) -> Result<Request, String> {
    let mut request = Request::default();
    let mut args = args.iter().map(|a| a.to_str().ok_or("`danger audit` arguments must be UTF-8"));
    let mut files = Vec::new();
    while let Some(arg) = args.next() {
        let arg = arg?;
        let mut value = |what: &str| args.next().transpose()?.map(str::to_string).ok_or(format!("{arg} takes {what}"));
        if let Some(feats) = arg.strip_prefix("--features=") {
            request
                .selection
                .features
                .extend(feats.split(',').filter(|f| !f.is_empty()).map(str::to_owned));
            continue;
        }
        match arg {
            "--json" | "--brief" | "--sarif" => request.json = true,
            "--verbose" | "-v" => request.verbose = true,
            "--variant" => request.variants.push(value("a name")?),
            "--model" => request.model = Some(value("a name")?),
            "--features" | "-F" => {
                let feats = value("a feature list")?;
                request
                    .selection
                    .features
                    .extend(feats.split(',').filter(|f| !f.is_empty()).map(str::to_owned));
            }
            "--no-default-features" => request.selection.no_default_features = true,
            "--all-features" => request.selection.all_features = true,
            "--protect-specs" => request.protect_specs = Some(value("a git ref")?),
            "--receipt" => request.receipt = Some(PathBuf::from(value("a file path")?)),
            "--suggest" => request.suggest = true,
            "--refuse" => request.refuse = Some(PathBuf::from(value("a file path")?)),
            "--max-states" => {
                let n = value("a positive integer")?;
                request.states = Some(n.replace('_', "").parse().ok().filter(|&n| n > 0).ok_or(format!("--max-states takes a positive integer, not `{n}`"))?);
            }
            "--memory-mb" => {
                let n = value("a positive integer")?;
                request.memory_mb = Some(n.replace('_', "").parse().ok().filter(|&n| n > 0).ok_or(format!("--memory-mb takes a positive integer, not `{n}`"))?);
            }
            flag if flag.starts_with('-') => return Err(format!("unknown option `{flag}`. {USAGE}")),
            file => files.push(PathBuf::from(file)),
        }
    }
    let [file] = &files[..] else { return Err(format!("`danger audit` takes one .dg file or one Cargo package. {USAGE}")) };
    let named = file.file_name().is_some_and(|name| name == "Cargo.toml");
    let package = if named { Some(file.parent().unwrap_or(Path::new(""))) } else { file.join("Cargo.toml").is_file().then_some(file.as_path()) };
    if package.is_none() && file.extension().is_none_or(|e| !matches!(e.to_str(), Some("dg" | "rs"))) {
        return Err(format!("{} is neither a .dg/.rs file nor a Cargo package. {USAGE}", file.display()));
    }
    request.package = package.map(Path::to_path_buf);
    request.file.clone_from(file);
    Ok(request)
}

/// The command. A bad input is reported here, because its exit code is not that of a verdict.
pub fn run(args: &[OsString]) -> Result<ExitCode, String> {
    if args.iter().any(|a| a == "--mutate") {
        return mutate::run(args);
    }
    let json = args.iter().filter_map(|a| a.to_str()).any(crate::cli::brief::asks_for_json);
    let audited = request(args).and_then(|request| match &request.package {
        Some(package) => {
            if let Some(git_ref) = &request.protect_specs {
                let pkg = if package.as_os_str().is_empty() { Path::new(".") } else { package.as_path() };
                let models = crate::cargo::model_modules(pkg)?;
                let files: Vec<PathBuf> = models.into_iter().map(|(_, f)| f).collect();
                let check = crate::protect_specs::check_files(&files, git_ref)?;
                if !check.is_ok() {
                    return Ok(crate::protect_specs::emit_failure("audit", package, &check, request.json));
                }
            }
            Ok(report::print_all(package, &of_package(package, &request)?))
        }
        None => {
            if let Some(git_ref) = &request.protect_specs {
                let check = crate::protect_specs::check_file(&request.file, git_ref)?;
                if !check.is_ok() {
                    return Ok(crate::protect_specs::emit_failure("audit", &request.file, &check, request.json));
                }
            }
            Ok(report::print(&request, &of_file(&request)?))
        }
    });
    audited.or_else(|message| {
        report::error(json, &message);
        Ok(ExitCode::from(4))
    })
}

fn of_file(request: &Request) -> Result<Audit, String> {
    if request.file.extension().is_some_and(|e| e == "rs") {
        let text = std::fs::read_to_string(&request.file)
            .map_err(|e| format!("cannot read {}: {e}", request.file.display()))?;
        let display = request.file.display().to_string();
        let locate = |e| crate::located(&display, &text, e);
        let tokens = crate::lexer::lex(&text).map_err(locate)?;
        let program = crate::parser::parse(tokens).map_err(locate)?;
        crate::deprecations::record(&display, &program.deprecations);
        return contract_audit(request, &program, &display, None);
    }
    let mut source = Source::load(&request.file)?;
    source.quiet_stderr = request.json;
    audit(&source, request)
}

fn contract_audit(
    request: &Request,
    program: &Program,
    display: &str,
    display_names: Option<&std::collections::BTreeMap<String, String>>,
) -> Result<Audit, String> {
    if !crate::formal::control::contracts::has_contracts(program) {
        return Err(crate::formal::control::contracts::none_in(display));
    }
    crate::formal::z3::prepare()?;
    let show = |s: &str| {
        display_names.map_or_else(|| s.to_owned(), |m| crate::cargo::contracts::demangle(m, s))
    };
    let mut contracts = crate::formal::control::contracts::audit(program, &request.variants);
    if contracts.is_empty() {
        return Err(format!("no contract of {display} is proved, so there is none to audit. Run `danger prove {display}` first"));
    }
    for c in &mut contracts {
        c.fn_name = show(&c.fn_name);
        c.reason = show(&c.reason);
    }
    let mut cheats = cheat::synthesize(program, &request.variants);
    for ch in &mut cheats {
        ch.fn_name = show(&ch.fn_name);
        ch.reason = show(&ch.reason);
        ch.cheats = ch.cheats.iter().map(|s| show(s)).collect();
        ch.suggestions = ch.suggestions.iter().map(|s| show(s)).collect();
        ch.ensures = ch.ensures.iter().map(|s| show(s)).collect();
    }
    if let Some(refuse_path) = &request.refuse {
        cheat::apply_refuse(&mut cheats, refuse_path)?;
    }
    Ok(Audit {
        variants: request.variants.clone(),
        model: request.model.clone(),
        contracts,
        cheats,
        ..Audit::default()
    })
}

/// A model of a package, and what its audit says or why there is none.
type Audited = (Request, Result<Audit, String>);

/// Audits each model of a package that has the case asked for.
fn of_package(package: &Path, request: &Request) -> Result<Vec<Audited>, String> {
    let package = if package.as_os_str().is_empty() { Path::new(".") } else { package };
    let mut models = crate::cargo::model_modules(package)?;
    if models.is_empty() {
        if !request.variants.is_empty() || request.model.is_some() || request.protect_specs.is_some() {
            return Err(format!("{} has no .dg models under src/", package.display()));
        }
        let file = package.join("Cargo.toml");
        let linked = crate::cargo::contracts::load(&file, &request.selection)?;
        crate::formal::z3::prepare()?;
        let report = crate::formal::control::contracts::verify_at("workspace", &file, &linked.program, &[]);
        if report.results.is_empty() || report.proved.len() != report.results.len() {
            return Err("prove every workspace contract with danger check --prove before auditing".into());
        }
        let audit = contract_audit(
            request,
            &linked.program,
            &file.display().to_string(),
            Some(&linked.display_names),
        )?;
        return Ok(vec![(Request { file, ..request.clone() }, Ok(audit))]);
    }
    if !request.variants.is_empty() || request.model.is_some() {
        let chosen = crate::Invocation { variants: request.variants.clone(), model: request.model.clone(), ..crate::Invocation::default() };
        models = crate::cargo::models::select(&chosen, models)?;
    }
    let one = |(_, file): (String, PathBuf)| {
        let request = Request { file, ..request.clone() };
        let audit = of_file(&request);
        (request, audit)
    };
    let mut out: Vec<Audited> = models.into_iter().map(one).collect();
    if request.variants.is_empty() && request.model.is_none() && request.protect_specs.is_none() {
        let manifest = package.join("Cargo.toml");
        if let Some(linked) = crate::cargo::contracts::try_load(&manifest, &request.selection)? {
            crate::formal::z3::prepare()?;
            let report = crate::formal::control::contracts::verify_at("workspace", &manifest, &linked.program, &[]);
            if report.results.is_empty() || report.proved.len() != report.results.len() {
                out.push((
                    Request { file: manifest, ..request.clone() },
                    Err("prove every workspace contract with danger check --prove before auditing".into()),
                ));
            } else {
                let audit = contract_audit(
                    request,
                    &linked.program,
                    &manifest.display().to_string(),
                    Some(&linked.display_names),
                );
                out.push((Request { file: manifest, ..request.clone() }, audit));
            }
        }
    }
    Ok(out)
}

/// The model block that a file writes for audits, when its default one is too large for them.
const MODEL: &str = "audit";

/// The first case that the file expects the local checker to pass. A plain one comes first.
fn passes(program: &Program) -> Option<&Expectation> {
    let pass = |e: &&Expectation| matches!(e.expected(true), Verdict::Pass | Verdict::Proved { .. });
    let plain = |e: &&Expectation| e.variants.is_empty() && e.model.is_none();
    program.expectations.iter().filter(pass).find(plain).or_else(|| program.expectations.iter().find(pass))
}

/// The variants and the model that an audit uses unless the command line names some.
fn case(source: &Source) -> Result<(Vec<String>, Option<String>), String> {
    let program = &source.program;
    let own = program.models.iter().any(|m| m.name.as_deref() == Some(MODEL)).then(|| MODEL.to_string());
    match passes(program) {
        Some(e) => Ok((e.variants.clone(), own.or(e.model.clone()))),
        None if program.expectations.is_empty() => Ok((Vec::new(), own)),
        None => Err(format!("{} expects no case to pass, so an audit has nothing to hold a broken program against. Name a case that passes with --variant or --model", source.display)),
    }
}

pub fn audit(source: &Source, request: &Request) -> Result<Audit, String> {
    let (mut variants, mut model) = (request.variants.clone(), request.model.clone());
    if variants.is_empty() && model.is_none() {
        (variants, model) = case(source)?;
    }
    source.validate_case(&variants, model.as_deref(), None)?;
    let mut audit = Audit { variants, model, remarks: remarks(&source.program), ..Audit::default() };
    if source.program.procs.is_empty() && !source.program.specs.is_empty() {
        audit.nothing = Some("the model is a `spec` alone, and an audit breaks the statements of processes, not a spec's actions".into());
    }
    let _lock = crate::home::lock(&source.crate_dir.join("audit"))?;
    let mir_reason = crate::cargo::models::reason(&source.program).or_else(|| {
        (!crate::covered::stands_alone(&source.program, &source.file, &source.text))
            .then(|| "it calls code outside its file".into())
    });
    if let Some(why) = mir_reason {
        explored::audit(source, request, &mut audit, &why)?;
        return Ok(audit);
    }
    let mut options = Vec::new();
    if let Some(states) = request.states {
        options.extend(["--max-states".to_string(), states.to_string()]);
    }
    if let Some(mb) = request.memory_mb {
        options.extend(["--memory-mb".to_string(), mb.to_string()]);
    }
    if request.quick {
        options.push("--quick".to_string());
    }
    let long = hint(source, &audit, "long");
    audit.long = !request.quick && long.exists();
    let output = checker(source, &mut audit, &[], &options, None)?;
    read(&output, &mut audit)?;
    if audit.long && Duration::from_secs_f64(audit.run_seconds) < SOON / 4 {
        let _ = std::fs::remove_file(&long);
    } else if audit.long {
        let _ = std::fs::write(&long, "");
    }
    if request.quick && audit.cut.is_none() && audit.states < SMALL {
        let _ = std::fs::remove_file(hint(source, &audit, "slow"));
    }
    audit.accept(&source.program, request);
    if request.quick {
        audit.suggestions.clear();
        audit.spares.clear();
        audit.lasts.clear();
    }
    audit.name_apart(&source.text);
    let turns = [(std::mem::take(&mut audit.suggestions), false), (std::mem::take(&mut audit.spares), false), (std::mem::take(&mut audit.lasts), true)];
    for (mut turn, last) in turns {
        for claim in &mut turn {
            claim.breaks.retain(|k| !audit.suggestions.iter().any(|s| s.breaks.contains(k)));
        }
        turn.retain(|s| !s.breaks.is_empty());
        let labels = turn.iter().filter(|s| !s.labels.is_empty()).cloned();
        let labelled: Vec<Suggestion> = labels.map(|s| Suggestion { line: String::new(), before: None, ..s }).collect();
        confirm(source, &mut audit, turn, &options);
        if last {
            let claims = beside_labels(source, &audit, labelled, &options);
            confirm(source, &mut audit, claims, &options);
        }
    }
    if !request.quick && audit.stopped.is_none() && lemmas::has_lemmas(&source.program) {
        audit.lemmas = lemmas::ablate(source, &audit.variants, audit.model.as_deref());
    }
    if !request.quick && audit.stopped.is_none() && crate::formal::control::contracts::has_contracts(&source.program) {
        audit.contracts = crate::formal::control::contracts::audit(&source.program, &audit.variants);
        audit.cheats = cheat::synthesize(&source.program, &audit.variants);
        if let Some(refuse_path) = &request.refuse {
            cheat::apply_refuse(&mut audit.cheats, refuse_path)?;
        }
    }
    Ok(audit)
}

/// What `danger test` says about the claims of a file whose cases all match: nothing when they
/// notice every break, or when no case expects a pass.
pub fn in_test(source: &Source) -> Option<report::Short> {
    if source.program.unwinds || passes(&source.program).is_none() {
        return None;
    }
    let request = Request { file: source.file.clone(), quick: true, ..Request::default() };
    Some(report::short(&request, audit(source, &request)))
}

impl Audit {
    /// Marks the gaps that the source accepts, and finds the acceptances that accept nothing. A
    /// break of a variant or another model may be made only there, so only the case that the
    /// file names first calls an acceptance stale.
    fn accept(&mut self, program: &Program, request: &Request) {
        if self.stopped.is_some() {
            return;
        }
        let default = request.variants.is_empty() && request.model.is_none();
        for accept in program.acceptances.iter().filter(|a| a.claim.starts_with("break_")) {
            let finding = self.findings.iter_mut().find(|f| f.made.id == accept.claim);
            let instead = match finding {
                Some(finding) if finding.status.is_gap() || finding.status == Status::Undecided => {
                    finding.accepted = Some(accept.reason.clone());
                    continue;
                }
                Some(finding) if finding.status == Status::Noticed => format!("`{}` notices it", finding.detail),
                Some(finding) if finding.status == Status::Refused => "the checker refuses that program".to_string(),
                Some(finding) if finding.status == Status::Unreached => "the model never runs that line".to_string(),
                Some(_) => "it shows nothing that the original does not".to_string(),
                None => "no break has that name".to_string(),
            };
            if default && self.cut.is_none() {
                self.stale.push((accept.claim.clone(), accept.line, instead));
            }
        }
        for variant in &program.variants {
            let covered = program.expectations.iter().any(|e| e.variants.contains(&variant.name));
            if let Some(accept) = program.acceptances.iter().find(|a| covered && a.claim == variant.name) {
                self.stale.push((accept.claim.clone(), accept.line, "an `expect` line runs that variant".to_string()));
            }
        }
        let open = |k: &usize| self.findings[*k].accepted.is_none();
        for suggestion in self.suggestions.iter_mut().chain(&mut self.spares).chain(&mut self.lasts) {
            suggestion.breaks.retain(open);
        }
        self.spares.retain(|s| !s.breaks.is_empty());
        self.lasts.retain(|s| !s.breaks.is_empty());
        self.suggestions.retain(|s| !s.breaks.is_empty());
    }

    /// Gives the suggested claims names that the file does not use yet.
    fn name_apart(&mut self, text: &str) {
        let number = |rest: &str| rest.split(|c: char| !c.is_ascii_digit()).next().and_then(|n| n.parse::<usize>().ok());
        let taken = text.split(SUGGESTED).skip(1).filter_map(number).max().unwrap_or(0);
        for suggestion in self.suggestions.iter_mut().chain(&mut self.spares).chain(&mut self.lasts) {
            let Some((before, rest)) = suggestion.line.split_once(SUGGESTED) else { continue };
            let Some(k) = number(rest) else { continue };
            suggestion.line = format!("{before}{SUGGESTED}{}{}", k + taken, &rest[k.to_string().len()..]);
        }
    }

}

/// Claims for the breaks that have none yet, found in the program that has the labels already. A label
/// adds states, and a claim worked out without it may fail in those.
fn beside_labels(source: &Source, audit: &Audit, mut labelled: Vec<Suggestion>, options: &[String]) -> Vec<Suggestion> {
    labelled.retain(|s| !s.breaks.iter().any(|k| audit.suggestions.iter().any(|s| s.breaks.contains(k))));
    let mut found = Vec::new();
    for with in writable(source, labelled) {
        let ids: Vec<String> = with.breaks.iter().map(|&k| audit.findings[k].made.id.clone()).collect();
        let mut again = Audit { variants: audit.variants.clone(), model: audit.model.clone(), long: audit.long, ..Audit::default() };
        if checker(source, &mut again, std::slice::from_ref(&with), options, Some((&ids, true))).and_then(|output| read(&output, &mut again)).is_err() {
            continue;
        }
        again.name_apart(&source.text);
        let claims = again.suggestions.into_iter().chain(again.spares).chain(again.lasts).filter(|s| s.before.is_none() && s.labels.is_empty());
        let first = found.len() + 1;
        found.extend(claims.enumerate().map(|(k, claim)| {
            let line = claim.line.replacen(SUGGESTED, &format!("{SUGGESTED}{}_", first + k), 1);
            Suggestion { line, labels: with.labels.clone(), before: None, breaks: with.breaks.clone() }
        }));
    }
    found
}

/// The claims whose assertions and labels can stand where they are meant to.
fn writable(source: &Source, mut claims: Vec<Suggestion>) -> Vec<Suggestion> {
    let starts = |line: u32| source.text.lines().nth(line as usize - 1).unwrap_or_default().split_whitespace().next();
    claims.retain(|s| s.before.into_iter().chain(s.labels.iter().filter(|mark| !mark.state).map(|mark| mark.line)).all(|line| !matches!(starts(line), Some("proc" | "machine" | "daemon" | "unfair" | "fn"))));
    let brace = |line: u32| source.text.lines().nth(line as usize - 1).is_some_and(|text| text.trim_end().ends_with('{'));
    claims.retain(|s| s.labels.iter().all(|mark| !source.text.contains(&mark.label()) && (!mark.state || brace(mark.line) && starts(mark.line + 1) != Some("entry"))));
    claims
}

/// Checks the suggested claims as the source would state them, and keeps those that the original
/// keeps and that a break they are meant for fails.
fn confirm(source: &Source, audit: &mut Audit, claims: Vec<Suggestion>, options: &[String]) {
    let mut waiting = vec![writable(source, claims)];
    while let Some(mut claims) = waiting.pop() {
        if claims.is_empty() {
            continue;
        }
        let only: Vec<String> = claims.iter().flat_map(|s| &s.breaks).map(|&k| audit.findings[k].made.id.clone()).collect();
        let mut again = Audit { variants: audit.variants.clone(), model: audit.model.clone(), long: audit.long, ..Audit::default() };
        let run = checker(source, &mut again, &claims, options, Some((&only, false))).and_then(|output| read(&output, &mut again));
        audit.build_seconds += again.build_seconds;
        audit.run_seconds += again.run_seconds;
        let before = claims.len();
        if let Some((_, claim, _)) = &again.stopped {
            let named = |line: &str| line.split([' ', ':']).nth(1) == Some(claim.split('[').next().unwrap_or_default());
            claims.retain(|s| if s.before.is_some() { claim != "panic" } else { !named(&s.line) });
        } else if run.is_ok() {
            for claim in &mut claims {
                claim.breaks.retain(|&k| again.findings.iter().any(|f| f.made.id == audit.findings[k].made.id && f.status == Status::Noticed));
            }
            claims.retain(|s| !s.breaks.is_empty());
            audit.suggestions.extend(claims);
            continue;
        }
        if claims.len() < before {
            waiting.push(claims);
        } else if before > 1 {
            let rest = claims.split_off(before / 2);
            waiting.extend([rest, claims]);
        }
    }
}

/// The file with the claims added to it.
fn with_claims(text: &str, claims: &[Suggestion]) -> String {
    let mut out = String::new();
    for (k, line) in text.lines().enumerate() {
        for claim in claims.iter().filter(|c| c.before == Some(k as u32 + 1)) {
            out.push_str(&format!("{}\n", claim.line));
        }
        let here = claims.iter().flat_map(|c| &c.labels).filter(|mark| mark.line + u32::from(mark.state) == k as u32 + 1);
        here.map(|mark| mark.code() + "\n").collect::<std::collections::BTreeSet<_>>().iter().for_each(|mark| out.push_str(mark));
        out.push_str(line);
        out.push('\n');
    }
    claims.iter().filter(|c| c.before.is_none()).for_each(|c| out.push_str(&format!("{}\n", c.line)));
    out
}

/// The source of the checker that holds every break, with `claims` added to the file.
fn lowered(source: &Source, audit: &mut Audit, claims: &[Suggestion]) -> Result<String, String> {
    let text = with_claims(&source.text, claims);
    let at = |e| located(&source.display, &text, e);
    let program = if claims.is_empty() {
        source.program.clone()
    } else {
        crate::parsed(&text, &source.file).map_err(at)?
    };
    program.check_inlined().map_err(at)?;
    let mut program = helpers::with_sources(&program, &source.file).map_err(at)?.for_search();
    let constraints = program.apply_model(audit.model.as_deref()).map_err(at)?;
    let (symbols, mut infos) = sema::analyze_for_search(&mut program).map_err(at)?;
    let broken = breaks::all(&program, &symbols, &mut infos, &audit.variants, claims.is_empty());
    audit.findings = broken
        .breaks
        .iter()
        .map(|made| Finding { made: made.clone(), status: Status::Undecided, detail: String::new(), run: Vec::new(), hint: String::new(), accepted: None })
        .collect();
    let words = lexer::lex(&source.text).map_err(at)?.into_iter().map(|t| t.text).collect();
    let code = gen::code(&program, &infos, &broken, &words);
    crate::model::generated(&broken.program, &symbols, &infos, &constraints, &source.stem, Some(&code)).map_err(at)
}

/// What the explorer says of `program` as it stands: a line that starts with `original`.
#[cfg(test)]
pub fn judged(program: &crate::ast::Program) -> Result<String, String> {
    let plain = |e| format!("{e:?}");
    let mut program = program.clone();
    let constraints = program.apply_model(None).map_err(plain)?;
    let (symbols, mut infos) = sema::analyze(&program).map_err(plain)?;
    let broken = breaks::all(&program, &symbols, &mut infos, &[], true);
    let code = gen::code(&program, &infos, &broken, &std::collections::HashSet::new());
    let text = crate::model::generated(&broken.program, &symbols, &infos, &constraints, "random", Some(&code)).map_err(plain)?;
    let said = crate::interpret::answers(&text, &[], &["--max-states", "60000", "--no-suggest", "--only", "none"])?;
    Ok(said.lines().filter(|l| !l.starts_with("bound\t")).map(|l| format!("{l}\n")).collect())
}

/// Whether an earlier audit left the optimized checker of this text.
fn is_optimized(source: &Source, variants: &[String], checker: &str) -> bool {
    let (runtime, shared, target) = (source.home.runtime(), source.home.shared(), source.home.work.join("danger-build"));
    let name = format!("{}-{}-audit", source.stem, source.key);
    quick::Quick { made: quick::Made::Fast, runtime: &runtime, shared: &shared, target: &target, source: Path::new(""), name: &name, variants }.is_built(checker)
}

fn compiled(source: &Source, variants: &[String], checker: &str, build: Build) -> Result<PathBuf, String> {
    let plain = build == Build::Quick;
    let dir = source.crate_dir.join(if plain { "audit-quick" } else { "audit" });
    let src = dir.join("src");
    std::fs::create_dir_all(&src).map_err(|e| format!("cannot create {}: {e}", src.display()))?;
    let bin = format!("{}-{}-audit{}", source.stem, source.key, if plain { "-quick" } else { "" });
    let package = source.checker_package(&format!("dg_{}_audit", source.stem), &bin);
    write_if_changed(&dir.join("Cargo.toml"), &format!("{package}[workspace]\n\n{}", if plain { QUICK_PROFILE } else { CHECKER_PROFILE }))?;
    write_if_changed(&src.join("check.rs"), checker)?;
    let target = source.home.work.join("danger-build");
    let (runtime, shared, text) = (source.home.runtime(), source.home.shared(), src.join("check.rs"));
    let made = if plain { quick::Made::Draft } else { quick::Made::Fast };
    let direct = quick::Quick { made, runtime: &runtime, shared: &shared, target: &target, source: &text, name: &bin, variants };
    if let quick::Built::Checker(binary, _) = direct.build() {
        return Ok(binary);
    }
    let mut cargo = Command::new("cargo");
    cargo.args(["build", "--release", "--quiet", "--bin", &bin, "--manifest-path"]).arg(dir.join("Cargo.toml")).env("CARGO_TARGET_DIR", &target);
    if !variants.is_empty() {
        cargo.arg("--features").arg(variants.join(","));
    }
    let built = quick::output(&mut cargo)
        .map_err(|e| {
            let missing = e.kind() == std::io::ErrorKind::NotFound;
            if missing {
                "cannot run cargo: cargo was not found on PATH. `danger audit` builds its checker with Cargo:\n  - if Rust is installed, add it to PATH (e.g. export PATH=$HOME/.cargo/bin:$PATH),\n  - otherwise install it from https://rustup.rs".to_string()
            } else {
                format!("cannot run cargo ({e}). `danger audit` builds its checker with Cargo: install Rust from https://rustup.rs and put cargo on PATH")
            }
        })?;
    if !built.status.success() {
        let shown: Vec<String> = String::from_utf8_lossy(&built.stderr).lines().take(12).map(str::to_string).collect();
        return Err(format!(
            "the audit's checker for {} does not compile. If `danger check {}` works, this is a defect of the audit. The generated file is {}.\n{}",
            source.display,
            source.display,
            src.join("check.rs").display(),
            shown.join("\n")
        ));
    }
    Ok(target.join("release").join(format!("{bin}{}", std::env::consts::EXE_SUFFIX)))
}

/// Remembers what a case took, so that the next run of it starts right.
fn hint(source: &Source, audit: &Audit, what: &str) -> PathBuf {
    source.crate_dir.join(format!("audit-{what}-{}-{}", audit.variants.join("+"), audit.model.as_deref().unwrap_or_default()))
}

/// A model of fewer states is worth interpreting again.
const SMALL: usize = 500;

/// How long the interpreter may take. It answers for most small models in a tenth of this, and a
/// compiled checker of the others is there after about as long.
const INTERPRETING: Duration = Duration::from_millis(1000);

/// What the checker prints, without building it, if the interpreter knows all of it and is done soon.
/// It runs in a process of its own, which can be stopped and may end in any way.
fn interpreted(source: &Source, audit: &Audit, checker: &str, options: &[String]) -> Option<String> {
    let slow = hint(source, audit, "slow");
    if cfg!(test) || slow.exists() {
        return None;
    }
    let file = source.crate_dir.join("audit-quick").join("src").join("check.rs");
    std::fs::create_dir_all(file.parent()?).ok()?;
    write_if_changed(&file, checker).ok()?;
    let mut command = Command::new(std::env::current_exe().ok()?);
    command.arg(crate::interpret::COMMAND).arg(&file).arg(audit.variants.join(",")).args(options);
    // The audit starts threads of its own.
    command.env("RUST_MIN_STACK", crate::interpret::STACK.to_string());
    match crate::search::within(command, INTERPRETING).ok()? {
        Some(output) => (output.exit_code == 0).then_some(output.stdout),
        None => {
            // Only a hint: the next run of the model builds its checker at once.
            let _ = std::fs::write(&slow, "");
            None
        }
    }
}

/// Builds the checker and runs it. Most audits are over before an optimized checker would be built.
fn checker(source: &Source, audit: &mut Audit, claims: &[Suggestion], options: &[String], only: Option<(&[String], bool)>) -> Result<String, String> {
    let mut started = Instant::now();
    let text = lowered(source, audit, claims)?;
    let mut options = options.to_vec();
    if let Some((only, suggest)) = only {
        let numbers: Vec<String> = (1..).zip(&audit.findings).filter(|(_, f)| only.contains(&f.made.id)).map(|(n, _)| n.to_string()).collect();
        options.extend(["--only".to_string(), numbers.join(",")]);
        options.extend((!suggest).then(|| "--no-suggest".to_string()));
    }
    let options = &options;
    if options.iter().any(|o| o == "--quick") {
        if let Some(said) = interpreted(source, audit, &text, options) {
            audit.run_seconds += started.elapsed().as_secs_f64();
            return Ok(said);
        }
    }
    let failed = |binary: &PathBuf, e: std::io::Error| format!("cannot run {}: {e}", binary.display());
    let mut done = None;
    if !audit.long && !is_optimized(source, &audit.variants, &text) {
        let binary = compiled(source, &audit.variants, &text, Build::Quick)?;
        let built = started.elapsed();
        audit.build_seconds += built.as_secs_f64();
        started = Instant::now();
        let mut command = Command::new(&binary);
        command.args(options);
        if options.iter().any(|o| o == "--quick") {
            done = crate::search::within(command, UNBOUNDED).map_err(|e| failed(&binary, e))?;
        } else {
            let total_breaks = only.map_or(audit.findings.len(), |(o, _)| o.len());
            let opt_build_estimate = (built * 5).clamp(Duration::from_secs(6), Duration::from_secs(18));
            done = probe_audit(command, SOON.max(built), total_breaks, opt_build_estimate).map_err(|e| failed(&binary, e))?;
        }
        audit.run_seconds += started.elapsed().as_secs_f64();
        started = Instant::now();
    }
    let output = match done {
        Some(output) => output,
        None => {
            audit.long = true;
            let binary = compiled(source, &audit.variants, &text, Build::Optimized)?;
            audit.build_seconds += started.elapsed().as_secs_f64();
            started = Instant::now();
            let output = Command::new(&binary).args(options).output().map_err(|e| failed(&binary, e))?.into();
            audit.run_seconds += started.elapsed().as_secs_f64();
            output
        }
    };
    if output.exit_code != 0 {
        return Err(format!("the audit's checker stopped ({}): {}", output.exit_code, output.stderr.trim()));
    }
    Ok(output.stdout)
}

/// Runs a draft audit checker up to `probe`; if completed breaks extrapolate to a remaining time at
/// most `opt_build_estimate`, extends once so we finish without paying to build `rustc -O`, else
/// kills it immediately so the optimized build runs without CPU or memory contention.
fn probe_audit(mut cmd: Command, probe: Duration, total_breaks: usize, opt_build_estimate: Duration) -> std::io::Result<Option<ExploreOutput>> {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = quick::started(|| cmd.spawn())?;
    let completed = Arc::new(AtomicUsize::new(0));
    let out_reader = {
        let completed = Arc::clone(&completed);
        let pipe = child.stdout.take().expect("stdout piped");
        std::thread::spawn(move || {
            let mut reader = std::io::BufReader::new(pipe);
            let mut buf = Vec::new();
            let mut all = Vec::new();
            while reader.read_until(b'\n', &mut buf).is_ok_and(|n| n > 0) {
                if buf.starts_with(b"break\t") {
                    completed.fetch_add(1, Ordering::Relaxed);
                }
                all.extend_from_slice(&buf);
                buf.clear();
            }
            String::from_utf8_lossy(&all).into_owned()
        })
    };
    let err_reader = {
        let mut pipe = child.stderr.take().expect("stderr piped");
        std::thread::spawn(move || {
            let mut all = Vec::new();
            let _ = pipe.read_to_end(&mut all);
            String::from_utf8_lossy(&all).into_owned()
        })
    };
    let started = Instant::now();
    let mut extended = false;
    let mut deadline = probe;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        let elapsed = started.elapsed();
        if elapsed >= deadline {
            let done_breaks = completed.load(Ordering::Relaxed);
            if !extended && total_breaks > 0 && done_breaks > 0 {
                let est_remaining = if done_breaks >= total_breaks {
                    Duration::ZERO
                } else {
                    Duration::from_secs_f64(elapsed.as_secs_f64() * ((total_breaks - done_breaks) as f64) / (done_breaks as f64))
                };
                if est_remaining <= opt_build_estimate {
                    extended = true;
                    deadline = (elapsed + est_remaining + probe).min(opt_build_estimate * 2).max(elapsed + probe);
                    continue;
                }
            }
            child.kill()?;
            child.wait()?;
            let _ = out_reader.join();
            let _ = err_reader.join();
            return Ok(None);
        }
        std::thread::sleep(Duration::from_millis(2));
    };
    let stdout = out_reader.join().unwrap_or_default();
    let stderr = err_reader.join().unwrap_or_default();
    Ok(Some(ExploreOutput { exit_code: code_of(status), stdout, stderr, report: None }))
}

/// Reads the checker's lines into the audit.
fn read(output: &str, audit: &mut Audit) -> Result<(), String> {
    let mut ran = vec![false; audit.findings.len()];
    let mut started = false;
    for line in output.lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        let number = |text: &str| text.parse::<usize>().ok().and_then(|n| n.checked_sub(1)).filter(|&k| k < ran.len()).ok_or(format!("the audit's checker wrote `{line}`"));
        match fields[..] {
            ["bound", bytes, all] => audit.bound = bytes.parse().ok().zip(all.parse().ok()),
            ["bound", bytes, all, states, limit] => {
                audit.bound = bytes.parse().ok().zip(all.parse().ok());
                audit.budget = states.parse().ok().map(|states| (states, limit.to_string()));
            }
            ["original", "pass", states, end] => {
                started = true;
                audit.cut = (end != "complete").then(|| end.to_string());
                audit.states = states.parse().unwrap_or(0);
            }
            ["cover", name, status] => {
                if status == "covered" {
                    audit.covered.push(name.to_string());
                } else {
                    audit.uncovered.push(name.to_string());
                }
            }
            ["original", how, claim, why] => {
                audit.stopped = Some((how.into(), claim.into(), why.into()));
                audit.findings.clear();
                return Ok(());
            }
            ["break", k, status, detail] => {
                let k = number(k)?;
                ran[k] = true;
                let finding = &mut audit.findings[k];
                finding.detail = detail.to_string();
                finding.status = match status {
                    "noticed" => Status::Noticed,
                    "refused" => Status::Refused,
                    "same" => Status::Same,
                    "fewer" => Status::Fewer,
                    "unreceived" => Status::Unreceived,
                    "unread" => Status::Unread,
                    "unnoticed" => Status::Unnoticed,
                    "untested" => Status::Untested,
                    "unreached" => Status::Unreached,
                    _ => Status::Undecided,
                };
            }
            ["step", k, who, from, changes] => {
                let k = number(k)?;
                audit.findings[k].run.push(Taken { who: who.into(), from: from.into(), changes: changes.into() });
            }
            ["hint", k, hint] => audit.findings[number(k)?].hint = hint.to_string(),
            [list @ ("claim" | "spare" | "last"), kind, numbers, name, expr] => {
                let breaks = numbers.split(',').map(number).collect::<Result<_, _>>()?;
                let list = match list {
                    "claim" => &mut audit.suggestions,
                    "spare" => &mut audit.spares,
                    _ => &mut audit.lasts,
                };
                list.push(match (kind, name.parse()) {
                    ("assert", Ok(line)) => Suggestion { line: format!("aux {{ assert!({expr}); }}"), before: Some(line), labels: Vec::new(), breaks },
                    _ => {
                        let (kind, lines) = kind.split_once('@').unwrap_or((kind, ""));
                        Suggestion { line: format!("{kind} {name}: {expr};"), before: None, labels: lines.split(',').filter_map(Mark::read).collect(), breaks }
                    }
                });
            }
            _ => return Err(format!("the audit's checker wrote `{line}`")),
        }
    }
    if !started {
        return Err("the audit's checker wrote no result".into());
    }
    let mut ran = ran.into_iter();
    audit.findings.retain(|_| ran.next().unwrap_or(false));
    Ok(())
}

/// Every name some process writes: shared and aux state, and the processes themselves, whose
/// locals and positions change as they run.
fn written(program: &Program) -> Vec<String> {
    let mut names: Vec<String> = program.procs.iter().map(|p| p.name.clone()).collect();
    names.extend(program.monitors.iter().map(|m| m.name.clone()));
    let mut aux = Vec::new();
    for proc in &program.procs {
        crate::ast::walk(&proc.body, &mut |s| {
            if let Some(place) = s.op().filter(|op| !matches!(op, crate::ast::Op::Load { .. })).and_then(crate::ast::Op::place) {
                names.push(place.name.clone());
            }
            match &s.kind {
                StmtKind::Lock { lock, .. } => names.push(lock.clone()),
                StmtKind::Aux(tokens) => aux.extend(tokens.iter().map(|t| t.text.clone())),
                _ => {}
            }
        });
    }
    names.extend(program.auxes.iter().map(|a| a.name.clone()).filter(|a| aux.contains(a)));
    names.extend(program.shared.iter().filter(|s| s.havoc).map(|s| s.name.clone()));
    // Every step writes the count of a bypass bound.
    names.extend(program.overtakes.iter().flat_map(|o| [o.count(), o.on()]));
    names
}

/// Whether a type alone makes the claim true: an unsigned value is never below zero.
fn trivial(program: &Program, tokens: &Tokens) -> bool {
    let [name, sign, zero] = &tokens[..] else { return false };
    let ty = program.shared.iter().find(|s| name.is(&s.name)).map(|s| render(&s.ty)).or_else(|| program.auxes.iter().find(|a| name.is(&a.name)).map(|a| render(&a.ty)));
    sign.is(">=") && zero.text == "0" && ty.is_some_and(|t| t.trim().starts_with('u'))
}

fn remarks(program: &Program) -> Vec<Remark> {
    let written = written(program);
    let still = |tokens: &Tokens| !free_identifiers(tokens).iter().any(|t| written.iter().any(|w| t.is(w)));
    let line = |tokens: &Tokens| tokens.first().map_or(0, |t| t.line);
    let mut all = Vec::new();
    let mut constant = |id: &str, line: u32, reason: String| {
        let next = format!("make `{id}` name state that a process writes, or remove it");
        all.push(Remark { id: id.to_string(), line, reason, next, accepted: None });
    };
    for claim in program.invariants.iter().chain(&program.transitions) {
        if still(&claim.expr) {
            constant(&claim.name, line(&claim.expr), "nothing it reads is ever written by a process, so no run can change it".into());
        } else if trivial(program, &claim.expr) {
            constant(&claim.name, line(&claim.expr), "its type alone makes it true".into());
        }
    }
    for Property { name, formula, .. } in &program.properties {
        let goal = formula.goal();
        if still(goal) {
            constant(name, line(goal), "nothing its goal reads is ever written by a process, so no run can change it".into());
        }
    }
    for refines in &program.refinements {
        if refines.fields.iter().all(|(_, e)| still(e)) {
            constant(&refines.spec, refines.line, "nothing it maps is ever written by a process, so no run can change it".into());
        }
    }
    for variant in &program.variants {
        if !program.expectations.iter().any(|e| e.variants.contains(&variant.name)) {
            all.push(Remark {
                id: variant.name.clone(),
                line: variant.line,
                reason: "no `expect` line runs this variant, so nothing says what it should do".into(),
                next: format!("run `danger check --variant {0}`, then add `expect [{0}] => VERDICT;` with the verdict it must have", variant.name),
                accepted: program.acceptances.iter().find(|a| a.claim == variant.name).map(|a| a.reason.clone()),
            });
        }
    }
    all
}

#[cfg(all(test, unix))]
mod probe_tests {
    use super::*;

    fn shell(text: &str) -> Command {
        let mut command = Command::new("sh");
        command.args(["-c", text]);
        command
    }

    #[test]
    fn fast_audit_finishes_within_probe() {
        let out = probe_audit(shell("printf 'break\\t1\\tnoticed\\td\\n'"), Duration::from_secs(5), 3, Duration::from_secs(6)).unwrap().unwrap();
        assert_eq!(out.exit_code, 0);
        assert!(out.stdout.starts_with("break\t1\t"));
    }

    #[test]
    fn slow_zero_progress_audit_is_killed_promptly() {
        let started = Instant::now();
        let out = probe_audit(shell("exec sleep 10"), Duration::from_millis(120), 6, Duration::from_millis(600)).unwrap();
        assert!(out.is_none());
        assert!(started.elapsed() < Duration::from_millis(1000));
    }

    #[test]
    fn slow_trickle_audit_is_killed_when_remaining_exceeds_opt_build() {
        let started = Instant::now();
        let out = probe_audit(shell("printf 'break\\t1\\tnoticed\\td\\n'; exec sleep 10"), Duration::from_millis(120), 20, Duration::from_millis(400)).unwrap();
        assert!(out.is_none());
        assert!(started.elapsed() < Duration::from_millis(1000));
    }

    #[test]
    fn progressing_audit_finishes_when_remaining_beats_opt_build() {
        let script = "printf 'break\\t1\\tnoticed\\td\\nbreak\\t2\\tnoticed\\td\\n'; sleep 0.25; printf 'done\\n'";
        let out = probe_audit(shell(script), Duration::from_millis(120), 6, Duration::from_millis(600)).unwrap().unwrap();
        assert_eq!(out.exit_code, 0);
        assert!(out.stdout.contains("done\n"));
    }
}
