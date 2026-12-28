//! `danger audit`: breaks the program on purpose and reports each break that no claim notices.

pub mod breaks;
mod gen;
pub mod report;
#[cfg(test)]
mod tests;

use std::ffi::OsString;
use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::ast::{Expectation, Only, Program, Property, StmtKind, Temporal, Tokens, Verdict};
use crate::lexer::render;
use crate::sema::{self, free_identifiers};
use crate::{helpers, lexer, located, parser, write_if_changed, Source, CHECKER_PROFILE};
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
    Undecided,
    /// The model never runs the statement.
    Unreached,
}

impl Status {
    /// Whether no claim notices the break, and it is not one that makes no difference.
    fn is_gap(&self) -> bool {
        matches!(
            self,
            Status::Unnoticed | Status::Unread | Status::Fewer | Status::Unreceived
        )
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
    pub breaks: Vec<usize>,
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
    pub orderings: usize,
    pub findings: Vec<Finding>,
    pub suggestions: Vec<Suggestion>,
    /// Claims to try for a break whose suggestion does not stand.
    spares: Vec<Suggestion>,
    pub remarks: Vec<Remark>,
    /// Why the original itself could not be audited: `broken`, `refused`, `vacuous` or `undecided`, the
    /// claim, and the reason.
    pub stopped: Option<(String, String, String)>,
    /// Acceptances of a gap that is not there, each with its line and what is so instead.
    pub stale: Vec<(String, u32, String)>,
    pub build_seconds: f64,
    pub run_seconds: f64,
}

/// How the checker is built. A quick one compiles in a fraction of the time and runs slower, so it
/// gives up on a model of more than a few thousand states.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Build {
    Quick,
    Optimized,
}

#[derive(Debug, Default, Clone)]
pub struct Request {
    pub file: PathBuf,
    pub json: bool,
    pub verbose: bool,
    pub variants: Vec<String>,
    pub model: Option<String>,
    pub states: Option<usize>,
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
    let mut args = args
        .iter()
        .map(|a| a.to_str().ok_or("`danger audit` arguments must be UTF-8"));
    let mut files = Vec::new();
    while let Some(arg) = args.next() {
        let arg = arg?;
        let mut value = |what: &str| {
            args.next()
                .transpose()?
                .map(str::to_string)
                .ok_or(format!("{arg} takes {what}"))
        };
        match arg {
            "--json" => request.json = true,
            "--verbose" | "-v" => request.verbose = true,
            "--variant" => request.variants.push(value("a name")?),
            "--model" => request.model = Some(value("a name")?),
            "--max-states" => {
                let n = value("a positive integer")?;
                request.states = Some(
                    n.replace('_', "")
                        .parse()
                        .ok()
                        .filter(|&n| n > 0)
                        .ok_or(format!("--max-states takes a positive integer, not `{n}`"))?,
                );
            }
            flag if flag.starts_with('-') => {
                return Err(format!("unknown option `{flag}`. {USAGE}"))
            }
            file => files.push(PathBuf::from(file)),
        }
    }
    let [file] = &files[..] else {
        return Err(format!("`danger audit` takes one .dg file. {USAGE}"));
    };
    if file.extension().is_none_or(|e| e != "dg") {
        return Err(format!("{} is not a .dg file. {USAGE}", file.display()));
    }
    request.file.clone_from(file);
    Ok(request)
}

/// The command. A bad input is reported here, because its exit code is not that of a verdict.
pub fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let json = args.iter().any(|a| a == "--json");
    let audited = request(args).and_then(|request| {
        let source = Source::load(&request.file)?;
        let audit = audit(&source, &request)?;
        Ok((request, audit))
    });
    match audited {
        Ok((request, audit)) => Ok(report::print(&request, &audit)),
        Err(message) => {
            report::error(json, &message);
            Ok(ExitCode::from(4))
        }
    }
}

/// The model block that a file writes for audits, when its default one is too large for them.
const MODEL: &str = "audit";

/// The first case that the file expects the local checker to pass. A plain one comes first.
fn passes(program: &Program) -> Option<&Expectation> {
    let pass =
        |e: &&Expectation| matches!(e.expected(true), Verdict::Pass | Verdict::Proved { .. });
    let plain = |e: &&Expectation| e.variants.is_empty() && e.model.is_none();
    program
        .expectations
        .iter()
        .filter(pass)
        .find(plain)
        .or_else(|| program.expectations.iter().find(pass))
}

/// The variants and the model that an audit uses unless the command line names some.
fn case(source: &Source) -> Result<(Vec<String>, Option<String>), String> {
    let program = &source.program;
    let own = program
        .models
        .iter()
        .any(|m| m.name.as_deref() == Some(MODEL))
        .then(|| MODEL.to_string());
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
    let mut audit = Audit {
        variants,
        model,
        remarks: remarks(&source.program),
        ..Audit::default()
    };
    if source.program.unwinds {
        let why = "it catches panics, which the local checker does not follow".to_string();
        audit.stopped = Some(("refused".into(), String::new(), why));
        return Ok(audit);
    }
    let _lock = crate::home::lock(&source.crate_dir.join("audit"))?;
    let mut options = Vec::new();
    if let Some(states) = request.states {
        options.extend(["--max-states".to_string(), states.to_string()]);
    }
    let mut build = Build::Quick;
    if request.states.is_none() {
        let output = checker(source, &mut audit, &[], &[], build)?;
        read(&output, &mut audit)?;
    }
    if !request.quick && (request.states.is_some() || !audit.finished()) {
        build = Build::Optimized;
        let output = checker(source, &mut audit, &[], &options, build)?;
        read(&output, &mut audit)?;
    }
    audit.accept(&source.program, request);
    if request.quick {
        audit.suggestions.clear();
        audit.spares.clear();
    }
    audit.name_apart(&source.text);
    let first = std::mem::take(&mut audit.suggestions);
    confirm(source, &mut audit, first, &options, build);
    let mut spares = std::mem::take(&mut audit.spares);
    for spare in &mut spares {
        spare
            .breaks
            .retain(|k| !audit.suggestions.iter().any(|s| s.breaks.contains(k)));
    }
    spares.retain(|s| !s.breaks.is_empty());
    confirm(source, &mut audit, spares, &options, build);
    Ok(audit)
}

/// What `danger test` says about the claims of a file whose cases all match: nothing when they
/// notice every break, or when no case expects a pass.
pub fn in_test(source: &Source) -> Option<report::Short> {
    if source.program.unwinds || passes(&source.program).is_none() {
        return None;
    }
    let request = Request {
        file: source.file.clone(),
        quick: true,
        ..Request::default()
    };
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
        for accept in program
            .acceptances
            .iter()
            .filter(|a| a.claim.starts_with("break_"))
        {
            let finding = self.findings.iter_mut().find(|f| f.made.id == accept.claim);
            let instead = match finding {
                Some(finding) if finding.status.is_gap() || finding.status == Status::Undecided => {
                    finding.accepted = Some(accept.reason.clone());
                    continue;
                }
                Some(finding) if finding.status == Status::Noticed => {
                    format!("`{}` notices it", finding.detail)
                }
                Some(finding) if finding.status == Status::Refused => {
                    "the checker refuses that program".to_string()
                }
                Some(finding) if finding.status == Status::Unreached => {
                    "the model never runs that line".to_string()
                }
                Some(_) => "it shows nothing that the original does not".to_string(),
                None => "no break has that name".to_string(),
            };
            if default && self.cut.is_none() {
                self.stale
                    .push((accept.claim.clone(), accept.line, instead));
            }
        }
        for variant in &program.variants {
            let covered = program
                .expectations
                .iter()
                .any(|e| e.variants.contains(&variant.name));
            if let Some(accept) = program
                .acceptances
                .iter()
                .find(|a| covered && a.claim == variant.name)
            {
                self.stale.push((
                    accept.claim.clone(),
                    accept.line,
                    "an `expect` line runs that variant".to_string(),
                ));
            }
        }
        let open = |k: &usize| self.findings[*k].accepted.is_none();
        for suggestion in self.suggestions.iter_mut().chain(&mut self.spares) {
            suggestion.breaks.retain(open);
        }
        self.spares.retain(|s| !s.breaks.is_empty());
        self.suggestions.retain(|s| !s.breaks.is_empty());
    }

    /// Gives the suggested claims names that the file does not use yet.
    fn name_apart(&mut self, text: &str) {
        let number = |rest: &str| {
            rest.split(|c: char| !c.is_ascii_digit())
                .next()
                .and_then(|n| n.parse::<usize>().ok())
        };
        let taken = text
            .split(SUGGESTED)
            .skip(1)
            .filter_map(number)
            .max()
            .unwrap_or(0);
        for suggestion in self.suggestions.iter_mut().chain(&mut self.spares) {
            let Some((before, rest)) = suggestion.line.split_once(SUGGESTED) else {
                continue;
            };
            let Some(k) = number(rest) else { continue };
            suggestion.line = format!(
                "{before}{SUGGESTED}{}{}",
                k + taken,
                &rest[k.to_string().len()..]
            );
        }
    }

    /// Whether a larger bound could not decide more.
    fn finished(&self) -> bool {
        self.stopped
            .as_ref()
            .is_none_or(|(how, _, _)| how != "undecided")
            && self.cut.is_none()
            && !self.findings.iter().any(|f| f.status == Status::Undecided)
    }
}

/// Checks the suggested claims as the source would state them, and keeps those that the original
/// keeps and that a break they are meant for fails.
fn confirm(
    source: &Source,
    audit: &mut Audit,
    mut claims: Vec<Suggestion>,
    options: &[String],
    build: Build,
) {
    let starts = |line: u32| {
        source
            .text
            .lines()
            .nth(line as usize - 1)
            .unwrap_or_default()
            .split_whitespace()
            .next()
    };
    claims.retain(|s| {
        s.before.is_none_or(|line| {
            !matches!(
                starts(line),
                Some("proc" | "machine" | "daemon" | "unfair" | "fn")
            )
        })
    });
    let mut waiting = vec![claims];
    while let Some(mut claims) = waiting.pop() {
        if claims.is_empty() {
            continue;
        }
        let only: Vec<String> = claims
            .iter()
            .flat_map(|s| &s.breaks)
            .map(|k| (k + 1).to_string())
            .collect();
        let mut options = options.to_vec();
        options.extend([
            "--no-suggest".to_string(),
            "--only".to_string(),
            only.join(","),
        ]);
        let mut again = Audit {
            variants: audit.variants.clone(),
            model: audit.model.clone(),
            ..Audit::default()
        };
        let run = checker(source, &mut again, &claims, &options, build)
            .and_then(|output| read(&output, &mut again));
        audit.build_seconds += again.build_seconds;
        audit.run_seconds += again.run_seconds;
        let before = claims.len();
        if let Some((_, claim, _)) = &again.stopped {
            let named = |line: &str| {
                line.split([' ', ':']).nth(1) == Some(claim.split('[').next().unwrap_or_default())
            };
            claims.retain(|s| {
                if s.before.is_some() {
                    claim != "panic"
                } else {
                    !named(&s.line)
                }
            });
        } else if run.is_ok() {
            for claim in &mut claims {
                claim.breaks.retain(|&k| {
                    again.findings.iter().any(|f| {
                        f.made.id == audit.findings[k].made.id && f.status == Status::Noticed
                    })
                });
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
        out.push_str(line);
        out.push('\n');
    }
    claims
        .iter()
        .filter(|c| c.before.is_none())
        .for_each(|c| out.push_str(&format!("{}\n", c.line)));
    out
}

/// The source of the checker that holds every break, with `claims` added to the file.
fn lowered(source: &Source, audit: &mut Audit, claims: &[Suggestion]) -> Result<String, String> {
    let text = with_claims(&source.text, claims);
    let at = |e| located(&source.display, &text, e);
    let program = if claims.is_empty() {
        source.program.clone()
    } else {
        parser::parse(lexer::lex(&text).map_err(at)?).map_err(at)?
    };
    program.check_inlined().map_err(at)?;
    let mut program = helpers::with_sources(&program, &source.file)
        .map_err(at)?
        .for_build(Only::Model);
    let constraints = program.apply_model(audit.model.as_deref()).map_err(at)?;
    let (symbols, mut infos) = sema::analyze(&program).map_err(at)?;
    let broken = breaks::all(&program, &symbols, &mut infos, &audit.variants);
    audit.orderings = broken.orderings;
    audit.findings = broken
        .breaks
        .iter()
        .map(|made| Finding {
            made: made.clone(),
            status: Status::Undecided,
            detail: String::new(),
            run: Vec::new(),
            hint: String::new(),
            accepted: None,
        })
        .collect();
    let words = lexer::lex(&source.text)
        .map_err(at)?
        .into_iter()
        .map(|t| t.text)
        .collect();
    let code = gen::code(&program, &infos, broken.breaks.len(), &words);
    crate::model::generated(
        &broken.program,
        &symbols,
        &infos,
        &constraints,
        &source.stem,
        Some(&code),
    )
    .map_err(at)
}

fn compiled(
    source: &Source,
    variants: &[String],
    checker: &str,
    build: Build,
) -> Result<PathBuf, String> {
    let quick = build == Build::Quick;
    let dir = source
        .crate_dir
        .join(if quick { "audit-quick" } else { "audit" });
    let src = dir.join("src");
    std::fs::create_dir_all(&src).map_err(|e| format!("cannot create {}: {e}", src.display()))?;
    let bin = format!(
        "{}-{}-audit{}",
        source.stem,
        source.key,
        if quick { "-quick" } else { "" }
    );
    let package = source.checker_package(&format!("dg_{}_audit", source.stem), &bin);
    write_if_changed(
        &dir.join("Cargo.toml"),
        &format!(
            "{package}[workspace]\n\n{}",
            if quick {
                QUICK_PROFILE
            } else {
                CHECKER_PROFILE
            }
        ),
    )?;
    write_if_changed(&src.join("check.rs"), checker)?;
    let target = source.home.work.join("danger-build");
    let mut cargo = Command::new("cargo");
    cargo
        .args([
            "build",
            "--release",
            "--quiet",
            "--bin",
            &bin,
            "--manifest-path",
        ])
        .arg(dir.join("Cargo.toml"))
        .env("CARGO_TARGET_DIR", &target);
    if !variants.is_empty() {
        cargo.arg("--features").arg(variants.join(","));
    }
    let built = cargo
        .output()
        .map_err(|e| format!("cannot run cargo ({e}). `danger audit` builds its checker with Cargo: install Rust from https://rustup.rs and put cargo on PATH"))?;
    if !built.status.success() {
        let shown: Vec<String> = String::from_utf8_lossy(&built.stderr)
            .lines()
            .take(12)
            .map(str::to_string)
            .collect();
        return Err(format!(
            "the audit's checker for {} does not compile. If `danger check {}` works, this is a defect of the audit. The generated file is {}.\n{}",
            source.display,
            source.display,
            src.join("check.rs").display(),
            shown.join("\n")
        ));
    }
    Ok(target
        .join("release")
        .join(format!("{bin}{}", std::env::consts::EXE_SUFFIX)))
}

/// Builds the checker and runs it.
fn checker(
    source: &Source,
    audit: &mut Audit,
    claims: &[Suggestion],
    options: &[String],
    build: Build,
) -> Result<String, String> {
    let started = Instant::now();
    let text = lowered(source, audit, claims)?;
    let binary = compiled(source, &audit.variants, &text, build)?;
    audit.build_seconds += started.elapsed().as_secs_f64();
    let started = Instant::now();
    let quick = (build == Build::Quick).then_some("--quick");
    let output = Command::new(&binary)
        .args(quick)
        .args(options)
        .output()
        .map_err(|e| format!("cannot run {}: {e}", binary.display()))?;
    audit.run_seconds += started.elapsed().as_secs_f64();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    if !output.status.success() {
        return Err(format!(
            "the audit's checker stopped ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    Ok(text)
}

/// Reads the checker's lines into the audit.
fn read(output: &str, audit: &mut Audit) -> Result<(), String> {
    let mut ran = vec![false; audit.findings.len()];
    let mut started = false;
    for line in output.lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        let number = |text: &str| {
            text.parse::<usize>()
                .ok()
                .and_then(|n| n.checked_sub(1))
                .filter(|&k| k < ran.len())
                .ok_or(format!("the audit's checker wrote `{line}`"))
        };
        match fields[..] {
            ["original", "pass", states, end] => {
                started = true;
                audit.cut = (end != "complete").then(|| end.to_string());
                audit.states = states.parse().unwrap_or(0);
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
                    "unreached" => Status::Unreached,
                    _ => Status::Undecided,
                };
            }
            ["step", k, who, from, changes] => {
                let k = number(k)?;
                audit.findings[k].run.push(Taken {
                    who: who.into(),
                    from: from.into(),
                    changes: changes.into(),
                });
            }
            ["hint", k, hint] => audit.findings[number(k)?].hint = hint.to_string(),
            [list @ ("claim" | "spare"), kind, numbers, name, expr] => {
                let breaks = numbers.split(',').map(number).collect::<Result<_, _>>()?;
                let list = if list == "claim" {
                    &mut audit.suggestions
                } else {
                    &mut audit.spares
                };
                list.push(match (kind, name.parse()) {
                    ("assert", Ok(line)) => Suggestion {
                        line: format!("aux {{ assert!({expr}); }}"),
                        before: Some(line),
                        breaks,
                    },
                    _ => Suggestion {
                        line: format!("{kind} {name}: {expr};"),
                        before: None,
                        breaks,
                    },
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
            if let Some(place) = s
                .op()
                .filter(|op| !matches!(op, crate::ast::Op::Load { .. }))
                .and_then(crate::ast::Op::place)
            {
                names.push(place.name.clone());
            }
            match &s.kind {
                StmtKind::Lock { lock, .. } => names.push(lock.clone()),
                StmtKind::Aux(tokens) => aux.extend(tokens.iter().map(|t| t.text.clone())),
                _ => {}
            }
        });
    }
    names.extend(
        program
            .auxes
            .iter()
            .map(|a| a.name.clone())
            .filter(|a| aux.contains(a)),
    );
    names.extend(
        program
            .shared
            .iter()
            .filter(|s| s.havoc)
            .map(|s| s.name.clone()),
    );
    names
}

/// Whether a type alone makes the claim true: an unsigned value is never below zero.
fn trivial(program: &Program, tokens: &Tokens) -> bool {
    let [name, sign, zero] = &tokens[..] else {
        return false;
    };
    let ty = program
        .shared
        .iter()
        .find(|s| name.is(&s.name))
        .map(|s| render(&s.ty))
        .or_else(|| {
            program
                .auxes
                .iter()
                .find(|a| name.is(&a.name))
                .map(|a| render(&a.ty))
        });
    sign.is(">=") && zero.text == "0" && ty.is_some_and(|t| t.trim().starts_with('u'))
}

fn remarks(program: &Program) -> Vec<Remark> {
    let written = written(program);
    let still = |tokens: &Tokens| {
        !free_identifiers(tokens)
            .iter()
            .any(|t| written.iter().any(|w| t.is(w)))
    };
    let line = |tokens: &Tokens| tokens.first().map_or(0, |t| t.line);
    let mut all = Vec::new();
    let mut constant = |id: &str, line: u32, reason: String| {
        let next = format!("make `{id}` name state that a process writes, or remove it");
        all.push(Remark {
            id: id.to_string(),
            line,
            reason,
            next,
            accepted: None,
        });
    };
    for claim in program.invariants.iter().chain(&program.transitions) {
        if still(&claim.expr) {
            constant(
                &claim.name,
                line(&claim.expr),
                "nothing it reads is ever written by a process, so no run can change it".into(),
            );
        } else if trivial(program, &claim.expr) {
            constant(
                &claim.name,
                line(&claim.expr),
                "its type alone makes it true".into(),
            );
        }
    }
    for Property { name, formula, .. } in &program.properties {
        let goal = match formula {
            Temporal::LeadsTo { q, .. } => q,
            Temporal::AlwaysEventually { p }
            | Temporal::Eventually { p }
            | Temporal::EventuallyAlways { p } => p,
        };
        if still(goal) {
            constant(
                name,
                line(goal),
                "nothing its goal reads is ever written by a process, so no run can change it"
                    .into(),
            );
        }
    }
    for refines in &program.refinements {
        if refines.fields.iter().all(|(_, e)| still(e)) {
            constant(
                &refines.spec,
                refines.line,
                "nothing it maps is ever written by a process, so no run can change it".into(),
            );
        }
    }
    for variant in &program.variants {
        if !program
            .expectations
            .iter()
            .any(|e| e.variants.contains(&variant.name))
        {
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
