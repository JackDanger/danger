//! `danger prove`: finds the facts that a proof needs and keeps them, or tries the ones it is given.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use super::super::{prove, relates_weak, stated, Effort, Fate, Job, Report, BUDGET};
use super::{beside, clause, sorted, write, Block, Book, ByClaim, Fact, Seeds};
use crate::ast::{Only, Program};
use crate::cli::quoted;
use crate::formal::{translation_val, unbounded, Finding, Severity};

const USAGE: &str = "usage: danger prove FILE.dg [--try 'FACT']... [--variant NAME]... [--model NAME] [--check] [--fresh] [--json]";

const SETTLED: u8 = 0;
const BROKEN: u8 = 1;
const UNDECIDED: u8 = 2;
const REFUSED: u8 = 3;
const INVALID: u8 = 4;

#[derive(Default)]
struct Request {
    file: PathBuf,
    tries: Vec<Fact>,
    variants: Vec<String>,
    model: Option<String>,
    check: bool,
    fresh: bool,
    json: bool,
}

/// The command that tries `fact` on the program at `path`.
pub fn try_line(path: &Path, variants: &[String], fact: &str) -> String {
    let variants: String = variants.iter().map(|v| format!(" --variant {v}")).collect();
    let path = if path.as_os_str().is_empty() { Path::new("FILE.dg") } else { path };
    format!("danger prove {}{variants} --try '{}'", path.display(), fact.replace('\'', "'\\''"))
}

fn parse(args: &[OsString]) -> Result<Request, String> {
    let mut out = Request::default();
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
            "--check" => out.check = true,
            "--fresh" => out.fresh = true,
            "--json" => out.json = true,
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`. {USAGE}")),
            _ if out.file.as_os_str().is_empty() => out.file = PathBuf::from(arg),
            _ => return Err(format!("one file at a time. {USAGE}")),
        }
    }
    if out.file.extension().is_none_or(|e| e != "dg") {
        return Err(USAGE.into());
    }
    if out.check && (out.fresh || !out.tries.is_empty()) {
        return Err("--check only reads the saved proof, so it takes neither --try nor --fresh".into());
    }
    out.variants = sorted(&out.variants);
    Ok(out)
}

/// What the command found, for both ways to print it.
#[derive(Default)]
struct Answer {
    code: u8,
    headline: String,
    findings: Vec<Finding>,
    /// Each suggested fact, its result in one word, and the explanation.
    tries: Vec<(String, &'static str, String)>,
    facts: Vec<(String, Vec<String>)>,
    added: Vec<String>,
    removed: Vec<String>,
    /// The file, if it was written.
    wrote: Option<PathBuf>,
    notes: Vec<String>,
    next: Option<String>,
}

pub fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let (json, answer) = match parse(args) {
        Err(why) => (args.iter().any(|a| a == "--json"), Err(why)),
        Ok(request) => (request.json, answer(&request)),
    };
    let answer = answer.unwrap_or_else(|why| Answer { code: INVALID, headline: why, ..Answer::default() });
    if json {
        println!("{}", answer.json());
    } else if answer.code == INVALID {
        eprintln!("danger: {}", answer.headline);
    } else {
        print!("{}", answer.text());
    }
    Ok(ExitCode::from(answer.code))
}

fn answer(request: &Request) -> Result<Answer, String> {
    let source = crate::Source::load(&request.file)?;
    source.validate_case(&request.variants, request.model.as_deref(), None)?;
    let locate = |e| crate::located(&source.display, &source.text, e);
    let mut program = source.program.for_build(Only::Model);
    program.apply_model(request.model.as_deref()).map_err(locate)?;
    crate::sema::analyze(&program).map_err(locate)?;
    let mut findings = Vec::new();
    let program = translation_val::discharge(&source.stem, &program, &mut findings);
    if let Some(f) = findings.iter().find(|f| f.severity == Severity::Error) {
        return Ok(Answer { code: UNDECIDED, headline: f.message.clone(), ..Answer::default() });
    }
    decide(request, &source.stem, &program)
}

fn decide(request: &Request, module: &str, program: &Program) -> Result<Answer, String> {
    let file = beside(&request.file);
    let book = Book::load(&request.file);
    let goals = stated(program);
    if goals.is_empty() {
        return Err(format!("{} declares no invariant, lemma or transition to prove", request.file.display()));
    }
    let known = book.as_ref().and_then(|b| b.select(&request.variants));
    if request.tries.is_empty() && program.transitions.is_empty() {
        let lowered = unbounded::lower_program_with_variants(program, &request.variants);
        let scalar = unbounded::analyze_with_smt(module, program, Some(&lowered), &request.variants);
        if scalar.iter().all(|f| f.severity != Severity::Error) && !relates_weak(program, lowered.is_ok()) {
            let mut out = Answer { code: SETTLED, headline: "every claim is proved without helper facts".into(), findings: scalar, ..Answer::default() };
            if known.is_some() {
                if request.check {
                    out.code = UNDECIDED;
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
    let mut job = Job { path: &request.file, seeds: seeds.as_ref(), reduce: !request.check, search: Effort::None, ..Job::new(module, program, &request.variants, BUDGET) };
    if request.check {
        return Ok(checked(request, &job, book.as_ref()));
    }
    let mut out = Answer::default();
    if !request.tries.is_empty() {
        for effort in [Effort::None, Effort::Quick] {
            job.search = effort;
            let report = match prove(&job) {
                Ok(report) => report,
                Err(halt) => return Ok(Answer { code: REFUSED, headline: halt.to_string(), ..Answer::default() }),
            };
            out.tries = report.fates.iter().filter(|(f, _)| f.tried).map(|(fact, fate)| judged(fact, fate, &report)).collect();
            if report.proved {
                return settle(request, out, report, book, program);
            }
            if out.tries.iter().all(|t| t.1 == "holds") {
                break;
            }
            if effort == Effort::Quick || out.tries.iter().any(|t| matches!(t.1, "false" | "refused")) {
                return Ok(Answer { code: UNDECIDED, headline: "not proved: a suggested fact is not".into(), ..out });
            }
        }
    }
    job.search = Effort::Full;
    match prove(&job) {
        Err(halt) => Ok(Answer { code: if matches!(halt, super::super::Halt::Failed(_)) { REFUSED } else { UNDECIDED }, headline: halt.to_string(), ..out }),
        Ok(report) if report.proved => settle(request, out, report, book, program),
        Ok(report) => {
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
    format!("danger prove {}{variants}", path.display())
}

fn unsettled(out: Answer, report: Report, headline: &str) -> Answer {
    Answer { code: if report.broken { BROKEN } else { UNDECIDED }, headline: headline.into(), findings: report.findings, ..out }
}

/// Whether the saved proof alone still proves every claim.
fn checked(request: &Request, job: &Job<'_>, book: Option<&Book>) -> Answer {
    let file = beside(&request.file);
    let next = Some(again(&request.file, &request.variants));
    let stale = |headline: String, findings| Answer { code: UNDECIDED, headline, findings, next: next.clone(), ..Answer::default() };
    let Some(seeds) = job.seeds else {
        return stale(format!("{} has no saved proof for this selection", file.display()), Vec::new());
    };
    if let Some((line, why)) = book.and_then(|b| b.problems.first()) {
        return stale(format!("{}:{line}: {why}", file.display()), Vec::new());
    }
    let report = match prove(job) {
        Ok(report) => report,
        Err(halt) => return Answer { code: REFUSED, headline: halt.to_string(), next, ..Answer::default() },
    };
    if !report.proved {
        return stale(format!("{} no longer proves every claim", file.display()), report.findings);
    }
    if let Some((fact, _)) = report.fates.iter().find(|(_, fate)| !matches!(fate, Fate::Proved)) {
        return stale(format!("{}:{}: this fact no longer holds: {}", file.display(), fact.line, fact.text), Vec::new());
    }
    let names: Vec<&str> = stated(job.program).iter().map(|g| g.name).collect();
    if let Some(gone) = seeds.claims.iter().find(|c| !names.contains(&c.as_str())) {
        return stale(format!("{} has a proof of `{gone}`, which the program does not state", file.display()), Vec::new());
    }
    Answer { code: SETTLED, headline: format!("{} is current", file.display()), findings: report.findings, ..Answer::default() }
}

/// Whether a proof rests on `fact`, on its own or merged with others.
fn used(facts: &ByClaim, fact: &str) -> bool {
    facts.values().flatten().any(|f| f.text == fact || clause::parts(&f.text).iter().any(|p| p == fact))
}

fn judged(fact: &Fact, fate: &Fate, report: &Report) -> (String, &'static str, String) {
    let (result, why) = match fate {
        Fate::Proved if !report.proved => ("holds", "it holds in every run".to_owned()),
        Fate::Proved => {
            if report.facts.as_ref().is_some_and(|all| used(all, &fact.text)) {
                ("completes", "it holds in every run and completes the proof".to_owned())
            } else {
                ("holds", "it holds in every run, and the proof does not need it".to_owned())
            }
        }
        Fate::Refused(why) => ("refused", format!("it says nothing about this program: {why}")),
        Fate::Failed { run: Some(run), .. } => ("false", format!("this run contradicts it:\n{}", run.text())),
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
fn settle(request: &Request, mut out: Answer, report: Report, book: Option<Book>, program: &Program) -> Result<Answer, String> {
    out.code = SETTLED;
    out.headline = "every claim is proved".into();
    out.findings = report.findings;
    let Some(facts) = report.facts else {
        out.notes.push("nothing saved: the work limit ended the search for a few facts that suffice, so each check must search again".into());
        return Ok(out);
    };
    for (fact, result, why) in out.tries.iter_mut().filter(|t| t.1 == "holds") {
        *why = "it holds in every run, and the proof does not need it".to_owned();
        if used(&facts, fact) {
            (*result, *why) = ("completes", "it holds in every run and, with what the search found, completes the proof".to_owned());
        }
    }
    let mut blocks = Vec::new();
    for goal in stated(program) {
        let mine = facts.get(goal.name).cloned().unwrap_or_default();
        let lemma = program.lemmas.iter().any(|l| l.name == goal.name);
        if !lemma || !mine.is_empty() {
            blocks.push(Block { variants: request.variants.clone(), claim: goal.name.to_owned(), held: report.held.clone(), facts: mine });
        }
    }
    out.facts = blocks.iter().map(|b| (b.claim.clone(), b.facts.iter().map(|f| f.text.clone()).collect())).collect();
    keep(request, &mut out, book.unwrap_or_default(), blocks)?;
    Ok(out)
}

fn keep(request: &Request, out: &mut Answer, mut book: Book, blocks: Vec<Block>) -> Result<(), String> {
    let file = beside(&request.file);
    let lines = |b: &Book| -> Vec<String> { b.blocks.iter().flat_map(|b| b.facts.iter().map(move |f| format!("{}: {}", b.claim, f.text))).collect() };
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
    fn text(&self) -> String {
        let mut out = String::new();
        for (fact, result, why) in &self.tries {
            out.push_str(&format!("--try '{fact}'\n  {result}: {why}\n"));
            if matches!(*result, "completes" | "insufficient") && as_lemma(fact) {
                out.push_str(&format!("  to keep it in the source instead: lemma NAME: {fact};\n"));
            }
            if *result == "insufficient" {
                out.push_str("  it is not saved: pass it again beside the next fact you try\n");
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
        out.push_str(&format!("{}\n", self.headline));
        if let Some(next) = &self.next {
            out.push_str(&format!("next: {next}\n"));
        }
        out
    }

    fn json(&self) -> String {
        let list = |all: &[String]| format!("[{}]", all.iter().map(|s| quoted(s)).collect::<Vec<_>>().join(","));
        let status = match self.code {
            SETTLED => "settled",
            BROKEN => "broken",
            UNDECIDED => "undecided",
            REFUSED => "refused",
            _ => "invalid",
        };
        let findings = self.findings.iter().map(|f| {
            let subject = f.subject.as_ref();
            let field = |v: Option<&String>| v.map_or_else(|| "null".into(), |v| quoted(v));
            format!(
                "{{\"severity\":{},\"analysis\":{},\"claim\":{},\"line\":{},\"message\":{},\"stuck\":{},\"next\":{}}}",
                quoted(f.severity.label()),
                quoted(f.analysis),
                field(subject.map(|s| &s.id).or(f.certificate.as_ref().map(|c| &c.invariant))),
                f.line.map_or_else(|| "null".into(), |l| l.to_string()),
                quoted(&f.message),
                field(subject.and_then(|s| s.stuck.as_ref())),
                field(subject.map(|s| &s.next)),
            )
        });
        let tries = self.tries.iter().map(|(fact, result, why)| format!("{{\"fact\":{},\"result\":{},\"reason\":{}}}", quoted(fact), quoted(result), quoted(why)));
        let facts = self.facts.iter().map(|(claim, facts)| format!("{{\"claim\":{},\"facts\":{}}}", quoted(claim), list(facts)));
        format!(
            "{{\"version\":1,\"command\":\"prove\",\"status\":{},\"exit_code\":{},\"message\":{},\"tries\":[{}],\"findings\":[{}],\"proof\":[{}],\"wrote\":{},\"added\":{},\"removed\":{},\"notes\":{},\"next\":{}}}",
            quoted(status),
            self.code,
            quoted(&self.headline),
            tries.collect::<Vec<_>>().join(","),
            findings.collect::<Vec<_>>().join(","),
            facts.collect::<Vec<_>>().join(","),
            self.wrote.as_ref().map_or_else(|| "null".into(), |f| quoted(&f.display().to_string())),
            list(&self.added),
            list(&self.removed),
            list(&self.notes),
            self.next.as_ref().map_or_else(|| "null".into(), |n| quoted(n)),
        )
    }
}
