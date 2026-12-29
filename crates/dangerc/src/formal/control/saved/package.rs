//! `danger prove` for every model of a package or a folder, each by a process of its own, since a
//! process proves one spec at a time.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use super::command::{BROKEN, INVALID, REFUSED, SETTLED, UNDECIDED};
use super::Book;
use crate::ast::Only;
use crate::cli::{brief, quoted};
use crate::cargo::json::Json;

/// How many models are proved at a time. Each has solvers of its own.
const ABREAST: usize = 4;

/// What to do with each model.
pub struct Request {
    pub folder: PathBuf,
    pub check: bool,
    pub fresh: bool,
    pub protect_specs: Option<String>,
    pub json: bool,
}

/// One proof: a model, the variants that are on, and the spec if it is of one.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Case {
    file: PathBuf,
    spec: Option<String>,
    variants: Vec<String>,
}

struct Told {
    case: Case,
    code: u8,
    report: String,
}

/// The folder that `path` asks for, if it is one or the manifest of a package.
pub fn folder(path: &Path) -> Option<PathBuf> {
    let folder = if path.file_name().is_some_and(|name| name == "Cargo.toml") { path.parent()? } else { path };
    let folder = if folder.as_os_str().is_empty() { Path::new(".") } else { folder };
    folder.is_dir().then(|| folder.to_path_buf())
}

/// The files below `folder` that end in one of `endings`, without what is hidden or built.
fn files(folder: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let unread = |e: std::io::Error| format!("cannot read {}: {e}", folder.display());
    for entry in std::fs::read_dir(folder).map_err(unread)? {
        let entry = entry.map_err(unread)?;
        let kind = entry.file_type().map_err(unread)?;
        let name = entry.file_name();
        let path = entry.path();
        if kind.is_dir() && name != "target" && !name.as_encoded_bytes().starts_with(b".") {
            files(&path, out)?;
        } else if kind.is_file() && path.extension().is_some_and(|e| e == "dg" || e == "proof") {
            out.push(if folder == Path::new(".") { PathBuf::from(name) } else { path });
        }
    }
    Ok(())
}

/// The model that a file of facts belongs to, and the spec in its name.
fn owner(proof: &Path, models: &BTreeSet<PathBuf>) -> Option<(PathBuf, Option<String>)> {
    let whole = proof.with_extension("dg");
    if models.contains(&whole) {
        return Some((whole, None));
    }
    let stem = proof.file_stem().map(Path::new)?;
    let model = proof.with_file_name(stem).with_extension("dg");
    models.contains(&model).then(|| (model, stem.extension().map(|s| s.to_string_lossy().into_owned())))
}

/// The proofs that a model should have although it may have none yet, or why it cannot be read.
fn wanted(file: &Path) -> Result<Vec<Case>, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
    if !crate::cargo::is_model(&text).map_err(|e| format!("{}: {e}", file.display()))? {
        return Ok(Vec::new());
    }
    let program = crate::Source::load(file)?.program.for_build(Only::Model);
    let case = |spec| Case { file: file.to_path_buf(), spec, variants: Vec::new() };
    if program.procs.is_empty() && !program.specs.is_empty() {
        let specs = program.specs.iter().filter(|s| !s.invariants.is_empty());
        return Ok(specs.map(|s| case(Some(s.name.clone()))).collect());
    }
    Ok(if super::super::stated(&program).is_empty() { Vec::new() } else { vec![case(None)] })
}

fn error(headline: &str) -> String {
    format!("{{\"status\":\"invalid\",\"exit_code\":{INVALID},\"message\":{}}}", quoted(headline))
}

/// Asks a process of its own for one proof.
fn prove(request: &Request, case: &Case) -> (u8, String) {
    let mut command = match std::env::current_exe() {
        Ok(danger) => Command::new(danger),
        Err(e) => return (INVALID, error(&format!("cannot find danger: {e}"))),
    };
    command.arg("prove").arg(&case.file).arg("--json");
    command.args(case.variants.iter().flat_map(|v| ["--variant", v]));
    command.args(case.spec.iter().flat_map(|s| ["--spec", s]));
    if let Some(git_ref) = &request.protect_specs {
        command.args(["--protect-specs", git_ref]);
    }
    command.args(request.check.then_some("--check")).args(request.fresh.then_some("--fresh"));
    match danger_rt::lifeline::output(&mut command) {
        Err(e) => (INVALID, error(&format!("cannot start danger: {e}"))),
        Ok(out) => {
            let text = String::from_utf8_lossy(&out.stdout).trim().to_owned();
            match out.status.code().and_then(|c| u8::try_from(c).ok()) {
                Some(code) if code <= INVALID && Json::parse(&text).is_ok() => (code, text),
                _ => (INVALID, error(&format!("danger ended without an answer: {}", String::from_utf8_lossy(&out.stderr).trim()))),
            }
        }
    }
}

/// Proves each case, several at a time, and gives the answers in order. Those that share a file of
/// facts go one after the other, since each writes the whole file.
fn all(request: &Request, cases: Vec<Case>) -> Vec<Told> {
    let files: Vec<&[Case]> = cases.chunk_by(|a, b| a.file == b.file && a.spec == b.spec).collect();
    let next = AtomicUsize::new(0);
    let told = Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().div_ceil(2)).min(ABREAST).min(files.len());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                while let Some(cases) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    for case in *cases {
                        let (code, report) = prove(request, case);
                        told.lock().unwrap().push(Told { case: case.clone(), code, report });
                    }
                }
            });
        }
    });
    told.into_inner().unwrap()
}

impl Case {
    fn name(&self) -> String {
        let variants: String = self.variants.iter().map(|v| format!(" --variant {v}")).collect();
        format!("{}{}{variants}", self.file.display(), self.spec.iter().map(|s| format!(" --spec {s}")).collect::<String>())
    }

    /// `report` with the names of what it is about before the rest.
    fn json(&self, report: &str) -> String {
        let variants: Vec<String> = self.variants.iter().map(|v| quoted(v)).collect();
        let spec = self.spec.as_ref().map_or_else(|| "null".into(), |s| quoted(s));
        format!("{{\"file\":{},\"variants\":[{}],\"spec\":{spec},{}", quoted(&self.file.to_string_lossy()), variants.join(","), &report[1..])
    }
}

impl Told {
    fn text(&self) -> String {
        let Ok(report) = Json::parse(&self.report) else { return String::new() };
        let mut out = format!("{}: {}\n", self.case.name(), report.get("message").text());
        if self.code != SETTLED {
            for claim in report.get("unproved").array() {
                let id = claim.get("claim");
                let name = if id.is_null() { String::new() } else { format!("`{}`: ", id.text()) };
                out.push_str(&format!("  {name}{}\n", claim.get("reason").text()));
            }
            if !report.get("next").is_null() {
                out.push_str(&format!("  next: {}\n", report.get("next").text()));
            } else if self.code == BROKEN {
                out.push_str(&format!("  next: danger check {}\n", self.case.name()));
            }
        }
        out
    }
}

fn collected(request: &Request) -> Result<(Vec<Told>, usize), String> {
    let mut found = Vec::new();
    files(&request.folder, &mut found)?;
    let (models, proofs): (BTreeSet<PathBuf>, BTreeSet<PathBuf>) = found.into_iter().partition(|f| f.extension().is_some_and(|e| e == "dg"));
    let mut cases = BTreeSet::new();
    let mut told = Vec::new();
    for proof in &proofs {
        let Some((file, spec)) = owner(proof, &models) else {
            let case = Case { file: proof.clone(), spec: None, variants: Vec::new() };
            let headline = format!("no model beside {} has this name, so nothing checks it", proof.display());
            let report = format!("{{\"status\":\"undecided\",\"exit_code\":{UNDECIDED},\"message\":{},\"saved\":\"stale\"}}", quoted(&headline));
            told.push(Told { case, code: UNDECIDED, report });
            continue;
        };
        let book = Book::read(proof);
        let selections: BTreeSet<Vec<String>> = book.blocks.iter().map(|b| b.variants.clone()).collect();
        let selections = if selections.is_empty() { BTreeSet::from([Vec::new()]) } else { selections };
        cases.extend(selections.into_iter().map(|variants| Case { file: file.clone(), spec: spec.clone(), variants }));
    }
    let mut without = 0;
    for file in &models {
        match wanted(file) {
            Err(_) if request.check && !cases.iter().any(|c| c.file == *file) => without += 1,
            Err(why) => {
                cases.retain(|c| c.file != *file);
                told.push(Told { case: Case { file: file.clone(), spec: None, variants: Vec::new() }, code: INVALID, report: error(&why) });
            }
            Ok(more) if request.check => without += more.iter().filter(|c| !cases.contains(c)).count(),
            Ok(more) => cases.extend(more),
        }
    }
    told.extend(all(request, cases.into_iter().collect()));
    told.sort_by(|a, b| a.case.cmp(&b.case));
    Ok((told, without))
}

/// Proves every model below a folder, or with `--check` asks of every saved proof whether it is current.
pub fn run(request: &Request) -> ExitCode {
    const FIRST: [u8; 5] = [BROKEN, INVALID, UNDECIDED, REFUSED, SETTLED];
    let folder = request.folder.display();
    let fail = |why: String| {
        if request.json {
            brief::emit(&format!("{{\"version\":1,\"command\":\"prove\",\"input\":{},{}", quoted(&folder.to_string()), &error(&why)[1..]));
        } else {
            eprintln!("danger: {why}");
        }
        ExitCode::from(INVALID)
    };
    let (told, without) = match collected(request) {
        Ok(found) => found,
        Err(why) => return fail(why),
    };
    if told.is_empty() {
        return fail(if request.check { format!("{folder} has no saved proof to check. danger prove {folder} writes them") } else { format!("{folder} has no .dg model that states an invariant, lemma or transition") });
    }
    let code = FIRST.into_iter().find(|c| told.iter().any(|t| t.code == *c)).unwrap_or(INVALID);
    let good = told.iter().filter(|t| t.code == SETTLED).count();
    let mut headline = if request.check { format!("{good} of {} saved proofs are current", told.len()) } else { format!("{good} of {} proofs settle every invariant, lemma and transition", told.len()) };
    if without > 0 {
        headline.push_str(&format!(", and {without} more models have none"));
    }
    if request.json {
        let status = match code {
            SETTLED => "settled",
            BROKEN => "broken",
            UNDECIDED => "undecided",
            REFUSED => "refused",
            _ => "invalid",
        };
        let models: Vec<String> = told.iter().map(|t| t.case.json(&t.report)).collect();
        brief::emit(&format!(
            "{{\"version\":1,\"command\":\"prove\",\"input\":{},\"status\":\"{status}\",\"exit_code\":{code},\"message\":{},\"models\":[{}]}}",
            quoted(&folder.to_string()),
            quoted(&headline),
            models.join(",")
        ));
    } else {
        told.iter().for_each(|t| print!("{}", t.text()));
        println!("{headline}");
    }
    ExitCode::from(code)
}
