//! `danger audit FILE.dg --mutate f,g`: changes one comparison, `&&` or `||`, boolean or integer
//! literal of the named functions at a time, and asks whether some claim notices.
//!
//! The file is read, lowered and proved once. Each mutant is proved in this process, without a
//! checker to compile, and only for the claims that can call the function it changes: a claim that
//! cannot gives the original's answer. A mutant that no claim reaches is reported as such at once.
//! The explorer runs only for a mutant that the prover leaves open.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::Instant;

use danger_rt::claims::Status;

use crate::ast::{Only, Program};
use crate::cli::quoted;
use crate::formal::control::mutate::{BaseContext, FastVerdict, WorkerSession};
use crate::formal::control::recent;
use crate::lexer::{self, Kind, Token};
use crate::{quick, write_if_changed, Source};

const USAGE: &str = "usage: danger audit FILE.dg --mutate f,g [--only PREFIX] [--limit N] [--jobs N] [--no-explore] [--variant NAME]... [--model NAME] [--spec NAME] [--json | --brief]";

#[derive(Default)]
struct Request {
    file: PathBuf,
    functions: Vec<String>,
    only: Option<String>,
    limit: Option<usize>,
    jobs: Option<usize>,
    explore: bool,
    json: bool,
    variants: Vec<String>,
    model: Option<String>,
    spec: Option<String>,
}

fn request(args: &[OsString]) -> Result<Request, String> {
    let mut out = Request { explore: true, ..Request::default() };
    let mut args = args.iter().map(|a| a.to_str().ok_or("`danger audit` arguments must be UTF-8"));
    let mut files = Vec::new();
    while let Some(arg) = args.next() {
        let arg = arg?;
        let mut value = |what: &str| args.next().transpose()?.map(str::to_owned).ok_or(format!("{arg} takes {what}"));
        let mut count = |what: &str| -> Result<usize, String> {
            let n = value(what)?;
            n.parse().ok().filter(|&n| n > 0).ok_or(format!("{arg} takes a positive integer, not `{n}`"))
        };
        match arg {
            "--mutate" => out.functions.extend(value("the names of functions, such as f,g")?.split(',').map(str::trim).filter(|n| !n.is_empty()).map(str::to_owned)),
            "--only" => out.only = Some(value("the start of a site")?),
            "--limit" => out.limit = Some(count("a positive integer")?),
            "--jobs" => out.jobs = Some(count("a positive integer")?),
            "--no-explore" => out.explore = false,
            "--json" | "--brief" => out.json = true,
            "--variant" => out.variants.push(value("a name")?),
            "--model" => out.model = Some(value("a name")?),
            "--spec" => out.spec = Some(value("a name")?),
            flag if flag.starts_with('-') => return Err(format!("`--mutate` takes no `{flag}`. {USAGE}")),
            file => files.push(PathBuf::from(file)),
        }
    }
    let [file] = &files[..] else { return Err(format!("`danger audit` takes one .dg file. {USAGE}")) };
    if file.extension().is_none_or(|e| e != "dg") {
        return Err(format!("{} is not a .dg file. {USAGE}", file.display()));
    }
    if out.functions.is_empty() {
        return Err(format!("--mutate takes the names of the functions to change. {USAGE}"));
    }
    out.file.clone_from(file);
    out.variants.sort();
    out.variants.dedup();
    Ok(out)
}

/// One change to the file.
struct Site {
    /// `f@LINE:COLUMN:FROM->TO`, the line counted from the function's first and the column in
    /// characters from 1: the label that a mutation script writes in `// equivalent:` lines.
    label: String,
    function: String,
    /// In the file.
    line: usize,
    /// The whole file with the change made.
    text: String,
    /// It changes an integer literal, which may make the program one that rustc refuses.
    number: bool,
}

/// The function `name` in `text`, as the span of its characters: from `fn` or `pub fn` at the start
/// of a line to the brace that closes the first one after it.
fn function(text: &[char], name: &str) -> Option<(usize, usize)> {
    let starts = |at: usize, word: &str| text.len() >= at + word.len() && text[at..at + word.len()].iter().copied().eq(word.chars());
    let heads = [format!("fn {name}("), format!("pub fn {name}(")];
    let start = (0..text.len()).find(|&at| (at == 0 || text[at - 1] == '\n') && heads.iter().any(|h| starts(at, h)))?;
    let open = (start..text.len()).find(|&at| text[at] == '{')?;
    let mut depth = 0;
    for (at, &c) in text.iter().enumerate().skip(open) {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((start, at));
                }
            }
            _ => {}
        }
    }
    None
}

fn word(c: Option<&char>) -> bool {
    c.is_some_and(|c| c.is_alphanumeric() || *c == '_')
}

/// The token of a site at `at`, if one starts there, as the pattern
/// `==|!=|<=|>=|&&|\|\||(?<![<>-])[<>](?![<>=])|\b\d+\b|\btrue\b|\bfalse\b` matches it.
fn token(text: &[char], at: usize) -> Option<usize> {
    let here = |k: usize| text.get(at + k).copied();
    let pair = [here(0), here(1)];
    if matches!(pair, [Some('=' | '!' | '<' | '>'), Some('=')] | [Some('&'), Some('&')] | [Some('|'), Some('|')]) {
        return Some(2);
    }
    let before = at.checked_sub(1).and_then(|b| text.get(b));
    if matches!(here(0), Some('<' | '>')) && !matches!(before, Some('<' | '>' | '-')) && !matches!(here(1), Some('<' | '>' | '=')) {
        return Some(1);
    }
    if word(before) {
        return None;
    }
    if here(0).is_some_and(|c| c.is_ascii_digit()) {
        let end = (at..text.len()).find(|&k| !text[k].is_ascii_digit()).unwrap_or(text.len());
        return (!word(text.get(end))).then_some(end - at);
    }
    for literal in ["true", "false"] {
        let n = literal.len();
        if text.len() >= at + n && text[at..at + n].iter().copied().eq(literal.chars()) && !word(text.get(at + n)) {
            return Some(n);
        }
    }
    None
}

/// A decimal number plus `by`, which is 1 or -1, with no leading zeros.
fn moved(digits: &str, by: i8) -> Option<String> {
    let trimmed = digits.trim_start_matches('0');
    let mut out: Vec<u8> = if trimmed.is_empty() { vec![b'0'] } else { trimmed.bytes().collect() };
    if by < 0 && out == *b"0" {
        return None;
    }
    let mut k = out.len();
    loop {
        if k == 0 {
            out.insert(0, b'1');
            break;
        }
        k -= 1;
        match (by > 0, out[k]) {
            (true, b'9') => out[k] = b'0',
            (true, d) => {
                out[k] = d + 1;
                break;
            }
            (false, b'0') => out[k] = b'9',
            (false, d) => {
                out[k] = d - 1;
                break;
            }
        }
    }
    let text = String::from_utf8(out).ok()?;
    let text = text.trim_start_matches('0');
    Some(if text.is_empty() { "0".to_owned() } else { text.to_owned() })
}

fn options(token: &str) -> Vec<String> {
    let all: &[&str] = match token {
        "==" => &["!="],
        "!=" => &["=="],
        "<=" => &["<", "=="],
        ">=" => &[">", "=="],
        "<" => &["<=", "!="],
        ">" => &[">=", "!="],
        "&&" => &["||"],
        "||" => &["&&"],
        "true" => &["false"],
        "false" => &["true"],
        number => return [moved(number, 1), moved(number, -1)].into_iter().flatten().collect(),
    };
    all.iter().map(|s| (*s).to_owned()).collect()
}

/// Every change of one site in the body of the function `name`.
fn sites(text: &[char], name: &str) -> Result<Vec<Site>, String> {
    let (start, end) = function(text, name).ok_or(format!("no function `{name}` starts a line of the file"))?;
    let body = &text[start..=end];
    let first = text[..start].iter().filter(|c| **c == '\n').count() + 1;
    let mut out = Vec::new();
    let mut at = body.iter().position(|c| *c == '{').unwrap_or(body.len());
    while at < body.len() {
        let Some(n) = token(body, at) else {
            at += 1;
            continue;
        };
        let from: String = body[at..at + n].iter().collect();
        let line_start = body[..at].iter().rposition(|c| *c == '\n').map_or(0, |k| k + 1);
        let prefix: String = body[line_start..at].iter().collect();
        if !prefix.contains("//") {
            let line = body[..at].iter().filter(|c| **c == '\n').count() + 1;
            let column = at - line_start + 1;
            for to in options(&from) {
                let mut changed: String = text[..start + at].iter().collect();
                changed.push_str(&to);
                changed.extend(&text[start + at + n..]);
                let number = from.starts_with(|c: char| c.is_ascii_digit());
                out.push(Site { label: format!("{name}@{line}:{column}:{from}->{to}"), function: name.to_owned(), line: first + line - 1, text: changed, number });
            }
        }
        at += n;
    }
    Ok(out)
}

/// Which claims can call each function.
struct Cone {
    /// The functions each function names.
    calls: BTreeMap<String, BTreeSet<String>>,
    /// The functions that each invariant names.
    claims: Vec<(String, BTreeSet<String>)>,
    /// Those that the rest of the file names: processes, lemmas, transitions, initial values.
    rest: BTreeSet<String>,
}

/// What a mutant must be proved for.
enum Reach {
    /// Something other than an invariant calls the function, so each claim may change.
    All,
    Claims(BTreeSet<String>),
    Nothing,
}

impl Cone {
    /// Reads the items at the top of the file from its tokens. A function in an `impl` counts with
    /// the rest of the file, which only makes more claims count.
    fn of(tokens: &[Token]) -> Cone {
        let mut cone = Cone { calls: BTreeMap::new(), claims: Vec::new(), rest: BTreeSet::new() };
        let names = |part: &[Token]| part.iter().filter(|t| t.kind == Kind::Ident).map(|t| t.text.clone()).collect::<BTreeSet<_>>();
        let (mut at, mut depth) = (0, 0usize);
        while at < tokens.len() {
            let t = &tokens[at];
            let next = tokens.get(at + 1).filter(|n| n.kind == Kind::Ident);
            if depth == 0 && t.kind != Kind::Literal && t.text == "spec" {
                if let Some(open) = tokens[at + 1..].iter().position(|n| n.kind == Kind::Punct && n.text == "{").map(|o| at + 1 + o) {
                    let close = item_end(tokens, at, true);
                    let mut inner_at = open + 1;
                    let mut inner_depth = 0usize;
                    while inner_at + 1 < close {
                        let it = &tokens[inner_at];
                        if inner_depth == 0 && it.kind != Kind::Literal && it.text == "invariant" {
                            if let Some(name) = tokens.get(inner_at + 1).filter(|n| n.kind == Kind::Ident) {
                                let end = item_end(tokens, inner_at, false).min(close);
                                cone.claims.push((name.text.clone(), names(&tokens[inner_at + 2..end])));
                                inner_at = end;
                                continue;
                            }
                        }
                        if it.kind == Kind::Punct {
                            match it.text.as_str() {
                                "{" | "(" | "[" => inner_depth += 1,
                                "}" | ")" | "]" => inner_depth = inner_depth.saturating_sub(1),
                                _ => {}
                            }
                        } else if it.kind == Kind::Ident {
                            cone.rest.insert(it.text.clone());
                        }
                        inner_at += 1;
                    }
                    at = close;
                    continue;
                }
            }
            if depth == 0 && t.kind != Kind::Literal && matches!(t.text.as_str(), "fn" | "invariant") {
                if let Some(name) = next {
                    let end = item_end(tokens, at, t.text == "fn");
                    let part = names(&tokens[at + 2..end]);
                    if t.text == "fn" {
                        cone.calls.entry(name.text.clone()).or_default().extend(part);
                    } else {
                        cone.claims.push((name.text.clone(), part));
                    }
                    at = end;
                    continue;
                }
            }
            if t.kind == Kind::Punct {
                match t.text.as_str() {
                    "{" | "(" | "[" => depth += 1,
                    "}" | ")" | "]" => depth = depth.saturating_sub(1),
                    _ => {}
                }
            } else if t.kind == Kind::Ident {
                cone.rest.insert(t.text.clone());
            }
            at += 1;
        }
        cone
    }

    /// The functions that `roots` call, themselves among them.
    fn reached(&self, roots: &BTreeSet<String>) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<&String> = roots.iter().collect();
        while let Some(name) = stack.pop() {
            if let Some(calls) = self.calls.get(name) {
                if seen.insert(name.clone()) {
                    stack.extend(calls);
                }
            }
        }
        seen
    }

    fn reach(&self, function: &str, program: &Program) -> Reach {
        if self.reached(&self.rest).contains(function) {
            return Reach::All;
        }
        let mut claims: BTreeSet<String> = self.claims.iter().filter(|(_, roots)| self.reached(roots).contains(function)).map(|(n, _)| n.clone()).collect();
        // A claim that the file states some other way than `invariant NAME:` is proved again.
        claims.extend(program.invariants.iter().filter(|i| !self.claims.iter().any(|(n, _)| *n == i.name)).map(|i| i.name.clone()));
        if claims.is_empty() { Reach::Nothing } else { Reach::Claims(claims) }
    }
}

/// The end of the item that starts at `at`: past the brace that closes a function's body, or past
/// the `;` that ends a claim.
fn item_end(tokens: &[Token], at: usize, body: bool) -> usize {
    let mut depth = 0usize;
    let mut opened = false;
    for (k, t) in tokens.iter().enumerate().skip(at) {
        if t.kind != Kind::Punct {
            continue;
        }
        match t.text.as_str() {
            "{" | "(" | "[" => {
                depth += 1;
                opened |= t.text == "{";
            }
            "}" | ")" | "]" => {
                depth = depth.saturating_sub(1);
                if body && opened && depth == 0 && t.text == "}" {
                    return k + 1;
                }
            }
            ";" if !body && depth == 0 => return k + 1,
            _ => {}
        }
    }
    tokens.len()
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Outcome {
    Killed,
    Survived,
    Equivalent,
    Undecided,
    Invalid,
    Unreached,
}

impl Outcome {
    const ALL: [Outcome; 6] = [Outcome::Killed, Outcome::Survived, Outcome::Equivalent, Outcome::Undecided, Outcome::Invalid, Outcome::Unreached];

    fn slug(self) -> &'static str {
        match self {
            Outcome::Killed => "killed",
            Outcome::Survived => "survived",
            Outcome::Equivalent => "equivalent",
            Outcome::Undecided => "undecided",
            Outcome::Invalid => "invalid",
            Outcome::Unreached => "unreached",
        }
    }
}

struct Verdict {
    outcome: Outcome,
    /// The claims that were proved again, or None for every claim.
    claims: Option<Vec<String>>,
    /// The claim that broke, for a mutant that is killed.
    by: Option<String>,
    reason: String,
    seconds: f64,
}

/// What stays the same for every mutant.
struct Base<'a> {
    request: &'a Request,
    source: &'a Source,
    cone: Cone,
    /// The claims that the original proves.
    proved: BTreeSet<String>,
    equivalent: BTreeMap<String, String>,
}

/// The best answer for each claim: one proof of it is enough.
fn statuses(answers: &[danger_rt::claims::Claim]) -> BTreeMap<String, (&Status, &str)> {
    let mut out: BTreeMap<String, (&Status, &str)> = BTreeMap::new();
    for claim in answers {
        let proved = matches!(claim.status, Status::Proved { .. });
        if proved || !out.contains_key(&claim.id) {
            out.insert(claim.id.clone(), (&claim.status, &claim.reason));
        }
    }
    out
}

impl Base<'_> {
    /// The program of `source` as a proof reads it.
    fn program(&self, source: &Source) -> Result<Program, String> {
        let locate = |e| crate::located(&source.display, &source.text, e);
        let mut program = source.program.for_build(Only::Model);
        program.apply_model(self.request.model.as_deref()).map_err(locate)?;
        if let Some(spec) = crate::spec_proof::chosen(&program, self.request.spec.as_deref()).map_err(|why| format!("{}: {why}", source.display))? {
            program = crate::spec_proof::lower(&program, spec).map_err(|why| format!("{}: {why}", source.display))?;
        }
        crate::sema::analyze(&program).map_err(locate)?;
        Ok(program)
    }

    /// Where worker `k` builds what it must.
    fn worker(&self, k: usize) -> (String, PathBuf) {
        let key = format!("{}-mutate{k}", self.source.key);
        let dir = self.source.home.work.join("danger").join(format!("{}-{key}", self.source.stem));
        (key, dir)
    }

    /// Whether rustc takes the checker of `source`. Only rustc refuses an array of the wrong
    /// length, or a shift or an index that it can see is out of range.
    fn compiles(&self, source: &Source, dir: &Path, key: &str) -> Result<(), String> {
        let generated = source.generated(self.request.model.as_deref(), false, false)?;
        let path = dir.join("src").join("check.rs");
        std::fs::create_dir_all(dir.join("src")).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        write_if_changed(&path, &generated.checker)?;
        let (runtime, shared) = (source.home.runtime(), source.home.shared());
        let name = format!("{}-{key}", source.stem);
        let quick = quick::Quick { made: quick::Made::Draft, runtime: &runtime, shared: &shared, target: dir, source: &path, name: &name, variants: &self.request.variants };
        match quick.messages(&path) {
            Some(output) if !output.status.success() => {
                let said = String::from_utf8_lossy(&output.stderr);
                let first = said.lines().find_map(|l| l.split("\"message\":\"").nth(1)).and_then(|m| m.split('"').next()).unwrap_or("rustc refuses it");
                Err(format!("rustc refuses it: {first}"))
            }
            _ => Ok(()),
        }
    }

    fn judge(&self, site: &Site, worker: usize, fast: Option<&BaseContext<'_>>, session: Option<&mut WorkerSession>) -> Verdict {
        let started = Instant::now();
        let mut verdict = self.decide(site, worker, fast, session);
        if verdict.outcome == Outcome::Survived || (verdict.outcome == Outcome::Undecided && self.equivalent.contains_key(&site.label)) {
            if let Some(why) = self.equivalent.get(&site.label) {
                verdict.outcome = Outcome::Equivalent;
                verdict.reason = format!("listed as equivalent: {why}");
            }
        }
        verdict.seconds = started.elapsed().as_secs_f64();
        verdict
    }

    fn decide(&self, site: &Site, worker: usize, fast: Option<&BaseContext<'_>>, session: Option<&mut WorkerSession>) -> Verdict {
        let verdict = |outcome, claims, by, reason: String| Verdict { outcome, claims, by, reason, seconds: 0.0 };
        let invalid = |why: String| verdict(Outcome::Invalid, None, None, why);
        let (key, dir) = self.worker(worker);
        let mut source = match Source::of_text(&self.source.file, site.text.clone()) {
            Ok(source) => source,
            Err(why) => return invalid(why),
        };
        (source.show_timings, source.key, source.crate_dir) = (false, key.clone(), dir.clone());
        let mut program = match self.program(&source) {
            Ok(program) => program,
            Err(why) => return invalid(why),
        };
        if site.number {
            if let Err(why) = self.compiles(&source, &dir, &key) {
                return invalid(why);
            }
        }
        let claims = match self.cone.reach(&site.function, &program) {
            Reach::Nothing => return verdict(Outcome::Unreached, Some(Vec::new()), None, format!("no claim calls `{}`", site.function)),
            Reach::All => None,
            Reach::Claims(claims) => Some(claims.into_iter().collect::<Vec<_>>()),
        };
        if let (Some(fast), Some(session)) = (fast, session) {
            if let Some(outcome) = session.check_mutant(fast, &program, &site.function) {
                return match outcome {
                    FastVerdict::Killed { claim, reason } => verdict(Outcome::Killed, claims, Some(claim), reason),
                    FastVerdict::Survived => verdict(Outcome::Survived, claims, None, "every claim that it reaches is proved".into()),
                };
            }
        }
        if let Some(chosen) = &claims {
            program.invariants.retain(|i| chosen.contains(&i.name));
        }
        let (findings, answers) = crate::formal::prove_claims(&source.stem, &source.file, &program, &self.request.variants);
        if let Some(about) = findings.iter().filter_map(|f| f.subject.as_ref()).find(|about| about.run.is_some()) {
            return verdict(Outcome::Killed, claims, Some(about.id.clone()), about.reason.clone());
        }
        let now = statuses(&answers);
        let open = now.iter().find(|(id, (status, _))| self.proved.contains(*id) && !matches!(status, Status::Proved { .. }));
        let Some((id, (_, why))) = open else {
            return verdict(Outcome::Survived, claims, None, "every claim that it reaches is proved".into());
        };
        let mut why = format!("`{id}` is not proved: {why}");
        if self.request.explore {
            let inv = crate::Invocation { command: "check".into(), file: source.file.clone(), variants: self.request.variants.clone(), model: self.request.model.clone(), spec: self.request.spec.clone(), ..crate::Invocation::default() };
            match crate::search::broken_at(&source, &inv, &[], None, None) {
                Ok(broken) if !broken.is_empty() => {
                    return verdict(Outcome::Killed, claims, Some(broken[0].clone()), "a run of the model's values breaks it".into());
                }
                Ok(_) => why.push_str("; the explorer finds no run of the model's values that breaks a claim"),
                Err(failed) => {
                    if let Err(refused) = self.compiles(&source, &dir, &key) {
                        return invalid(refused);
                    }
                    why = format!("{why}; {failed}");
                }
            }
        }
        verdict(Outcome::Undecided, claims, None, why)
    }
}

pub fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let json = args.iter().filter_map(|a| a.to_str()).any(crate::cli::brief::asks_for_json);
    match request(args).and_then(|request| mutate(&request).map(|out| (request, out))) {
        Ok((request, (text, code))) => {
            if request.json {
                crate::cli::brief::emit(&text);
            } else {
                print!("{text}");
            }
            Ok(ExitCode::from(code))
        }
        Err(why) => {
            super::report::error(json, &why);
            Ok(ExitCode::from(4))
        }
    }
}

fn mutate(request: &Request) -> Result<(String, u8), String> {
    let started = Instant::now();
    let source = Source::load(&request.file)?;
    source.validate_case(&request.variants, request.model.as_deref(), request.spec.as_deref())?;
    source.shows_its_state()?;
    crate::formal::z3::prepare()?;
    let text: Vec<char> = source.text.chars().collect();
    let mut all = Vec::new();
    for name in &request.functions {
        all.extend(sites(&text, name)?);
    }
    all.sort_by_key(|s| (function(&text, &s.function).map(|f| f.0), 0));
    if let Some(only) = &request.only {
        all.retain(|s| s.label.starts_with(only.as_str()));
    }
    if let Some(limit) = request.limit {
        all.truncate(limit);
    }
    let tokens = lexer::lex(&source.text).map_err(|e| crate::located(&source.display, &source.text, e))?;
    let equivalent = source.text.lines().filter_map(|l| l.strip_prefix("// equivalent: ")).filter_map(|l| l.split_once(' ')).map(|(s, why)| (s.to_owned(), why.to_owned())).collect();
    let mut base = Base { request, source: &source, cone: Cone::of(&tokens), proved: BTreeSet::new(), equivalent };
    let program = base.program(&source)?;
    // Beside those of `danger prove`, which asks nothing of any mutant.
    recent::begin(&source.home.work, &request.file.with_extension("mutants"));
    let (findings, answers) = crate::formal::prove_claims(&source.stem, &source.file, &program, &request.variants);
    if let Some(about) = findings.iter().filter_map(|f| f.subject.as_ref()).find(|about| about.run.is_some()) {
        let why = format!("{} breaks `{}` as it is: {}. A mutant shows something only beside claims that hold", source.display, about.id, about.reason);
        let out = if request.json { format!("{{\"version\":1,\"command\":\"audit\",\"mode\":\"mutate\",\"outcome\":\"broken\",\"exit_code\":1,\"error\":{}}}", quoted(&why)) } else { format!("{why}\n") };
        return Ok((out, 1));
    }
    base.proved = statuses(&answers).into_iter().filter(|(_, (s, _))| matches!(s, Status::Proved { .. })).map(|(id, _)| id).collect();
    let fast = BaseContext::build(&program, &request.variants, &base.proved);
    let jobs = request.jobs.unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get())).min(all.len().max(1));
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let verdicts: Mutex<Vec<Option<Verdict>>> = Mutex::new((0..all.len()).map(|_| None).collect());
    std::thread::scope(|scope| {
        for worker in 0..jobs {
            let (base, fast, all, next, done, verdicts) = (&base, fast.as_ref(), &all, &next, &done, &verdicts);
            scope.spawn(move || {
                let mut session = fast.and_then(WorkerSession::open);
                loop {
                    let k = next.fetch_add(1, Relaxed);
                    let Some(site) = all.get(k) else { break };
                    let verdict = base.judge(site, worker, fast, session.as_mut());
                    let n = done.fetch_add(1, Relaxed) + 1;
                    eprintln!("danger: mutant {n}/{} {}: {} ({:.1} s)", all.len(), site.label, verdict.outcome.slug(), verdict.seconds);
                    verdicts.lock().unwrap()[k] = Some(verdict);
                }
            });
        }
    });
    recent::end();
    let verdicts: Vec<Verdict> = verdicts.into_inner().unwrap().into_iter().map(|v| v.expect("every mutant is judged")).collect();
    let count = |o: Outcome| verdicts.iter().filter(|v| v.outcome == o).count();
    let counted = verdicts.len() - count(Outcome::Invalid) - count(Outcome::Equivalent);
    let score = if counted == 0 { 1.0 } else { count(Outcome::Killed) as f64 / counted as f64 };
    let code = if count(Outcome::Survived) + count(Outcome::Unreached) + count(Outcome::Undecided) > 0 { 2 } else { 0 };
    let seconds = started.elapsed().as_secs_f64();
    let out = if request.json { json(request, &source, &all, &verdicts, &base, score, code, seconds) } else { text_of(&source, &all, &verdicts, score, seconds) };
    Ok((out, code))
}

#[allow(clippy::too_many_arguments)]
fn json(request: &Request, source: &Source, all: &[Site], verdicts: &[Verdict], base: &Base<'_>, score: f64, code: u8, seconds: f64) -> String {
    let list = |items: &mut dyn Iterator<Item = String>| format!("[{}]", items.collect::<Vec<_>>().join(","));
    let mutants = all.iter().zip(verdicts).map(|(site, v)| {
        let claims = v.claims.as_ref().map_or("null".to_owned(), |c| list(&mut c.iter().map(|c| quoted(c))));
        let by = v.by.as_deref().map_or("null".to_owned(), quoted);
        format!(
            "{{\"site\":{},\"function\":{},\"line\":{},\"outcome\":\"{}\",\"claims\":{claims},\"by\":{by},\"reason\":{},\"seconds\":{:.3}}}",
            quoted(&site.label),
            quoted(&site.function),
            site.line,
            v.outcome.slug(),
            quoted(&v.reason),
            v.seconds
        )
    });
    let totals = Outcome::ALL.iter().map(|o| format!("\"{}\":{}", o.slug(), verdicts.iter().filter(|v| v.outcome == *o).count()));
    format!(
        "{{\"version\":1,\"command\":\"audit\",\"mode\":\"mutate\",\"input\":{},\"functions\":{},\"proved\":{},\"mutants\":{},\"totals\":{{{}}},\"score\":{score:.4},\"exit_code\":{code},\"seconds\":{seconds:.2}}}",
        quoted(&source.display),
        list(&mut request.functions.iter().map(|f| quoted(f))),
        list(&mut base.proved.iter().map(|c| quoted(c))),
        list(&mut mutants.into_iter()),
        totals.collect::<Vec<_>>().join(",")
    )
}

fn text_of(source: &Source, all: &[Site], verdicts: &[Verdict], score: f64, seconds: f64) -> String {
    let mut out = format!("danger audit {} --mutate  ·  {} mutants\n", source.display, all.len());
    for (site, v) in all.iter().zip(verdicts) {
        if matches!(v.outcome, Outcome::Survived | Outcome::Undecided | Outcome::Unreached) {
            out.push_str(&format!("  {:<10} {}  {}:{}  {}\n", v.outcome.slug().to_uppercase(), site.label, source.display, site.line, v.reason));
        }
    }
    let totals: Vec<String> = Outcome::ALL.iter().map(|o| format!("{} {}", verdicts.iter().filter(|v| v.outcome == *o).count(), o.slug())).collect();
    out.push_str(&format!("{}\nscore {score:.4}, in {seconds:.1} s\n", totals.join(", ")));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn labels(text: &str, name: &str) -> Vec<String> {
        let text: Vec<char> = text.chars().collect();
        sites(&text, name).unwrap().into_iter().map(|s| s.label).collect()
    }

    /// The labels are those of a script that changes the same tokens, so its `// equivalent:` lines
    /// keep naming the same sites.
    #[test]
    fn each_site_is_changed_once_and_named_by_its_place() {
        let text = "fn other() -> u64 { 1 }\nfn f(o: [u64; 529], j: u64) -> bool {\n    // j < 3 is a comment\n    let a: u64 = 100u64 + 07;\n    if j < 2 && o[0] >= S1 { true } else { j >> 1 == 0 || o[1] != 3 }\n}\n";
        let got = labels(text, "f");
        // As a script with the same pattern names them.
        let want = [
            "f@3:27:07->8", "f@3:27:07->6", "f@4:10:<-><=", "f@4:10:<->!=", "f@4:12:2->3", "f@4:12:2->1", "f@4:14:&&->||", "f@4:19:0->1", "f@4:22:>=->>", "f@4:22:>=->==", "f@4:30:true->false", "f@4:49:1->2", "f@4:49:1->0", "f@4:51:==->!=", "f@4:54:0->1", "f@4:56:||->&&", "f@4:61:1->2", "f@4:61:1->0", "f@4:64:!=->==", "f@4:67:3->4", "f@4:67:3->2",
        ];
        assert_eq!(got, want);
    }

    #[test]
    fn a_number_moves_by_one_in_decimal() {
        assert_eq!(moved("0", 1).as_deref(), Some("1"));
        assert_eq!(moved("0", -1), None);
        assert_eq!(moved("100", -1).as_deref(), Some("99"));
        assert_eq!(moved("999", 1).as_deref(), Some("1000"));
        assert_eq!(moved("18446744073709551615", 1).as_deref(), Some("18446744073709551616"));
    }

    #[test]
    fn a_claim_reaches_what_it_calls_and_what_they_call() {
        let source = "fn a() -> u64 { b() }\nfn b() -> u64 { 1 }\nfn c() -> u64 { 2 }\nfn d() -> u64 { 3 }\nshared x: u64 = 0;\nproc p { store x = d(); }\ninvariant one: a() == 1;\ninvariant two: c() == 2;\n";
        let program = crate::parser::parse(lexer::lex(source).unwrap()).unwrap();
        let cone = Cone::of(&lexer::lex(source).unwrap());
        let names = |r: Reach| match r {
            Reach::All => vec!["*".to_owned()],
            Reach::Claims(c) => c.into_iter().collect(),
            Reach::Nothing => Vec::new(),
        };
        assert_eq!(names(cone.reach("b", &program)), ["one"]);
        assert_eq!(names(cone.reach("c", &program)), ["two"]);
        assert_eq!(names(cone.reach("d", &program)), ["*"]);
        let alone = "fn a() -> u64 { 1 }\nfn e() -> u64 { 5 }\nshared x: u64 = 0;\nproc p { store x = 1; }\ninvariant one: a() == 1;\n";
        let program = crate::parser::parse(lexer::lex(alone).unwrap()).unwrap();
        assert!(matches!(Cone::of(&lexer::lex(alone).unwrap()).reach("e", &program), Reach::Nothing));
    }

    #[test]
    fn spec_cone_separates_invariants_from_actions() {
        let source = "\
fn act_fn(x: u64) -> u64 { if x < 4 { x + 1 } else { x } }
fn inv_fn(x: u64) -> bool { x <= 4 }
fn dead_fn() -> u64 { 9 }
spec Counter {
    var x: u64 = 0;
    action step() { x = act_fn(x); }
    invariant bounded: inv_fn(x);
}
";
        let tokens = lexer::lex(source).unwrap();
        let program = crate::parser::parse(tokens.clone()).unwrap();
        let cone = Cone::of(&tokens);
        let names = |r: Reach| match r {
            Reach::All => vec!["*".to_owned()],
            Reach::Claims(c) => c.into_iter().collect(),
            Reach::Nothing => Vec::new(),
        };
        assert_eq!(names(cone.reach("inv_fn", &program)), ["bounded"]);
        assert_eq!(names(cone.reach("act_fn", &program)), ["*"]);
        assert!(matches!(cone.reach("dead_fn", &program), Reach::Nothing));
    }

    #[test]
    fn persistent_worker_session_reuses_one_solver_and_matches_full_verdicts() {
        if !crate::formal::live_z3() {
            return;
        }
        let proc_src = "\
fn next_val(x: u64) -> u64 {
    if x < 3 { x + 1 } else { x }
}
fn ok_bound(x: u64) -> bool {
    x <= 3
}
fn unused() -> u64 {
    1
}
shared m: Mutex<u64> = 0;
proc p {
    loop {
        lock g = m {
            *g = next_val(*g);
        }
    }
}
invariant bound: ok_bound(*m);
";
        let source = Source::of_text(Path::new("proc_mut.dg"), proc_src.to_owned()).unwrap();
        let req = Request { file: source.file.clone(), functions: vec!["next_val".into(), "ok_bound".into(), "unused".into()], explore: false, ..Request::default() };
        let tokens = lexer::lex(&source.text).unwrap();
        let mut base = Base { request: &req, source: &source, cone: Cone::of(&tokens), proved: BTreeSet::new(), equivalent: BTreeMap::new() };
        let program = base.program(&source).unwrap();
        let (_, answers) = crate::formal::prove_claims(&source.stem, &source.file, &program, &[]);
        base.proved = statuses(&answers).into_iter().filter(|(_, (s, _))| matches!(s, Status::Proved { .. })).map(|(id, _)| id).collect();
        assert!(base.proved.contains("bound"), "proc proved: {:?}", base.proved);
        let fast = BaseContext::build(&program, &[], &base.proved).expect("base control system is directly inductive");
        let mut session = WorkerSession::open(&fast).expect("z3 session opens");

        let chars: Vec<char> = proc_src.chars().collect();
        let mut checked = Vec::new();
        for name in ["next_val", "ok_bound", "unused"] {
            checked.extend(sites(&chars, name).unwrap());
        }
        assert!(!checked.is_empty());
        let mut saw_fast_killed = false;
        let mut saw_fast_survived = false;
        for site in &checked {
            let fast_verdict = base.judge(site, 0, Some(&fast), Some(&mut session));
            let full_verdict = base.judge(site, 0, None, None);
            if fast_verdict.outcome == Outcome::Survived {
                assert_eq!(full_verdict.outcome, Outcome::Survived, "false survived on {}", site.label);
            } else if fast_verdict.outcome == Outcome::Killed {
                assert_ne!(full_verdict.outcome, Outcome::Survived, "false killed on {}", site.label);
            }
            if site.function == "unused" {
                assert_eq!(fast_verdict.outcome, Outcome::Unreached);
            }
            saw_fast_killed |= fast_verdict.outcome == Outcome::Killed;
            saw_fast_survived |= fast_verdict.outcome == Outcome::Survived;
        }
        assert_eq!(session.solver_starts(), 1);
        assert_eq!(session.resets(), 0);
        assert!(session.fast_decisions() > 0, "expected persistent session to decide mutants");
        assert!(saw_fast_killed, "expected at least one killed mutant");
        assert!(saw_fast_survived, "expected at least one survived mutant");

        let decided = session.fast_decisions();
        session.expire();
        for site in &checked {
            base.judge(site, 0, Some(&fast), Some(&mut session));
        }
        assert_eq!(session.resets(), 1, "a session whose time ran out begins again once");
        assert!(session.fast_decisions() > decided, "a session whose time ran out decides nothing more");

        let spec_src = "\
fn next_s(x: u64) -> u64 {
    if x < 2 { x + 1 } else { x }
}
fn ok_s(x: u64) -> bool {
    x <= 2
}
spec Counter {
    var x: u64 = 0;
    action step() { x = next_s(x); }
    invariant bounded: ok_s(x);
}
";
        let spec_source = Source::of_text(Path::new("spec_mut.dg"), spec_src.to_owned()).unwrap();
        let spec_req = Request { file: spec_source.file.clone(), functions: vec!["next_s".into(), "ok_s".into()], explore: false, spec: Some("Counter".into()), ..Request::default() };
        let spec_tokens = lexer::lex(&spec_source.text).unwrap();
        let mut spec_base = Base { request: &spec_req, source: &spec_source, cone: Cone::of(&spec_tokens), proved: BTreeSet::new(), equivalent: BTreeMap::new() };
        let spec_prog = spec_base.program(&spec_source).unwrap();
        let (_, spec_answers) = crate::formal::prove_claims(&spec_source.stem, &spec_source.file, &spec_prog, &[]);
        spec_base.proved = statuses(&spec_answers).into_iter().filter(|(_, (s, _))| matches!(s, Status::Proved { .. })).map(|(id, _)| id).collect();
        assert!(spec_base.proved.contains("bounded"), "spec proved: {:?}", spec_base.proved);
        let spec_fast = BaseContext::build(&spec_prog, &[], &spec_base.proved).expect("spec control system is directly inductive");
        let mut spec_session = WorkerSession::open(&spec_fast).expect("z3 session opens");
        let spec_chars: Vec<char> = spec_src.chars().collect();
        let mut spec_sites = sites(&spec_chars, "next_s").unwrap();
        spec_sites.extend(sites(&spec_chars, "ok_s").unwrap());
        let mut spec_killed = false;
        let mut spec_survived = false;
        for site in &spec_sites {
            let fv = spec_base.judge(site, 0, Some(&spec_fast), Some(&mut spec_session));
            let rv = spec_base.judge(site, 0, None, None);
            if fv.outcome == Outcome::Survived {
                assert_eq!(rv.outcome, Outcome::Survived, "spec false survived on {}", site.label);
            } else if fv.outcome == Outcome::Killed {
                assert_ne!(rv.outcome, Outcome::Survived, "spec false killed on {}", site.label);
            }
            spec_killed |= fv.outcome == Outcome::Killed;
            spec_survived |= fv.outcome == Outcome::Survived;
        }
        assert_eq!(spec_session.solver_starts(), 1);
        assert_eq!(spec_session.resets(), 0);
        assert!(spec_session.fast_decisions() > 0, "expected persistent spec session to decide mutants");
        assert!(spec_killed, "expected at least one killed spec mutant");
        assert!(spec_survived, "expected at least one survived spec mutant");
    }

    #[test]
    fn multi_step_bmc_kills_three_step_spec_mutant() {
        if !crate::formal::live_z3() {
            return;
        }
        let spec_src = "\
fn next_s(x: u64) -> u64 {
    if x < 2 { x + 1 } else { x }
}
fn ok_s(x: u64) -> bool {
    x <= 2
}
spec Counter {
    var x: u64 = 0;
    action step() { x = next_s(x); }
    invariant bounded: ok_s(x);
}
";
        let spec_source = Source::of_text(Path::new("bmc_mut.dg"), spec_src.to_owned()).unwrap();
        let spec_req = Request { file: spec_source.file.clone(), functions: vec!["next_s".into()], explore: false, spec: Some("Counter".into()), ..Request::default() };
        let spec_tokens = lexer::lex(&spec_source.text).unwrap();
        let mut spec_base = Base { request: &spec_req, source: &spec_source, cone: Cone::of(&spec_tokens), proved: BTreeSet::new(), equivalent: BTreeMap::new() };
        let spec_prog = spec_base.program(&spec_source).unwrap();
        let (_, spec_answers) = crate::formal::prove_claims(&spec_source.stem, &spec_source.file, &spec_prog, &[]);
        spec_base.proved = statuses(&spec_answers).into_iter().filter(|(_, (s, _))| matches!(s, Status::Proved { .. })).map(|(id, _)| id).collect();
        let fast = BaseContext::build(&spec_prog, &[], &spec_base.proved).expect("base spec is directly inductive");
        let mut session = WorkerSession::open(&fast).expect("z3 session opens");
        let chars: Vec<char> = spec_src.chars().collect();
        let site = sites(&chars, "next_s").unwrap().into_iter().find(|s| s.text.contains("if x <= 2")).expect("found < to <= mutant");
        let mutated_src = Source::of_text(Path::new("bmc_mut.dg"), site.text.clone()).unwrap();
        let mutated_prog = spec_base.program(&mutated_src).unwrap();
        match session.check_mutant(&fast, &mutated_prog, "next_s") {
            Some(FastVerdict::Killed { claim, reason }) => {
                assert_eq!(claim, "bounded");
                assert!(
                    reason.contains("in 3 steps") || reason.contains("in 4 steps"),
                    "expected multi-step BMC kill reason, got: {reason}"
                );
            }
            Some(FastVerdict::Survived) => panic!("expected mutant to be killed"),
            None => panic!("expected multi-step BMC to kill mutant without falling back"),
        }
        assert_eq!(session.solver_starts(), 1);
        assert_eq!(session.resets(), 0);
        assert_eq!(session.fast_decisions(), 1);
    }
}
