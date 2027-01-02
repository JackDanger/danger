//! Claims linked to requirements: `covers "R-C3"` on a claim, and `danger coverage --requirements`,
//! which lists each requirement of a Markdown file with the claims that cover it, their verdicts and
//! the variants that break them.
//!
//! ```text
//! invariant own_view covers "R-C6": ..;
//! invariant [v] drop_once covers "R-C16", "R-C14": ..;
//! property settles covers "R-A9" for r in 0..2: ..;
//! proc detach ensures own_sync covers "R-C16" on return { .. } { .. }
//! ```
//!
//! `covers` stands right after the claim's name, and names one or more requirement ids.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::cargo::json::Json;
use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

/// One `covers "ID"` of a claim.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Covers {
    pub claim: String,
    pub id: String,
    pub line: u32,
}

/// Takes each `covers "ID", ..` that follows a claim's name out of `tokens`. Outside a claim's head,
/// a name followed by a string is not Rust, so nothing else is taken.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Covers>)> {
    if !tokens.iter().any(|t| t.is("covers")) {
        return Ok((tokens, Vec::new()));
    }
    let literal = |t: Option<&Token>| t.is_some_and(|t| t.kind == Kind::Literal && t.text.starts_with('"'));
    let mut out: Vec<Token> = Vec::with_capacity(tokens.len());
    let mut found = Vec::new();
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        if !(t.is("covers") && t.kind != Kind::Literal && literal(tokens.get(i + 1))) {
            out.push(t.clone());
            i += 1;
            continue;
        }
        let Some(claim) = out.last().filter(|p| p.is_ident()).map(|p| p.text.clone()) else {
            return Err(Error::at(t.line, "`covers \"ID\"` stands right after the name of a claim: `invariant NAME covers \"R-1\": ..;`"));
        };
        i += 1;
        loop {
            let id = tokens[i].text.trim_matches('"').to_owned();
            if id.is_empty() || id.chars().any(char::is_whitespace) {
                return Err(Error::at(tokens[i].line, format!("`covers {}`: a requirement id is one word, such as \"R-C3\"", tokens[i].text)));
            }
            if found.iter().any(|c: &Covers| c.claim == claim && c.id == id) {
                return Err(Error::at(tokens[i].line, format!("`{claim}` covers \"{id}\" twice")));
            }
            found.push(Covers { claim: claim.clone(), id, line: tokens[i].line });
            i += 1;
            if tokens.get(i).is_some_and(|t| t.is(",")) && literal(tokens.get(i + 1)) {
                i += 1;
                continue;
            }
            break;
        }
    }
    Ok((out, found))
}

/// The requirement ids of a Markdown file, in order: the first cell of each row of a table, the first
/// word of a heading, and the first word, or the bold text, of a list item, when it is an id. An id is
/// one word of letters, digits, `-`, `_` and `.` that starts with a letter and holds a digit: `R-C3`,
/// `P3`, `REQ_12`. Backticks and `**` around it are dropped.
pub fn ids(text: &str) -> Vec<(String, usize)> {
    let mut out: Vec<(String, usize)> = Vec::new();
    let mut fenced = false;
    for (n, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.starts_with("```") {
            fenced = !fenced;
            continue;
        }
        if fenced {
            continue;
        }
        let first = if let Some(row) = line.strip_prefix('|') {
            row.split('|').next().unwrap_or("").trim()
        } else if line.starts_with('#') {
            line.trim_start_matches('#').split_whitespace().next().unwrap_or("")
        } else if let Some(item) = line.strip_prefix("- ").or_else(|| line.strip_prefix("* ")) {
            item.split_whitespace().next().unwrap_or("")
        } else {
            continue;
        };
        let word = first.trim_matches(|c| matches!(c, '*' | '`' | ':' | '.' | ','));
        let id = word.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
            && word.chars().any(|c| c.is_ascii_digit())
            && word.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'));
        if id && !out.iter().any(|(known, _)| known == word) {
            out.push((word.to_owned(), n + 1));
        }
    }
    out
}

/// What the runs of one model file say of one claim.
#[derive(Default, Clone)]
struct Said {
    file: String,
    line: Option<u64>,
    /// The best verdict of a run with no variant: `proved for every size`, `proved at the model's
    /// values`, `checked at the model's sizes`, `accepted`, or the status it had.
    verdict: Option<(u8, String)>,
    accepted: Option<String>,
    /// The variants whose `expect` line matched with this claim broken.
    caught: BTreeSet<String>,
}

fn verdict_of(claim: &Json) -> (u8, String) {
    let status = claim.get("status").text();
    let scope = claim.get("scope").text();
    if claim.get("accepted").str().is_some() && !matches!(status, "proved" | "checked") {
        return (3, "accepted".into());
    }
    match (status, scope) {
        ("proved", "every") => (6, "proved for every size".into()),
        ("proved", "model") => (5, "proved at the model's values".into()),
        ("proved", _) => (5, format!("proved ({scope})")),
        ("checked", _) => (4, "checked at the model's sizes".into()),
        ("", _) => (0, "not run".into()),
        (other, _) => (1, other.to_owned()),
    }
}

/// Reads the answers of `danger test --json` of one file into what they say of each claim.
fn read(file: &str, json: &Json, said: &mut BTreeMap<String, Said>) {
    for case in json.get("results").array() {
        let variants: Vec<String> = case.get("variants").array().iter().map(|v| v.text().to_owned()).collect();
        let matched = matches!(case.get("matched"), Json::Bool(true));
        for claim in case.get("claims").array() {
            let id = claim.get("id").text().to_owned();
            let entry = said.entry(id).or_insert_with(|| Said { file: file.to_owned(), ..Said::default() });
            if let Json::Number(n) = claim.get("line") {
                entry.line = Some(*n as u64);
            }
            if let Some(reason) = claim.get("accepted").str() {
                entry.accepted = Some(reason.to_owned());
            }
            if variants.is_empty() {
                let v = verdict_of(claim);
                if entry.verdict.as_ref().is_none_or(|(rank, _)| v.0 > *rank) {
                    entry.verdict = Some(v);
                }
            } else if matched && claim.get("status").text() == "broken" {
                entry.caught.insert(variants.join("+"));
            }
        }
    }
}

struct Options {
    requirements: PathBuf,
    files: Vec<PathBuf>,
    results: Option<PathBuf>,
    fresh: bool,
    json: bool,
    passed: Vec<String>,
}

fn options(args: &[String]) -> std::result::Result<Options, String> {
    let split = args.iter().position(|a| a == "--").unwrap_or(args.len());
    let (ours, passed) = (&args[..split], args.get(split + 1..).unwrap_or(&[]));
    let mut o = Options { requirements: PathBuf::new(), files: Vec::new(), results: None, fresh: false, json: false, passed: passed.to_vec() };
    let mut it = ours.iter();
    while let Some(arg) = it.next() {
        let mut value = |what: &str| it.next().cloned().ok_or_else(|| format!("{arg} takes {what}"));
        match arg.as_str() {
            "--requirements" => o.requirements = PathBuf::from(value("a Markdown file of requirement ids")?),
            "--results" => o.results = Some(PathBuf::from(value("a directory for the answers of `danger test --json`")?)),
            "--fresh" => o.fresh = true,
            "--json" | "--brief" => o.json = true,
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help coverage`.")),
            a => o.files.push(PathBuf::from(a)),
        }
    }
    if o.requirements.as_os_str().is_empty() || o.files.is_empty() {
        return Err("usage: danger coverage --requirements REQUIREMENTS.md FILE.dg.. [--results DIR] [--fresh] [--json] [-- TEST OPTIONS]".into());
    }
    Ok(o)
}

/// The answer of `danger test FILE --json`: kept in `results` as `STEM.test.json`, and read from there
/// again unless `fresh`.
fn tested(file: &Path, o: &Options) -> std::result::Result<Json, String> {
    let kept = o.results.as_ref().map(|dir| dir.join(format!("{}.test.json", file.file_stem().unwrap_or_default().to_string_lossy())));
    if let Some(kept) = kept.as_ref().filter(|k| !o.fresh && k.exists()) {
        let text = std::fs::read_to_string(kept).map_err(|e| format!("cannot read {}: {e}", kept.display()))?;
        return Json::parse(&text).map_err(|e| format!("{}: {e}", kept.display()));
    }
    let exe = std::env::current_exe().map_err(|e| format!("cannot find this danger: {e}"))?;
    let out = Command::new(exe).arg("test").arg(file).arg("--json").args(&o.passed).output().map_err(|e| format!("cannot run danger test: {e}"))?;
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let json = Json::parse(&text).map_err(|e| format!("danger test {} gave no answer ({e}): {}", file.display(), String::from_utf8_lossy(&out.stderr).trim()))?;
    if let Some(error) = json.get("error").str() {
        return Err(format!("danger test {}: {error}", file.display()));
    }
    if let Some(kept) = kept {
        if let Some(dir) = kept.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
        }
        std::fs::write(&kept, &text).map_err(|e| format!("cannot write {}: {e}", kept.display()))?;
    }
    Ok(json)
}

fn quoted(s: &str) -> String {
    crate::cli::quoted(s)
}

/// `danger coverage --requirements FILE.md MODEL.dg ..`.
pub(crate) fn run(args: &[String]) -> std::result::Result<ExitCode, String> {
    let o = options(args)?;
    let text = std::fs::read_to_string(&o.requirements).map_err(|e| format!("cannot read {}: {e}", o.requirements.display()))?;
    let wanted = ids(&text);
    if wanted.is_empty() {
        return Err(format!("{} names no requirement id: put each in the first cell of a table row, a heading or a list item", o.requirements.display()));
    }
    // Each claim that covers a requirement, and what its file's runs say of it.
    let mut covering: BTreeMap<String, Vec<(String, Said)>> = BTreeMap::new();
    let mut problems: Vec<String> = Vec::new();
    for file in &o.files {
        let program = crate::gates::load(file)?;
        if program.requirements.is_empty() {
            problems.push(format!("{}: no claim says `covers`", file.display()));
            continue;
        }
        let shown = file.display().to_string();
        let mut said = BTreeMap::new();
        read(&shown, &tested(file, &o)?, &mut said);
        for c in &program.requirements {
            let known = said.iter().find(|(id, _)| **id == c.claim || id.ends_with(&format!(".{}", c.claim))).map(|(id, s)| (id.clone(), s.clone()));
            let (id, s) = known.unwrap_or_else(|| (c.claim.clone(), Said { file: shown.clone(), line: Some(u64::from(c.line)), ..Said::default() }));
            covering.entry(c.id.clone()).or_default().push((id, s));
        }
    }
    let known: BTreeSet<&str> = wanted.iter().map(|(id, _)| id.as_str()).collect();
    let mut unknown: Vec<String> = covering.keys().filter(|id| !known.contains(id.as_str())).cloned().collect();
    unknown.sort();
    for id in &unknown {
        problems.push(format!("`covers \"{id}\"`: {} has no requirement `{id}`", o.requirements.display()));
    }
    let mut rows = Vec::new();
    let mut markdown = String::from("| Requirement | Claim | Verdict | Caught by |\n|---|---|---|---|\n");
    let (mut uncovered, mut untested) = (Vec::new(), Vec::new());
    for (id, line) in &wanted {
        let claims = covering.get(id).cloned().unwrap_or_default();
        let problem = if claims.is_empty() {
            uncovered.push(id.clone());
            Some("no claim covers it".to_owned())
        } else if claims.iter().all(|(_, s)| s.caught.is_empty()) {
            untested.push(id.clone());
            Some("no claim that covers it has a variant that breaks it".to_owned())
        } else {
            None
        };
        if claims.is_empty() {
            markdown.push_str(&format!("| {id} | none | | |\n"));
        }
        let mut json_claims = Vec::new();
        for (claim, s) in &claims {
            let verdict = s.verdict.as_ref().map_or("not run".to_owned(), |(_, v)| v.clone());
            let caught: Vec<&String> = s.caught.iter().collect();
            let at = s.line.map_or(s.file.clone(), |l| format!("{}:{l}", s.file));
            markdown.push_str(&format!(
                "| {id} | `{claim}` ({at}) | {verdict} | {} |\n",
                if caught.is_empty() { "none".to_owned() } else { caught.iter().map(|v| format!("`{v}`")).collect::<Vec<_>>().join(", ") }
            ));
            json_claims.push(format!(
                r#"{{"claim":{},"file":{},"line":{},"verdict":{},"accepted":{},"caught":[{}]}}"#,
                quoted(claim),
                quoted(&s.file),
                s.line.map_or("null".to_owned(), |l| l.to_string()),
                quoted(&verdict),
                s.accepted.as_deref().map_or("null".to_owned(), quoted),
                caught.iter().map(|v| quoted(v)).collect::<Vec<_>>().join(",")
            ));
        }
        rows.push(format!(
            r#"{{"id":{},"line":{line},"claims":[{}],"ok":{},"problem":{}}}"#,
            quoted(id),
            json_claims.join(","),
            problem.is_none(),
            problem.as_deref().map_or("null".to_owned(), quoted)
        ));
    }
    let failed = !uncovered.is_empty() || !untested.is_empty() || !problems.is_empty();
    let code = u8::from(failed);
    if o.json {
        let list = |v: &[String]| v.iter().map(|s| quoted(s)).collect::<Vec<_>>().join(",");
        // `problems` holds every reason for the exit code, so that `--brief` lists each.
        let mut problems = problems.clone();
        problems.extend(uncovered.iter().map(|id| format!("requirement {id}: no claim covers it")));
        problems.extend(untested.iter().map(|id| format!("requirement {id}: no claim that covers it has a variant that breaks it")));
        println!(
            r#"{{"version":1,"command":"coverage","requirements":{},"inputs":[{}],"exit_code":{code},"outcome":{},"uncovered":[{}],"untested":[{}],"unknown":[{}],"problems":[{}],"rows":[{}]}}"#,
            quoted(&o.requirements.display().to_string()),
            o.files.iter().map(|f| quoted(&f.display().to_string())).collect::<Vec<_>>().join(","),
            quoted(if failed { "fail" } else { "pass" }),
            list(&uncovered),
            list(&untested),
            list(&unknown),
            list(&problems),
            rows.join(",")
        );
    } else {
        print!("{markdown}");
        for p in &problems {
            println!("\nerror: {p}");
        }
        if !uncovered.is_empty() {
            println!("\nNo claim covers: {}", uncovered.join(", "));
        }
        if !untested.is_empty() {
            println!("\nNo variant breaks a claim that covers: {}. Add a `variant` with the bug, and `expect [VARIANT] => violates CLAIM;`.", untested.join(", "));
        }
        println!("\n{} of {} requirements have a claim that a variant breaks.", wanted.len() - uncovered.len() - untested.len(), wanted.len());
    }
    Ok(ExitCode::from(code))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn covers_follows_a_claims_name_and_is_taken_out() {
        let tokens = crate::lexer::lex("invariant [v] a covers \"R-1\", \"P3\": x == 1;\nproperty b covers \"R-2\" for i in 0..2: eventually x == 2;").unwrap();
        let (out, found) = expand(tokens).unwrap();
        assert_eq!(crate::lexer::render(&out), "invariant [ v ] a : x == 1 ; property b for i in 0 .. 2 : eventually x == 2 ;");
        let pairs: Vec<(&str, &str)> = found.iter().map(|c| (c.claim.as_str(), c.id.as_str())).collect();
        assert_eq!(pairs, [("a", "R-1"), ("a", "P3"), ("b", "R-2")]);
        assert!(expand(crate::lexer::lex("invariant a covers \"R 1\": true;").unwrap()).is_err());
        assert!(expand(crate::lexer::lex("invariant a covers \"R1\", \"R1\": true;").unwrap()).is_err());
    }

    #[test]
    fn requirement_ids_come_from_tables_headings_and_lists() {
        let text = "# Requirements\n\n| ID | What |\n|---|---|\n| R-C1 | durable |\n| **R-C2** | atomic |\n\n### P3: cheap reads\n\n- `REQ_4` a list item\n- not an id\n\n```\n| R-X9 | in a fence |\n```\n";
        let got: Vec<String> = ids(text).into_iter().map(|(id, _)| id).collect();
        assert_eq!(got, ["R-C1", "R-C2", "P3", "REQ_4"]);
    }
}
