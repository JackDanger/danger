//! `cover` goals and `coverage` matrices: which states the models of a program reach, by kind of
//! model, and `danger coverage`, which fails when a cell that must be reached is not.
//!
//! ```text
//! cover run[p in 1..23]: bit(w[XL + 11], 32 + p);      // goals run[1] .. run[22]
//! cover flt[p in 1..23]: bit(w[XL + 29], 32 + p);
//!
//! coverage faults for p in 1..23 {
//!     column "0 faults": run[p] when FAULTS == 0;
//!     column "1 fault": flt[p] when FAULTS >= 1;
//!     names "insert", "cover (merge)", "sync";
//!     optional p in [9, 10, 11] because "not in the first release";
//!     optional "0 faults" p in [7, 8] because "only after a session loss";
//! }
//! ```
//!
//! A check reports each goal it reached (`COVERED: run[3]`). A cell `(p, column)` is filled by each
//! model whose values make the column's `when` true and whose check reached the goal `run[p]`. A
//! goal is a reachability claim: one state is enough, so a check that stopped early, or broke a
//! claim, still shows what it reached.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::ast::Program;
use crate::cargo::json::Json;
use crate::diag::{Error, Result};
use crate::lexer::{Kind, Token};

#[derive(Debug, Clone)]
pub struct Matrix {
    pub name: String,
    pub var: String,
    pub rows: Vec<u64>,
    pub names: Vec<String>,
    pub columns: Vec<Column>,
    pub optional: Vec<Optional>,
    pub line: u32,
}

#[derive(Debug, Clone)]
pub struct Column {
    pub label: String,
    /// The goal family: the cell of row `k` is goal `GOAL[k]`.
    pub goal: String,
    /// `when PARAM OP N && ..`: the models whose evidence fills this column.
    pub when: Vec<(String, String, u64)>,
}

#[derive(Debug, Clone)]
pub struct Optional {
    /// The column, or every column.
    pub column: Option<String>,
    pub rows: Vec<u64>,
    pub reason: Option<String>,
}

impl Matrix {
    fn required(&self, row: u64, column: &str) -> std::result::Result<(), Option<&str>> {
        match self.optional.iter().find(|o| o.rows.contains(&row) && o.column.as_deref().is_none_or(|c| c == column)) {
            Some(o) => Err(o.reason.as_deref()),
            None => Ok(()),
        }
    }

    fn label(&self, row: u64) -> &str {
        self.rows.iter().position(|r| *r == row).and_then(|k| self.names.get(k)).map_or("", String::as_str)
    }
}

/// The integers of `A..B`, `A..=B` or `[A, B, ..]`, all literals.
pub fn range(tokens: &[Token]) -> Option<Vec<u64>> {
    let int = |t: &Token| if t.kind == Kind::Literal { crate::lint::int_value(&t.text) } else { None };
    match tokens {
        [a, dots, b] if dots.is("..") || dots.is("..=") => {
            let a = int(a)?;
            let b = int(b)?.checked_add(u64::from(dots.is("..=")))?;
            (a < b && b - a <= 4096).then(|| (a..b).collect())
        }
        [open, inner @ .., close] if open.is("[") && close.is("]") => {
            let items: Option<Vec<u64>> = inner.split(|t| t.is(",")).filter(|p| !p.is_empty()).map(|p| if let [t] = p { int(t) } else { None }).collect();
            items.filter(|v| !v.is_empty())
        }
        _ => None,
    }
}

fn string(t: Option<&Token>) -> Option<String> {
    let t = t?;
    (t.kind == Kind::Literal && t.text.starts_with('"')).then(|| t.text.trim_matches('"').replace("\\\"", "\""))
}

/// Takes each top-level `coverage NAME for VAR in RANGE { .. }` out of `tokens`.
pub fn expand(tokens: Vec<Token>) -> Result<(Vec<Token>, Vec<Matrix>)> {
    if !tokens.iter().any(|t| t.is("coverage")) {
        return Ok((tokens, Vec::new()));
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut found = Vec::new();
    let mut depth = 0i32;
    let mut i = 0;
    while i < tokens.len() {
        let t = &tokens[i];
        let starts = depth == 0 && t.is("coverage") && tokens.get(i + 1).is_some_and(Token::is_ident) && tokens.get(i + 2).is_some_and(|n| n.is("for"));
        if !starts {
            match t.text.as_str() {
                "{" | "(" | "[" if t.kind == Kind::Punct => depth += 1,
                "}" | ")" | "]" if t.kind == Kind::Punct => depth -= 1,
                _ => {}
            }
            out.push(t.clone());
            i += 1;
            continue;
        }
        let (matrix, next) = parse(&tokens, i)?;
        if found.iter().any(|m: &Matrix| m.name == matrix.name) {
            return Err(Error::at(matrix.line, format!("a second `coverage {}`", matrix.name)));
        }
        found.push(matrix);
        i = next;
    }
    Ok((out, found))
}

fn parse(tokens: &[Token], at: usize) -> Result<(Matrix, usize)> {
    let line = tokens[at].line;
    let name = tokens[at + 1].text.clone();
    let usage = |what: &str| Error::at(line, format!("`coverage {name}`: {what}. See `danger help coverage`."));
    let var = tokens.get(at + 3).filter(|t| t.is_ident()).ok_or_else(|| usage("write `for p in A..B`"))?.text.clone();
    if !tokens.get(at + 4).is_some_and(|t| t.is("in")) {
        return Err(usage("write `for p in A..B`"));
    }
    let open = (at + 5..tokens.len()).find(|&j| tokens[j].is("{")).ok_or_else(|| usage("its body `{ .. }` is missing"))?;
    let rows = range(&tokens[at + 5..open]).ok_or_else(|| usage("its rows are a range or a list of integer literals"))?;
    let mut matrix = Matrix { name: name.clone(), var: var.clone(), rows, names: Vec::new(), columns: Vec::new(), optional: Vec::new(), line };
    let mut j = open + 1;
    loop {
        let Some(t) = tokens.get(j) else { return Err(usage("its body is not closed")) };
        if t.is("}") {
            break;
        }
        let end = (j..tokens.len()).find(|&k| tokens[k].is(";")).ok_or_else(|| usage("each line ends with `;`"))?;
        let part = &tokens[j..end];
        let here = |what: &str| Error::at(part[0].line, format!("`coverage {name}`: {what}"));
        match part[0].text.as_str() {
            "column" => {
                // column "LABEL": GOAL[var] [when P OP N && ..]
                let label = string(part.get(1)).ok_or_else(|| here("write `column \"LABEL\": GOAL[p] when PARAM == N;`"))?;
                let goal = match part.get(2..7) {
                    Some([colon, goal, l, v, r]) if colon.is(":") && goal.is_ident() && l.is("[") && v.text == var && r.is("]") => goal.text.clone(),
                    _ => return Err(here(&format!("a column names one goal family, as `GOAL[{var}]`"))),
                };
                let mut when = Vec::new();
                if part.len() > 7 {
                    if !part[7].is("when") {
                        return Err(here("after the goal comes `when PARAM OP N`"));
                    }
                    for cond in part[8..].split(|t| t.is("&&")) {
                        match cond {
                            [p, op, n] if p.is_ident() && matches!(op.text.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") => {
                                let n = crate::lint::int_value(&n.text).ok_or_else(|| here("a `when` compares a param with an integer literal"))?;
                                when.push((p.text.clone(), op.text.clone(), n));
                            }
                            _ => return Err(here("a `when` is `PARAM OP N`, joined by `&&`")),
                        }
                    }
                }
                if matrix.columns.iter().any(|c| c.label == label) {
                    return Err(here(&format!("a second column \"{label}\"")));
                }
                matrix.columns.push(Column { label, goal, when });
            }
            "names" => {
                matrix.names = part[1..]
                    .split(|t| t.is(","))
                    .filter(|p| !p.is_empty())
                    .map(|p| if let [t] = p { string(Some(t)) } else { None })
                    .collect::<Option<_>>()
                    .ok_or_else(|| here("`names` lists strings"))?;
                if matrix.names.len() > matrix.rows.len() {
                    return Err(here("more names than rows"));
                }
            }
            "optional" => {
                // optional ["COLUMN"] var in LIST [because "REASON"]
                let mut k = 1;
                let column = string(part.get(1));
                if column.is_some() {
                    k += 1;
                }
                if !(part.get(k).is_some_and(|t| t.text == var) && part.get(k + 1).is_some_and(|t| t.is("in"))) {
                    return Err(here(&format!("write `optional [\"COLUMN\"] {var} in [..] [because \"REASON\"];`")));
                }
                let stop = part.iter().position(|t| t.is("because")).unwrap_or(part.len());
                let rows = range(&part[k + 2..stop]).ok_or_else(|| here("an `optional` takes a range or a list of integer literals"))?;
                let reason = if stop < part.len() { Some(string(part.get(stop + 1)).ok_or_else(|| here("`because` takes a string"))?) } else { None };
                matrix.optional.push(Optional { column, rows, reason });
            }
            other => return Err(here(&format!("`{other}` is not a line of a coverage: write `column`, `names` or `optional`"))),
        }
        j = end + 1;
    }
    if matrix.columns.is_empty() {
        return Err(usage("it has no `column`"));
    }
    for o in &matrix.optional {
        if let Some(c) = o.column.as_ref().filter(|c| !matrix.columns.iter().any(|m| &&m.label == c)) {
            return Err(usage(&format!("`optional \"{c}\"` names no column")));
        }
    }
    Ok((matrix, j + 1))
}

/// One check: the file and model it ran, and the goals it reached, or why there is no answer.
struct Evidence {
    file: PathBuf,
    model: Option<String>,
    variants: Vec<String>,
    covered: std::result::Result<BTreeSet<String>, String>,
    code: i32,
}

/// The values of a model's params: the `model NAME { .. }` block's, then each param's own.
fn values(program: &Program, model: Option<&str>) -> BTreeMap<String, Option<u64>> {
    let int = |tokens: &[Token]| if let [t] = tokens { crate::lint::int_value(&t.text) } else { None };
    let mut out: BTreeMap<String, Option<u64>> = program.params.iter().map(|p| (p.name.clone(), int(&p.value))).collect();
    if let Some(block) = program.models.iter().find(|m| m.name.as_deref() == model) {
        for (name, value) in &block.values {
            out.insert(name.clone(), int(value));
        }
    }
    out
}

fn holds(when: &[(String, String, u64)], values: &BTreeMap<String, Option<u64>>) -> std::result::Result<bool, String> {
    when.iter().try_fold(true, |all, (p, op, n)| {
        let v = values.get(p).ok_or_else(|| format!("`when {p} ..` names no param"))?.ok_or_else(|| format!("param `{p}` is not an integer literal"))?;
        Ok(all
            && match op.as_str() {
                "==" => v == *n,
                "!=" => v != *n,
                "<" => v < *n,
                "<=" => v <= *n,
                ">" => v > *n,
                _ => v >= *n,
            })
    })
}

/// The input, model and variants of a check, what it covered, and its exit code.
type Checked = (Option<String>, Option<String>, Vec<String>, BTreeSet<String>, i32);

fn read_result(path: &Path, text: &str) -> std::result::Result<Checked, String> {
    let json = Json::parse(text.trim()).map_err(|e| format!("{}: not the JSON of `danger check --json`: {e}", path.display()))?;
    if json.get("command").str() != Some("check") {
        return Err(format!("{}: not the JSON of `danger check --json`", path.display()));
    }
    let code = crate::verdict::number(json.get("exit_code")).map_or(-1, |c| c as i32);
    Ok((json.get("input").str().map(str::to_owned), json.get("model").str().map(str::to_owned), json.get("variants").strings(), json.get("covered").strings().into_iter().collect(), code))
}

/// Where a job's answer is kept: `STEM@MODEL[+VARIANT..].json`.
fn result_name(file: &Path, model: Option<&str>, variants: &[String]) -> String {
    let stem = file.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
    format!("{stem}@{}{}.json", model.unwrap_or("default"), variants.iter().map(|v| format!("+{v}")).collect::<String>())
}

/// `danger coverage FILE.dg [--coverage NAME] (--jobs JOBS [--results DIR] | --results DIR) [--spec S] [--fresh] [--json] [-- CHECK ARGS]`
pub(crate) fn run(options: &[std::ffi::OsString]) -> std::result::Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let split = args.iter().position(|a| a == "--").unwrap_or(args.len());
    let (ours, passed) = (&args[..split], args.get(split + 1..).unwrap_or(&[]));
    let (mut file, mut which, mut jobs, mut results, mut spec) = (None, None, None, None, None);
    let (mut fresh, mut json) = (false, false);
    let mut variants: Vec<String> = Vec::new();
    let mut it = ours.iter();
    while let Some(arg) = it.next() {
        let mut value = |what: &str| it.next().cloned().ok_or_else(|| format!("{arg} takes {what}"));
        match arg.as_str() {
            "--coverage" => which = Some(value("the name of a `coverage`")?),
            "--jobs" => jobs = Some(PathBuf::from(value("a file of `[FILE] MODEL` lines")?)),
            "--results" => results = Some(PathBuf::from(value("a directory of `danger check --json` answers")?)),
            "--spec" => spec = Some(value("a spec")?),
            "--variant" => variants.push(value("a variant")?),
            "--fresh" => fresh = true,
            "--json" | "--brief" => json = true,
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help coverage`.")),
            a => {
                if file.replace(PathBuf::from(a)).is_some() {
                    return Err("danger coverage takes one .dg file".into());
                }
            }
        }
    }
    let usage = "usage: danger coverage FILE.dg (--jobs JOBS [--results DIR] | --results DIR) [--coverage NAME] [--spec S] [--variant V] [--fresh] [--json] [-- CHECK OPTIONS]";
    let file = file.ok_or(usage)?;
    if jobs.is_none() && results.is_none() {
        return Err(usage.into());
    }
    let program = crate::gates::load(&file)?;
    let matrix = match which.as_deref() {
        Some(name) => program.coverages.iter().find(|m| m.name == name).ok_or_else(|| format!("{} has no `coverage {name}`", file.display()))?,
        None => match program.coverages.as_slice() {
            [one] => one,
            [] => return Err(format!("{} declares no `coverage NAME for p in A..B {{ .. }}`. See `danger help coverage`.", file.display())),
            _ => return Err("this file declares several coverages: pick one with --coverage NAME".into()),
        },
    };
    // Every goal a column names must be declared, so that a typo is no empty column.
    let goals: BTreeSet<&str> = program.covers.iter().chain(program.specs.iter().flat_map(|s| &s.covers)).map(|g| g.name.as_str()).collect();
    for c in &matrix.columns {
        for row in &matrix.rows {
            let goal = format!("{}[{row}]", c.goal);
            if !goals.contains(goal.as_str()) {
                return Err(format!("column \"{}\" of `coverage {}` needs the goal `{goal}`, which no `cover` declares", c.label, matrix.name));
            }
        }
    }

    let mut evidence: Vec<Evidence> = Vec::new();
    if let Some(jobs) = &jobs {
        let text = std::fs::read_to_string(jobs).map_err(|e| format!("cannot read {}: {e}", jobs.display()))?;
        let base = jobs.parent().unwrap_or(Path::new("."));
        if let Some(dir) = &results {
            std::fs::create_dir_all(dir).map_err(|e| format!("cannot make {}: {e}", dir.display()))?;
        }
        let mut specs: Vec<(PathBuf, Option<String>)> = Vec::new();
        for (n, line) in text.lines().enumerate() {
            let line = line.split('#').next().unwrap_or("").trim();
            let words: Vec<&str> = line.split_whitespace().collect();
            let (job_file, model) = match words.as_slice() {
                [] => continue,
                [model] => (file.clone(), *model),
                [f, model] => (base.join(f), *model),
                _ => return Err(format!("{}:{}: a job is `[FILE] MODEL`", jobs.display(), n + 1)),
            };
            specs.push((job_file, (model != "default").then(|| model.to_owned())));
        }
        let exe = std::env::current_exe().map_err(|e| format!("cannot find this danger: {e}"))?;
        let workers = std::thread::available_parallelism().map_or(1, usize::from).min(4).min(specs.len().max(1));
        let next = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<std::sync::Mutex<Option<std::result::Result<Evidence, String>>>> = (0..specs.len()).map(|_| std::sync::Mutex::new(None)).collect();
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| loop {
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= specs.len() {
                        break;
                    }
                    let (job_file, model) = &specs[idx];
                    let saved = results.as_ref().map(|d| d.join(result_name(job_file, model.as_deref(), &variants)));
                    let kept = saved.as_ref().filter(|p| !fresh && p.exists()).and_then(|p| std::fs::read_to_string(p).ok());
                    let outcome = (|| -> std::result::Result<Evidence, String> {
                        let (text, from_cache) = match kept {
                            Some(text) => (text, true),
                            None => {
                                let mut cmd = vec!["check".to_owned(), job_file.display().to_string(), "--json".into()];
                                if let Some(m) = model {
                                    cmd.extend(["--model".into(), m.clone()]);
                                }
                                if let Some(s) = &spec {
                                    cmd.extend(["--spec".into(), s.clone()]);
                                }
                                for v in &variants {
                                    cmd.extend(["--variant".into(), v.clone()]);
                                }
                                if !passed.is_empty() {
                                    cmd.push("--".into());
                                    cmd.extend(passed.iter().cloned());
                                }
                                if !json {
                                    eprintln!("coverage: danger {}", cmd.join(" "));
                                }
                                let output = Command::new(&exe).args(&cmd).output().map_err(|e| format!("cannot run danger check: {e}"))?;
                                (String::from_utf8_lossy(&output.stdout).into_owned(), false)
                            }
                        };
                        let path = saved.clone().unwrap_or_else(|| job_file.clone());
                        let (covered, code) = match read_result(&path, &text) {
                            Ok((_, _, _, covered, code)) => {
                                if !from_cache {
                                    if let Some(p) = &saved {
                                        std::fs::write(p, &text).map_err(|e| format!("cannot write {}: {e}", p.display()))?;
                                    }
                                }
                                (Ok(covered), code)
                            }
                            Err(e) => (Err(e), -1),
                        };
                        Ok(Evidence { file: job_file.clone(), model: model.clone(), variants: variants.clone(), covered, code })
                    })();
                    *slots[idx].lock().unwrap() = Some(outcome);
                });
            }
        });
        for slot in slots {
            evidence.push(slot.into_inner().unwrap().unwrap()?);
        }
    } else if let Some(dir) = &results {
        let mut paths: Vec<PathBuf> = std::fs::read_dir(dir)
            .map_err(|e| format!("cannot read {}: {e}", dir.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "json"))
            .collect();
        paths.sort();
        for path in paths {
            let text = std::fs::read_to_string(&path).map_err(|e| format!("cannot read {}: {e}", path.display()))?;
            let (input, model, variants, covered, code) = read_result(&path, &text)?;
            let job_file = input.map(PathBuf::from).filter(|p| p.exists()).unwrap_or_else(|| file.clone());
            evidence.push(Evidence { file: job_file, model, variants, covered: Ok(covered), code });
        }
    }

    // Each cell: the models that filled it.
    let mut cells: BTreeMap<(u64, usize), BTreeSet<String>> = BTreeMap::new();
    let mut programs: BTreeMap<PathBuf, Program> = BTreeMap::new();
    let mut problems: Vec<String> = Vec::new();
    for e in &evidence {
        let model = format!("{}{}", e.model.as_deref().unwrap_or("default"), e.variants.iter().map(|v| format!("+{v}")).collect::<String>());
        let tag = if e.file == file { model } else { format!("{}:{model}", e.file.file_name().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default()) };
        let covered = match &e.covered {
            Ok(c) => c,
            Err(why) => {
                problems.push(format!("{tag}: {why}"));
                continue;
            }
        };
        if e.code >= 3 {
            problems.push(format!("{tag}: the check exited {} and reached nothing", e.code));
            continue;
        }
        if !programs.contains_key(&e.file) {
            programs.insert(e.file.clone(), crate::gates::load(&e.file)?);
        }
        let values = values(&programs[&e.file], e.model.as_deref());
        for (k, c) in matrix.columns.iter().enumerate() {
            if !holds(&c.when, &values).map_err(|why| format!("{tag}: {why}"))? {
                continue;
            }
            for row in &matrix.rows {
                if covered.contains(&format!("{}[{row}]", c.goal)) {
                    cells.entry((*row, k)).or_default().insert(tag.clone());
                }
            }
        }
    }

    let mut empty: Vec<String> = Vec::new();
    let mut table = format!("| {} | name | {} |\n|---:|---|{}\n", matrix.var, matrix.columns.iter().map(|c| c.label.as_str()).collect::<Vec<_>>().join(" | "), "---|".repeat(matrix.columns.len()));
    let mut rows_json = Vec::new();
    let q = crate::cli::quoted;
    for row in &matrix.rows {
        let mut line = format!("| {row} | {} |", matrix.label(*row));
        let mut cols_json = Vec::new();
        for (k, c) in matrix.columns.iter().enumerate() {
            let by: Vec<String> = cells.get(&(*row, k)).map(|s| s.iter().cloned().collect()).unwrap_or_default();
            let required = matrix.required(*row, &c.label);
            let shown = if !by.is_empty() {
                by.join(", ")
            } else if let Err(reason) = required {
                format!("n/a{}", reason.map(|r| format!(" ({r})")).unwrap_or_default())
            } else {
                empty.push(format!("{row} {} ({})", matrix.label(*row), c.label).replace("  (", " ("));
                "**EMPTY**".into()
            };
            line.push_str(&format!(" {shown} |"));
            cols_json.push(format!("{{\"column\":{},\"required\":{},\"models\":[{}]}}", q(&c.label), required.is_ok(), by.iter().map(|m| q(m)).collect::<Vec<_>>().join(",")));
        }
        table.push_str(&line);
        table.push('\n');
        rows_json.push(format!("{{\"row\":{row},\"name\":{},\"cells\":[{}]}}", q(matrix.label(*row)), cols_json.join(",")));
    }
    let code = u8::from(!empty.is_empty() || !problems.is_empty());
    if json {
        println!(
            "{{\"version\":1,\"command\":\"coverage\",\"input\":{},\"coverage\":{},\"exit_code\":{code},\"checks\":{},\"empty\":[{}],\"problems\":[{}],\"rows\":[{}]}}",
            q(&file.display().to_string()),
            q(&matrix.name),
            evidence.len(),
            empty.iter().map(|e| q(e)).collect::<Vec<_>>().join(","),
            problems.iter().map(|e| q(e)).collect::<Vec<_>>().join(","),
            rows_json.join(",")
        );
    } else {
        print!("{table}");
        if !problems.is_empty() {
            println!("\nNo evidence from: {}", problems.join("; "));
        }
        if empty.is_empty() && problems.is_empty() {
            println!("\nCOVERAGE PASS: every required cell of `{}` is filled, by {} checks.", matrix.name, evidence.len());
        } else if !empty.is_empty() {
            println!("\nCOVERAGE FAIL: empty required cells: {}", empty.join("; "));
        } else {
            println!("\nCOVERAGE FAIL: a check gave no evidence");
        }
    }
    Ok(ExitCode::from(code))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tokens(s: &str) -> Vec<Token> {
        crate::lexer::lex(s).unwrap()
    }

    #[test]
    fn a_coverage_reads_its_columns_and_optional_cells() {
        let (rest, found) = expand(tokens(
            "const A: u64 = 1;\ncoverage f for p in 1..4 {\n column \"0\": run[p] when FAULTS == 0;\n column \"1\": flt[p] when FAULTS >= 1 && N < 3;\n names \"a\", \"b\";\n optional \"0\" p in [2] because \"later\";\n}\nconst B: u64 = 2;",
        ))
        .unwrap();
        assert_eq!(crate::lexer::render(&rest).matches("const").count(), 2);
        let m = &found[0];
        assert_eq!(m.rows, [1, 2, 3]);
        assert_eq!(m.columns[1].when, [("FAULTS".to_string(), ">=".to_string(), 1), ("N".to_string(), "<".to_string(), 3)]);
        assert_eq!(m.required(2, "0"), Err(Some("later")));
        assert_eq!(m.required(2, "1"), Ok(()));
        assert_eq!(m.label(2), "b");
        assert_eq!(m.label(3), "");
    }

    #[test]
    fn a_column_that_names_no_goal_family_is_refused() {
        assert!(expand(tokens("coverage f for p in 1..3 { column \"0\": run when FAULTS == 0; }")).is_err());
        assert!(expand(tokens("coverage f for p in 1..3 { optional \"9\" p in [1]; column \"0\": run[p]; }")).is_err());
    }
}
