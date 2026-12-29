//! `danger check|prove|test .. --verdict`: one verdict per run, with an exit code of its own, read
//! from the command's JSON rather than from text that a model's output could imitate.
//!
//! | Verdict | Exit |
//! |---|---|
//! | `pass` | 0 |
//! | `violated` | 1 |
//! | `incomplete`: a search or proof stopped before it settled every claim | 2 |
//! | `refused` | 3 |
//! | `invalid` | 4 |
//! | `gave_up`: z3 answered `unknown` | 5 |
//! | `work_limit`: a proof spent its work limit | 6 |
//!
//! Without `--verdict` the codes stay as they are, where 2 covers the last three kinds of undecided.

use std::process::ExitCode;

use crate::cargo::json::Json;

pub(crate) const GAVE_UP: u8 = 5;
pub(crate) const WORK_LIMIT: u8 = 6;

/// Whether `args` ask for a verdict: `--verdict` before any `--`.
pub(crate) fn asked(args: &[String]) -> bool {
    matches!(args.first().map(String::as_str), Some("check" | "prove" | "test")) && args.iter().take_while(|a| *a != "--").any(|a| a == "--verdict")
}

pub(crate) fn number(json: &Json) -> Option<i64> {
    match json {
        Json::Number(n) => Some(*n as i64),
        _ => None,
    }
}

/// What danger itself said of the claims it could not settle: the message, and the reason of each
/// claim that is neither settled nor broken. The output of the program (`stdout`, `stderr`, traces)
/// is never read.
fn reasons(json: &Json, out: &mut Vec<String>) {
    out.extend(json.get("message").str().map(str::to_owned));
    out.extend(json.get("error").str().map(str::to_owned));
    for key in ["claims", "open", "unproved", "results", "models", "cases"] {
        for item in json.get(key).array() {
            match item {
                Json::Str(text) => out.push(text.clone()),
                Json::Object(_) => {
                    if !matches!(item.get("outcome").str(), Some("broken" | "settled")) {
                        out.extend(item.get("reason").str().map(str::to_owned));
                        out.extend(item.get("why").str().map(str::to_owned));
                    }
                    reasons(item, out);
                }
                _ => {}
            }
        }
    }
}

/// The verdict of one answer, and its exit code.
pub(crate) fn of(json: &Json, code: i32) -> (&'static str, u8) {
    let code = number(json.get("exit_code")).map_or(code, |c| c as i32);
    match code {
        0 => return ("pass", 0),
        1 => return ("violated", 1),
        4 => return ("invalid", 4),
        _ => {}
    }
    let mut said = Vec::new();
    reasons(json, &mut said);
    if said.iter().any(|r| r.contains("work limit") || r.contains("spent its work")) {
        return ("work_limit", WORK_LIMIT);
    }
    if said.iter().any(|r| r.contains("gave up") || r.contains("answered unknown") || r.contains("z3 could not decide")) {
        return ("gave_up", GAVE_UP);
    }
    match code {
        3 => ("refused", 3),
        2 => ("incomplete", 2),
        _ => ("invalid", 4),
    }
}

/// Runs the command with `--json` in place of `--verdict`, and prints one object: the verdict, its
/// exit code, and the command's own outcome and open claims.
pub(crate) fn run(args: Vec<String>) -> Result<ExitCode, String> {
    let mut cut: Vec<String> = Vec::new();
    let mut before = true;
    for a in args {
        if a == "--" {
            before = false;
        }
        if before && a == "--verdict" {
            continue;
        }
        cut.push(a);
    }
    let run = crate::gates::run_json(&cut)?;
    let (verdict, code) = of(&run.json, run.code);
    let q = crate::cli::quoted;
    let open: Vec<String> = run
        .json
        .get("claims")
        .array()
        .iter()
        .filter(|c| !matches!(c.get("outcome").str(), Some("settled")))
        .filter_map(|c| c.get("id").str().map(|id| format!("{{\"id\":{},\"outcome\":{}}}", q(id), q(c.get("outcome").str().unwrap_or("open")))))
        .collect();
    let unproved: Vec<String> = run.json.get("unproved").strings().iter().map(|s| q(s)).collect();
    println!(
        "{{\"version\":1,\"verdict\":{},\"exit_code\":{code},\"command\":{},\"danger_exit_code\":{},\"claims\":[{}],\"unproved\":[{}]}}",
        q(verdict),
        q(run.json.get("command").str().unwrap_or("")),
        number(run.json.get("exit_code")).unwrap_or(run.code as i64),
        open.join(","),
        unproved.join(",")
    );
    Ok(ExitCode::from(code))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(text: &str, code: i32) -> &'static str {
        of(&Json::parse(text).unwrap(), code).0
    }

    #[test]
    fn each_kind_of_undecided_has_its_own_verdict() {
        assert_eq!(verdict(r#"{"exit_code":0}"#, 0), "pass");
        assert_eq!(verdict(r#"{"exit_code":1}"#, 1), "violated");
        assert_eq!(verdict(r#"{"exit_code":3,"message":"cannot prove: the search for helper facts spent its work limit"}"#, 3), "work_limit");
        assert_eq!(verdict(r#"{"exit_code":2,"claims":[{"id":"a","outcome":"open","reason":"z3 spent its work limit on it"}]}"#, 2), "work_limit");
        assert_eq!(verdict(r#"{"exit_code":2,"claims":[{"id":"a","outcome":"open","reason":"`panic` is not proved: z3 gave up on it across 1 step"}]}"#, 2), "gave_up");
        assert_eq!(verdict(r#"{"exit_code":2,"claims":[{"id":"a","outcome":"open","reason":"the search stopped at 10 states"}]}"#, 2), "incomplete");
        assert_eq!(verdict(r#"{"exit_code":3,"message":"cannot follow a raw pointer"}"#, 3), "refused");
    }

    #[test]
    fn what_the_program_printed_decides_nothing() {
        // A broken claim, a trace and the program's output that names a work limit: still violated,
        // and an undecided run whose output says "gave up" is only incomplete.
        assert_eq!(verdict(r#"{"exit_code":1,"stdout":"work limit"}"#, 1), "violated");
        assert_eq!(verdict(r#"{"exit_code":2,"stdout":"z3 gave up","stderr":"work limit","claims":[{"id":"x","outcome":"broken","reason":"b: gave up"}]}"#, 2), "incomplete");
    }
}
