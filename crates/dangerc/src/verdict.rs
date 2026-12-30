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

use std::path::Path;
use std::process::ExitCode;

use crate::cargo::json::Json;
use crate::cli::toolchain::sha256_file;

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

fn input_path<'a>(args: &'a [String], json: &'a Json) -> Option<&'a Path> {
    if let Some(p) = json.get("input").str().filter(|p| !p.is_empty()).map(Path::new) {
        if p.exists() {
            return Some(p);
        }
    }
    args.iter()
        .skip(1)
        .take_while(|a| *a != "--")
        .find(|a| !a.starts_with('-') && (a.ends_with(".dg") || a.ends_with(".rs")))
        .map(Path::new)
}

fn input_sha256(args: &[String], json: &Json) -> Option<String> {
    input_path(args, json).and_then(|p| sha256_file(p).ok())
}

fn binary_sha256() -> Option<String> {
    std::env::current_exe().ok().and_then(|p| sha256_file(&p).ok())
}

fn format_verdict(json: &Json, code: i32, input_sha: Option<&str>, binary_sha: Option<&str>) -> (String, u8) {
    let (verdict, verdict_code) = of(json, code);
    let q = crate::cli::quoted;
    let opt = |v: Option<&str>| v.map(q).unwrap_or_else(|| "null".into());
    let open: Vec<String> = json
        .get("claims")
        .array()
        .iter()
        .filter(|c| !matches!(c.get("outcome").str(), Some("settled")))
        .filter_map(|c| c.get("id").str().map(|id| format!("{{\"id\":{},\"outcome\":{}}}", q(id), q(c.get("outcome").str().unwrap_or("open")))))
        .collect();
    let unproved: Vec<String> = json.get("unproved").strings().iter().map(|s| q(s)).collect();
    let out = format!(
        "{{\"version\":1,\"verdict\":{},\"exit_code\":{verdict_code},\"command\":{},\"danger_exit_code\":{},\"input_sha256\":{},\"binary_sha256\":{},\"claims\":[{}],\"unproved\":[{}]}}",
        q(verdict),
        q(json.get("command").str().unwrap_or("")),
        number(json.get("exit_code")).unwrap_or(code as i64),
        opt(input_sha),
        opt(binary_sha),
        open.join(","),
        unproved.join(",")
    );
    (out, verdict_code)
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
    let input_sha = input_sha256(&cut, &run.json);
    let binary_sha = binary_sha256();
    let (line, code) = format_verdict(&run.json, run.code, input_sha.as_deref(), binary_sha.as_deref());
    println!("{line}");
    Ok(ExitCode::from(code))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(text: &str, code: i32) -> &'static str {
        of(&Json::parse(text).unwrap(), code).0
    }

    fn is_sha256_hex(s: &str) -> bool {
        s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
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

    #[test]
    fn verdict_json_stamps_input_and_binary_sha256_and_tracks_input_changes() {
        let dir = std::env::temp_dir().join(format!("danger-verdict-sha-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("model.dg");
        std::fs::write(&file, "shared x: u64 = 0;\nproc p { store x = 1; }\n").unwrap();

        let args = vec!["check".to_string(), file.display().to_string()];
        let json = Json::parse(&format!(
            "{{\"command\":\"check\",\"input\":{},\"exit_code\":0,\"claims\":[]}}",
            crate::cli::quoted(&file.display().to_string())
        ))
        .unwrap();

        let in1 = input_sha256(&args, &json).expect("input_sha256");
        let bin1 = binary_sha256().expect("binary_sha256");
        let (out1, code1) = format_verdict(&json, 0, Some(&in1), Some(&bin1));
        assert_eq!(code1, 0);
        let parsed1 = Json::parse(&out1).unwrap();
        let got_in1 = parsed1.get("input_sha256").str().unwrap();
        let got_bin1 = parsed1.get("binary_sha256").str().unwrap();
        assert!(is_sha256_hex(got_in1), "invalid input_sha256: {got_in1}");
        assert!(is_sha256_hex(got_bin1), "invalid binary_sha256: {got_bin1}");

        // Changing the input file must change input_sha256 while binary_sha256 stays identical.
        std::fs::write(&file, "shared x: u64 = 0;\nproc p { store x = 2; }\n").unwrap();
        let in2 = input_sha256(&args, &json).expect("input_sha256");
        let bin2 = binary_sha256().expect("binary_sha256");
        let (out2, _) = format_verdict(&json, 0, Some(&in2), Some(&bin2));
        let parsed2 = Json::parse(&out2).unwrap();
        let got_in2 = parsed2.get("input_sha256").str().unwrap();
        let got_bin2 = parsed2.get("binary_sha256").str().unwrap();
        assert!(is_sha256_hex(got_in2), "invalid input_sha256: {got_in2}");
        assert_ne!(got_in1, got_in2, "input_sha256 must change when input changes");
        assert_eq!(got_bin1, got_bin2, "binary_sha256 must be stable for the same binary");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
