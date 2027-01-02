//! `danger check FILE.dg --gates ..` and `danger prove FILE.dg --gates ..`: run the command once
//! for each `expect` of the file that the same options select, with exactly those options and the
//! expectation's variants, and compare each answer with the verdict the `expect` states.
//!
//! An `expect [BUG] model M => violates C;` is the gate "variant BUG must break claim C under model
//! M", and `expect [BUG] => unproved C;` the gate "the prover must not prove C with BUG". Both read
//! claims of a spec too (`violates Engine.acked`). `check --gates` runs the gates whose verdict a
//! search decides, `prove --gates` those that the prover decides. The only options a gate adds are
//! its variants and, for `violates`, `--until` its claims, as `danger test` does: each other option
//! (the spec, the model, `--max-states`, `--no-liveness`, ..) is the user's, so that what a gate
//! shows is about the run the user means.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::ast::{Expectation, Program, Verdict};
use crate::cargo::json::Json;

/// The answer of one run of `danger`, read from its `--json` output.
pub(crate) struct Run {
    pub json: Json,
    pub code: i32,
    pub args: Vec<String>,
}

/// Runs this `danger` with `args` and `--json`, which prints one JSON object.
pub(crate) fn run_json(args: &[String]) -> Result<Run, String> {
    let exe = std::env::current_exe().map_err(|e| format!("cannot find this danger: {e}"))?;
    let mut args: Vec<String> = args.iter().filter(|a| *a != "--json" && *a != "--brief").cloned().collect();
    let at = args.iter().position(|a| a == "--").unwrap_or(args.len());
    args.insert(at, "--json".into());
    let output = Command::new(exe).args(&args).output().map_err(|e| format!("cannot run danger {}: {e}", args.join(" ")))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let text = stdout.trim();
    let json = Json::parse(text).map_err(|e| {
        format!("danger {} printed no JSON ({e}): {}{}", args.join(" "), text.chars().take(400).collect::<String>(), String::from_utf8_lossy(&output.stderr))
    })?;
    Ok(Run { json, code: output.status.code().unwrap_or(-1), args })
}

/// The value of `--NAME VALUE` in `args`.
pub(crate) fn option<'a>(args: &'a [String], name: &str) -> Option<&'a str> {
    let at = args.iter().take_while(|a| *a != "--").position(|a| a == name)?;
    args.get(at + 1).map(String::as_str)
}

/// The `.dg` file that `args` name, and its program.
pub(crate) fn program_of(args: &[String]) -> Result<(PathBuf, Program), String> {
    let file = args
        .iter()
        .take_while(|a| *a != "--")
        .find(|a| a.ends_with(".dg"))
        .map(PathBuf::from)
        .ok_or("--gates and --coverage take a .dg file")?;
    let program = load(&file)?;
    Ok((file, program))
}

pub(crate) fn load(file: &Path) -> Result<Program, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
    crate::parsed(&text, file).map_err(|e| crate::located(&file.display().to_string(), &text, e))
}

/// The spec that a run with these options checks: the one `--spec` names, or the only one of a
/// file without processes.
pub(crate) fn spec_selected(program: &Program, args: &[String]) -> Option<String> {
    option(args, "--spec").map(str::to_owned).or_else(|| (program.procs.is_empty() && program.specs.len() == 1).then(|| program.specs[0].name.clone()))
}

/// Whether the claim `id` of a `check --json` answer is broken.
fn broken(json: &Json, id: &str) -> bool {
    json.get("claims").array().iter().any(|c| c.get("id").text() == id && c.get("outcome").text() == "broken")
}

/// Whether a run's answer is the verdict a gate expects, and if not, what it was.
fn judge(program: &Program, command: &str, verdict: &Verdict, run: &Run) -> Result<(), String> {
    let json = &run.json;
    if let Some(error) = json.get("error").str() {
        return Err(format!("error: {error}"));
    }
    let outcome = json.get("outcome").text().to_owned();
    let got = || {
        let broken: Vec<String> =
            json.get("claims").array().iter().filter(|c| c.get("outcome").text() == "broken").map(|c| c.get("id").text().to_owned()).collect();
        match (command, broken.is_empty()) {
            ("prove", _) => format!("{} (exit {})", json.get("status").text(), run.code),
            (_, true) => format!("{outcome} (exit {})", run.code),
            (_, false) => format!("{outcome}, breaks {} (exit {})", broken.join(", "), run.code),
        }
    };
    let unproved = |claim: &str| json.get("unproved").array().iter().any(|u| u.get("claim").text() == claim);
    let ok = match verdict {
        Verdict::Pass => run.code == 0,
        Verdict::Violates(names) => names.iter().all(|n| broken(json, n)),
        Verdict::Assertion => broken(json, "panic"),
        Verdict::Overflow => broken(json, "overflow"),
        Verdict::Deadlock => broken(json, "deadlock"),
        Verdict::Leak => broken(json, "leak"),
        Verdict::Barrier => return Err("`barrier` is judged by `danger test` only".into()),
        Verdict::Proved { claim, every_size, given } => {
            let proved = json.get("status").text() != "broken" && !unproved(claim) && json.get("proof").array().iter().any(|p| p.get("claim").text() == claim);
            // As in `danger test`, the proof rests on exactly the claims listed: a proof that covers
            // every run has no `limits` entry, so it rests on none.
            let rests: std::collections::BTreeSet<String> = json.get("limits").array().iter().filter(|l| l.get("claim").text() == claim).flat_map(|l| l.get("given").array().iter().map(|g| g.text().to_owned()).collect::<Vec<_>>()).collect();
            if proved && !rests.iter().eq(given.iter().collect::<std::collections::BTreeSet<_>>()) {
                let on = if rests.is_empty() { "no other claim".to_owned() } else { rests.into_iter().collect::<Vec<_>>().join(", ") };
                return Err(format!("expected {verdict}, got a proof of {claim} that rests on {on}: list exactly those after `given`"));
            }
            let narrow = |l: &&Json| l.get("claim").text() == claim && (!matches!(l.get("fixed"), Json::Object(held) if held.is_empty()) || !l.get("assumptions").array().is_empty() || !crate::formal::claims::are_stated(program, &l.get("bounds").strings()));
            if proved && *every_size && json.get("limits").array().iter().any(|l| narrow(&l)) {
                return Err(format!("expected {verdict}, got a proof of {claim} for some sizes only"));
            }
            proved
        }
        Verdict::Unproved(claim) => unproved(claim) || json.get("status").text() == "broken" && !json.get("proof").array().iter().any(|p| p.get("claim").text() == claim),
    };
    if ok { Ok(()) } else { Err(format!("expected {verdict}, got {}", got())) }
}

/// The gates that a run with `args` selects: its command decides the verdict, and the gate's
/// model and spec are the run's.
fn selected<'a>(program: &'a Program, command: &str, args: &[String]) -> Vec<&'a Expectation> {
    let model = option(args, "--model");
    let spec = spec_selected(program, args);
    program
        .expectations
        .iter()
        .filter(|e| e.verdict.proves() == (command == "prove"))
        .filter(|e| e.model.as_deref() == model && e.spec == spec)
        .filter(|e| !matches!(e.verdict, Verdict::Barrier))
        .collect()
}

pub(crate) fn default_workers() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from).min(4)
}

/// Runs `f` on each item in `items` across up to `max_workers` threads and returns the results
/// in the exact order of `items`.
pub(crate) fn run_parallel<T, R, F>(items: &[T], max_workers: usize, f: F) -> Result<Vec<R>, String>
where
    T: Sync,
    R: Send,
    F: Fn(&T) -> Result<R, String> + Sync,
{
    if items.is_empty() {
        return Ok(Vec::new());
    }
    let workers = max_workers.max(1).min(items.len());
    let next = std::sync::atomic::AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<Result<R, String>>>> =
        (0..items.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= items.len() {
                    break;
                }
                let res = f(&items[idx]);
                *slots[idx].lock().unwrap() = Some(res);
            });
        }
    });
    let mut out = Vec::with_capacity(items.len());
    for slot in slots {
        out.push(slot.into_inner().unwrap().unwrap()?);
    }
    Ok(out)
}

/// Extracts `--jobs N` / `--jobs=N` before `--`, returning the remaining args and optional count.
fn take_jobs(args: Vec<String>) -> Result<(Vec<String>, Option<usize>), String> {
    let mut out = Vec::with_capacity(args.len());
    let mut jobs: Option<usize> = None;
    let mut before = true;
    let mut it = args.into_iter();
    while let Some(arg) = it.next() {
        if arg == "--" {
            before = false;
            out.push(arg);
            continue;
        }
        if before && arg == "--jobs" {
            let val = it.next().ok_or("--jobs takes a positive integer")?;
            let n: usize = val.parse().map_err(|_| format!("--jobs expects a positive integer, got `{val}`"))?;
            if n == 0 {
                return Err("--jobs must be at least 1".into());
            }
            jobs = Some(n);
            continue;
        }
        if before {
            if let Some(val) = arg.strip_prefix("--jobs=") {
                let n: usize = val.parse().map_err(|_| format!("--jobs expects a positive integer, got `{val}`"))?;
                if n == 0 {
                    return Err("--jobs must be at least 1".into());
                }
                jobs = Some(n);
                continue;
            }
        }
        out.push(arg);
    }
    Ok((out, jobs))
}

pub(crate) fn run(args: Vec<String>) -> Result<ExitCode, String> {
    let command = args[0].clone();
    let json_out = args.iter().any(|a| a == "--json" || a == "--brief");
    let args: Vec<String> = args.into_iter().filter(|a| a != "--gates").collect();
    let (args, jobs) = take_jobs(args)?;
    if option(&args, "--variant").is_some() {
        return Err("--gates runs each `expect` with its own variants: leave out --variant".into());
    }
    let (file, program) = program_of(&args)?;
    let gates = selected(&program, &command, &args);
    if gates.is_empty() {
        let what = if command == "prove" { "proved or unproved" } else { "a search's" };
        return Err(format!(
            "{}: no `expect` with {what} verdict has this run's model and spec (--model {}, spec {}): a gate runs with exactly this run's options",
            file.display(),
            option(&args, "--model").unwrap_or("none"),
            spec_selected(&program, &args).unwrap_or_else(|| "none".into())
        ));
    }
    let max_workers = jobs.unwrap_or_else(default_workers);
    let rows = run_parallel(&gates, max_workers, |gate| {
        let mut child = args.clone();
        let at = child.iter().position(|a| a == "--").unwrap_or(child.len());
        let mut added: Vec<String> = gate.variants.iter().flat_map(|v| ["--variant".to_string(), v.clone()]).collect();
        let has_until = child.get(at..).is_some_and(|rest| rest.iter().any(|a| a == "--until" || a.starts_with("--until=")));
        if let (Verdict::Violates(names), "check") = (&gate.verdict, command.as_str()) {
            if !has_until {
                // As `danger test`: the search goes on until each named claim is broken, or another is first.
                let mut until = vec!["--".to_string(), "--until".to_string(), names.join(",")];
                if at < child.len() {
                    until.remove(0);
                }
                child.extend(until);
            }
        }
        child.splice(at..at, added.drain(..));
        run_json(&child).map(|run| {
            let result = judge(&program, &command, &gate.verdict, &run);
            let variants = format!("[{}]", gate.variants.join(", "));
            let states = run.json.get("states");
            let states = if let Json::Number(n) = states { format!(", {n} states") } else { String::new() };
            (gate.line, variants, gate.verdict.to_string(), result, run.code, states, run.args.join(" "))
        })
    })?;
    let failed = rows.iter().filter(|row| row.3.is_err()).count();
    if json_out {
        let items: Vec<String> = rows
            .iter()
            .map(|(line, variants, verdict, result, code, _, cmd)| {
                format!(
                    "{{\"line\":{line},\"variants\":{},\"expected\":{},\"matched\":{},\"got\":{},\"exit_code\":{code},\"run\":{}}}",
                    crate::cli::quoted(variants),
                    crate::cli::quoted(verdict),
                    result.is_ok(),
                    crate::cli::quoted(result.as_ref().err().map_or("", String::as_str)),
                    crate::cli::quoted(&format!("danger {cmd}"))
                )
            })
            .collect();
        let semantic_json = crate::digest::semantic_file(&file).as_deref().map_or_else(|| "null".into(), crate::cli::quoted);
        println!(
            "{{\"version\":1,\"command\":\"{command} --gates\",\"input\":{},\"semantic_digest\":{semantic_json},\"matched\":{},\"failed\":{failed},\"exit_code\":{},\"gates\":[{}]}}",
            crate::cli::quoted(&file.display().to_string()),
            rows.len() - failed,
            u8::from(failed > 0),
            items.join(",")
        );
    } else {
        for (line, variants, verdict, result, _, states, cmd) in &rows {
            match result {
                Ok(()) => println!("  ok    {}:{line}  {variants} => {verdict}{states}", file.display()),
                Err(why) => println!("  FAIL  {}:{line}  {variants} => {verdict}: {why}\n        danger {cmd}", file.display()),
            }
        }
        println!("{} of {} gates hold", rows.len() - failed, rows.len());
    }
    Ok(if failed > 0 { ExitCode::from(1) } else { ExitCode::SUCCESS })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn parallel_preserves_input_order_when_later_items_finish_first() {
        let items: Vec<usize> = (0..8).collect();
        let out = run_parallel(&items, 4, |&i| {
            // Earlier items sleep longer so higher indices finish first across workers.
            std::thread::sleep(Duration::from_millis(((items.len() - i) * 4) as u64));
            Ok(i * 10)
        })
        .unwrap();
        assert_eq!(out, vec![0, 10, 20, 30, 40, 50, 60, 70]);
    }

    #[test]
    fn parallel_reports_first_error_in_input_order() {
        let items = [0usize, 1, 2, 3];
        let err = run_parallel(&items, 4, |&i| {
            if i == 1 {
                std::thread::sleep(Duration::from_millis(20));
                Err("err-1".into())
            } else if i == 3 {
                Err("err-3".into())
            } else {
                Ok(i)
            }
        })
        .unwrap_err();
        assert_eq!(err, "err-1");
    }

    #[test]
    fn jobs_option_parses_and_strips_before_double_dash() {
        let args = |s: &[&str]| s.iter().map(|x| (*x).to_string()).collect::<Vec<_>>();
        let (rest, jobs) = take_jobs(args(&["check", "a.dg", "--jobs", "3", "--", "--jobs", "9"])).unwrap();
        assert_eq!(jobs, Some(3));
        assert_eq!(rest, args(&["check", "a.dg", "--", "--jobs", "9"]));

        let (rest, jobs) = take_jobs(args(&["check", "a.dg", "--jobs=2"])).unwrap();
        assert_eq!(jobs, Some(2));
        assert_eq!(rest, args(&["check", "a.dg"]));

        assert!(take_jobs(args(&["check", "a.dg", "--jobs", "0"])).is_err());
        assert!(take_jobs(args(&["check", "a.dg", "--jobs=abc"])).is_err());
    }
}
