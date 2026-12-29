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
fn judge(command: &str, verdict: &Verdict, run: &Run) -> Result<(), String> {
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
        Verdict::Proved { claim, .. } => {
            json.get("status").text() != "broken" && !unproved(claim) && json.get("proof").array().iter().any(|p| p.get("claim").text() == claim)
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

pub(crate) fn run(args: Vec<String>) -> Result<ExitCode, String> {
    let command = args[0].clone();
    let json_out = args.iter().any(|a| a == "--json" || a == "--brief");
    let args: Vec<String> = args.into_iter().filter(|a| a != "--gates").collect();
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
    let workers = std::thread::available_parallelism().map_or(1, usize::from).min(4).min(gates.len().max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Option<Result<_, String>>>> = (0..gates.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= gates.len() {
                    break;
                }
                let gate = &gates[idx];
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
                let row = run_json(&child).map(|run| {
                    let result = judge(&command, &gate.verdict, &run);
                    let variants = format!("[{}]", gate.variants.join(", "));
                    let states = run.json.get("states");
                    let states = if let Json::Number(n) = states { format!(", {n} states") } else { String::new() };
                    (gate.line, variants, gate.verdict.to_string(), result, run.code, states, run.args.join(" "))
                });
                *slots[idx].lock().unwrap() = Some(row);
            });
        }
    });
    let mut rows = Vec::with_capacity(gates.len());
    let mut failed = 0;
    for slot in slots {
        let row = slot.into_inner().unwrap().unwrap()?;
        if row.3.is_err() {
            failed += 1;
        }
        rows.push(row);
    }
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
        println!(
            "{{\"version\":1,\"command\":\"{command} --gates\",\"input\":{},\"matched\":{},\"failed\":{failed},\"exit_code\":{},\"gates\":[{}]}}",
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
