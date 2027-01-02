//! `danger trace check FILE.dg TRACE.jsonl [--json]`: a host's trace against what its model declares.
//!
//! Every line is one event. The lock and effect events are those of `danger locks --trace`, replayed against the
//! same rules (the lock order, a blocking effect under a lock, a release without its acquire), and an effect's
//! `begin` also gives its `args` as the model declares them, which the emitted `danger::host::effect::E` records
//! (docs/host-emit.md). The events of `danger host`'s types name a transition, wait, cell, task, job, anchor or stop
//! of the model. An event of any other op, or one that names what the model does not declare, is refused: so an
//! effect the C++ performs and the model does not declare is found at its first event.

use std::path::Path;
use std::process::ExitCode;

use crate::discipline::Replayed;

const USAGE: &str = "usage: danger trace check FILE.dg TRACE.jsonl [--json]";

pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let mut it = args.iter();
    match it.next().map(String::as_str) {
        Some("check") => {}
        Some(other) => return Err(format!("unknown `danger trace {other}`: {USAGE}. See `danger help trace`.")),
        None => return Err(USAGE.into()),
    }
    let (mut files, mut json) = (Vec::new(), false);
    for arg in it {
        match arg.as_str() {
            "--json" | "--brief" => json = true,
            a if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help trace`.")),
            a => files.push(a.to_owned()),
        }
    }
    let [file, trace] = files.as_slice() else { return Err(USAGE.into()) };
    let program = crate::gates::load(Path::new(file))?;
    let mut model = program.for_model();
    model.apply_model(None).map_err(|e| format!("{file}: {}", e.message))?;
    crate::sema::analyze(&model).map_err(|e| format!("{file}: line {}: {}", e.line, e.message))?;
    let text = std::fs::read_to_string(trace).map_err(|e| format!("cannot read {trace}: {e}"))?;
    let q = crate::cli::quoted;
    let head = format!("{{\"version\":1,\"command\":\"trace check\",\"input\":{},\"trace\":{}", q(file), q(trace));
    let found = match crate::discipline::replay_with(&model, &text, Some(&program.emitted)) {
        Ok(found) => found,
        Err(why) if json => {
            crate::cli::brief::emit(&format!("{head},\"exit_code\":4,\"outcome\":\"invalid\",\"reason\":{}}}", q(&why)));
            return Ok(ExitCode::from(4));
        }
        Err(why) => return Err(format!("{trace}: {why}")),
    };
    match found {
        Replayed::Kept { events, threads, open } => {
            if json {
                crate::cli::brief::emit(&format!("{head},\"exit_code\":0,\"outcome\":\"kept\",\"events\":{events},\"threads\":{threads},\"held_at_end\":{open}}}"));
            } else {
                println!(
                    "KEPT: {events} events of {threads} threads name only what the model declares, and keep the lock order and the blocking rules{}",
                    if open > 0 { format!("; {open} still held at the end") } else { String::new() }
                );
            }
            Ok(ExitCode::SUCCESS)
        }
        Replayed::Broken { line, thread, rule, message, held } => {
            if json {
                let held: Vec<String> = held.iter().map(|(n, l)| format!("{{\"lock\":{},\"line\":{l}}}", q(n))).collect();
                crate::cli::brief::emit(&format!(
                    "{head},\"exit_code\":1,\"outcome\":\"broken\",\"line\":{line},\"thread\":{},\"rule\":{},\"message\":{},\"held\":[{}]}}",
                    q(&thread),
                    q(rule),
                    q(&message),
                    held.join(",")
                ));
            } else {
                println!("BROKEN: line {line}: {message}");
                for (name, at) in &held {
                    println!("  thread {thread} holds `{name}`, taken at line {at}");
                }
            }
            Ok(ExitCode::from(1))
        }
    }
}
