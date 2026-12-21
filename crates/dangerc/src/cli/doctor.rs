use super::quoted;
use crate::backend::{Backend, BuildHost};
use crate::home::Home;
use std::ffi::OsString;
use std::process::{Command, ExitCode};

fn version(tool: &str) -> Result<String, String> {
    let out = Command::new(tool).arg("--version").output().map_err(|_| {
        format!("{tool} is missing from PATH. Install Rust from https://rustup.rs.")
    })?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout)
            .lines()
            .next()
            .unwrap_or(tool)
            .to_string())
    } else {
        let msg = String::from_utf8_lossy(&out.stderr);
        Err(format!(
            "{tool} --version failed. {}",
            msg.lines().next().unwrap_or("Check your Rust toolchain.")
        ))
    }
}

struct Row {
    name: &'static str,
    state: &'static str,
    detail: String,
}

pub(super) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    let mut json = false;
    let mut probe = false;
    let mut backend = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--json") => json = true,
            Some("--probe") => probe = true,
            Some("--backend") => {
                backend = Some(Backend::parse(
                    args.next()
                        .and_then(|v| v.to_str())
                        .ok_or("--backend needs a name")?,
                )?)
            }
            Some(s) if s.starts_with("--backend=") => {
                backend = Some(Backend::parse(&s["--backend=".len()..])?)
            }
            _ => return Err("usage: danger doctor [--backend NAME] [--probe] [--json]".into()),
        }
    }
    if probe && backend == Some(Backend::Rustc) {
        return Err("--probe tests the Rattle host. Omit --probe to inspect rustc locally.".into());
    }
    let project = crate::cli::project()?;
    let rattle_project = project.as_deref().is_some_and(|p| p.is_dir());
    let rust = backend.map_or(!rattle_project, |b| b == Backend::Rustc);
    let needs_cargo = rust || project.as_deref().is_some_and(|p| p.is_file());
    let mut rows = Vec::new();
    rows.push(Row {
        name: "Project",
        state: "info",
        detail: project
            .as_ref()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "No project here. Try `danger demo`.".into()),
    });
    for tool in ["cargo", "rustc"] {
        let (state, detail) = match version(tool) {
            Ok(v) => ("ok", v),
            Err(message) => (if needs_cargo { "error" } else { "optional" }, message),
        };
        rows.push(Row {
            name: tool,
            state,
            detail,
        });
    }
    match Home::find() {
        Ok(home) => {
            rows.push(Row {
                name: "Runtime",
                state: "ok",
                detail: home.runtime().display().to_string(),
            });
            rows.push(Row {
                name: "Cache",
                state: "info",
                detail: home.work.display().to_string(),
            });
        }
        Err(e) => rows.push(Row {
            name: "Runtime",
            state: "error",
            detail: e,
        }),
    }
    let (state, detail) = match BuildHost::choose() {
        Ok(host) if probe => match host.probe(backend) {
            Ok(info) => ("ok", info),
            Err(e) => ("error", e),
        },
        Ok(host) => match host.description(backend) {
            Ok(info) => ("configured", info),
            Err(e) => ("error", e),
        },
        Err(e) if !rust || probe => ("error", e),
        Err(e)
            if std::env::var_os("DANGER_TOOLCHAIN").is_some()
                || std::env::var_os("RATTLE_SOURCES").is_some()
                || std::env::var_os("DANGER_FORK_ROOT").is_some()
                || std::env::var_os("RATTLE").is_some() =>
        {
            ("warning", e)
        }
        Err(_) => (
            "optional",
            "No Rattle toolchain configured. See `danger help backends`.".into(),
        ),
    };
    rows.push(Row {
        name: "Rattle",
        state,
        detail,
    });
    let ok = rows.iter().all(|r| r.state != "error");
    if json {
        let entries = rows
            .iter()
            .map(|r| {
                format!(
                    "{{\"name\":{},\"status\":{},\"detail\":{}}}",
                    quoted(r.name),
                    quoted(r.state),
                    quoted(&r.detail)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "{{\"version\":{},\"ok\":{ok},\"checks\":[{entries}]}}",
            quoted(&crate::version())
        );
    } else {
        println!("{}\n", crate::version());
        for r in rows {
            println!(
                "  {:<9} {:<11} {}",
                r.name,
                r.state,
                r.detail.replace('\n', "\n                        ")
            );
        }
        if ok && !rust && project.as_deref().and_then(super::rattle_entry) == Some("src/lib.rt") {
            println!("\nTry `danger check` to type-check src/lib.rt or `danger build --verdict` to check its crate proofs.");
        } else if ok && rattle_project && !rust {
            println!(
                "\nTry `danger check` to explore src/main.rt or `{}` to run it.",
                super::projects::rattle_run()
            );
        } else if ok && rust {
            println!("\nTry `danger demo` to see a lost update and its failing schedule.");
        }
    }
    Ok(if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}
