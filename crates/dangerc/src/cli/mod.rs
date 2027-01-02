//! User-facing commands that do not need to compile an input project.
pub(crate) mod alethe;
pub(crate) mod bisect;
pub(crate) mod brief;
mod completions;
mod doctor;
pub(crate) mod examples;
mod help;
mod sim;
pub(crate) mod lockfile;
pub(crate) mod opt_report;
pub(crate) mod projects;
pub(crate) mod receipt;
pub(crate) mod sarif;
pub(crate) mod toolchain;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// A mixed Rattle package defaults to the executable. Cargo still takes
/// precedence when both project types are present at the same level.
pub(crate) fn rattle_entry(dir: &Path) -> Option<&'static str> {
    ["src/main.rt", "src/lib.rt"]
        .into_iter()
        .find(|path| dir.join(path).is_file())
}

pub(crate) enum Project {
    Cargo(PathBuf),
    Go(PathBuf),
    Rattle(PathBuf),
}

pub(crate) fn detect_project() -> Result<Option<Project>, String> {
    let cwd = std::env::current_dir().map_err(|e| format!("cannot read current directory: {e}"))?;
    for folder in cwd.ancestors() {
        if let Some(manifest) = crate::cargo::manifest_of(folder) {
            return Ok(Some(Project::Cargo(manifest)));
        }
        if let Some(go_mod) = crate::go::manifest_of(folder) {
            return Ok(Some(Project::Go(go_mod)));
        }
        if rattle_entry(folder).is_some() {
            return Ok(Some(Project::Rattle(folder.to_owned())));
        }
    }
    Ok(None)
}

pub(crate) fn project() -> Result<Option<PathBuf>, String> {
    match detect_project()? {
        Some(Project::Cargo(manifest)) => Ok(Some(manifest)),
        Some(Project::Rattle(dir)) => Ok(Some(dir)),
        Some(Project::Go(_)) | None => Ok(None),
    }
}

mod guide;
pub(crate) use guide::CargoGuide;

pub(crate) fn hint(command: &str, action: &str) {
    if command.chars().count() <= 34 {
        println!("  {command:<34}  {action}");
    } else {
        println!("  {command}\n    {action}");
    }
}

fn shell_arg(value: &str) -> String {
    if value
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || "_./:+-=".contains(c))
    {
        value.to_owned()
    } else {
        let quote = if cfg!(windows) { "''" } else { "'\\''" };
        format!("'{}'", value.replace('\'', quote))
    }
}

pub(crate) fn unknown(name: &str) -> String {
    unknown_command(name, false)
}

fn unknown_command(name: &str, help: bool) -> String {
    if name.contains(char::is_control) {
        return "unknown command. Run `danger --help` to list commands.".into();
    }
    let path = Path::new(name);
    if !name.starts_with('-')
        && (matches!(
            path.extension().and_then(|s| s.to_str()),
            Some("rs" | "rt" | "dg" | "go")
        ) || path
            .file_name()
            .is_some_and(|s| s == "Cargo.toml" || s == "go.mod")
            || (!help
                && path.is_dir()
                && (crate::cargo::manifest_of(path).is_some()
                    || crate::go::manifest_of(path).is_some()
                    || rattle_entry(path).is_some())))
    {
        let command = if help {
            "danger help check".into()
        } else {
            format!("danger check {}", shell_arg(name))
        };
        return format!("expected a command before the path. Try `{command}`.");
    }
    let mut suggestion = None;
    for candidate in completions::commands().chain(["backends", "language", "agents", "toolchain"]) {
        // Accept a single missing, added or changed character or a transposition.
        if !name.is_ascii() || name.len().abs_diff(candidate.len()) > 1 {
            continue;
        }
        let common = name
            .bytes()
            .zip(candidate.bytes())
            .take_while(|(a, b)| a == b)
            .count();
        let a = &name[common..];
        let b = &candidate[common..];
        let tail = |s: &str| s.get(1..).unwrap_or("").to_owned();
        if tail(a) == b
            || tail(b) == a
            || tail(a) == tail(b)
            || (a.len() >= 2
                && b.len() >= 2
                && a.as_bytes()[0] == b.as_bytes()[1]
                && a.as_bytes()[1] == b.as_bytes()[0]
                && a[2..] == b[2..])
        {
            suggestion = Some(candidate);
            break;
        }
    }
    match suggestion {
        Some(topic @ ("backends" | "language" | "agents")) => format!("unknown command `{name}`. Try `danger help {topic}`."),
        Some(cmd) if help => format!("unknown command `{name}`. Did you mean `danger help {cmd}`?"),
        Some(cmd) => format!("unknown command `{name}`. Did you mean `danger {cmd}`?"),
        None => format!("unknown command `{name}`. Run `danger --help` to list commands."),
    }
}

pub(crate) fn early(args: &[OsString]) -> Result<Option<ExitCode>, String> {
    let Some((command, options)) = args.split_first() else {
        println!("{}\n", crate::version());
        match detect_project()? {
            Some(Project::Rattle(path)) if rattle_entry(&path) == Some("src/lib.rt") => {
                println!("Rattle library  {}\n", path.display());
                hint("danger check", "Type-check src/lib.rt");
                if path.join("BUILD.bazel").is_file() {
                    hint(
                        "danger check --rattle-deps",
                        "Include declared local Rattle libraries",
                    );
                }
                hint(
                    "danger build --verdict",
                    "Check the crate's proofs with a proof kit",
                );
                hint(
                    "danger help backends",
                    "Configure a toolchain or build host",
                );
            }
            Some(Project::Rattle(path)) => {
                println!("Rattle project  {}\n", path.display());
                hint("danger build", "Compile src/main.rt for Linux");
                hint(projects::rattle_run(), "Run the program");
                hint("danger check", "Explore the program with Rattle");
                if path.join("BUILD.bazel").is_file() {
                    hint(
                        "danger check --rattle-deps",
                        "Include declared local Rattle libraries",
                    );
                }
                if path.join("src/lib.rt").is_file() {
                    hint("danger check --lib", "Type-check src/lib.rt");
                }
                hint(
                    "danger help backends",
                    "Configure a toolchain or build host",
                );
            }
            Some(Project::Go(go_mod)) => {
                crate::go::guide::GoGuide::inspect(&go_mod).welcome(&go_mod);
            }
            Some(Project::Cargo(manifest)) => CargoGuide::inspect(&manifest).welcome(&manifest),
            None => {
                hint("danger new my-app", "Create a Rust project with Cargo");
                hint("danger run FILE.rs", "Compile and run a single Rust file");
                hint("danger check FILE.go", "Model-check a Go file's concurrency");
                hint("danger check FILE.dg", "Explore a model locally");
                hint("danger build FILE.rt", "Compile a Rattle program for Linux");
            }
        }
        println!();
        hint("danger demo", "See a lost update and its failing schedule");
        hint("danger doctor", "Inspect your toolchain");
        hint("danger help agents", "Learn the workflow, if you are an agent");
        hint("danger --help", "List commands");
        return Ok(Some(ExitCode::SUCCESS));
    };
    let command = command.to_str().ok_or("expected a UTF-8 command name")?;
    let page = if command == "help" {
        if options.len() > 1 {
            return Err("usage: danger help [COMMAND]".into());
        }
        Some(options.first().and_then(|v| v.to_str()).unwrap_or(""))
    } else if matches!(command, "-h" | "--help") {
        Some("")
    } else if options
        .iter()
        .take_while(|a| *a != "--")
        .any(|a| a == "-h" || a == "--help")
    {
        Some(command)
    } else {
        None
    };
    if let Some(name) = page {
        let resolved = projects::alias(name);
        let text = if resolved == "toolchain" {
            toolchain::HELP
        } else {
            help::page(resolved).ok_or_else(|| unknown_command(name, true))?
        };
        if name.is_empty() {
            println!("{}\n", crate::version())
        }
        println!("{text}");
        return Ok(Some(ExitCode::SUCCESS));
    }
    match command {
        "-V" | "--version" | "version" => println!("{}", crate::version()),
        "completions" => completions::run(options)?,
        "plan" => return crate::plan::run(options).map(Some),
        "doctor" => return doctor::run(options).map(Some),
        "audit" => return crate::audit::run(options).map(Some),
        "example" => examples::run(options)?,
        "toolchain" => return toolchain::run(options).map(Some),
        "prove" => return crate::formal::control::prove_command(options).map(Some),
        "lint" => return crate::lint::run(options).map(Some),
        "locks" => return crate::discipline::run(options).map(Some),
        "host" => return crate::host_emit::run(options).map(Some),
        "trace" => return crate::trace_check::run(options).map(Some),
        "downstream" => return crate::downstream::run(options).map(Some),
        "coverage" => return crate::coverage::run(options).map(Some),
        "digest" => return crate::digest::run(options).map(Some),
        "certificate" => return alethe::run(options).map(Some),
        "verify-receipt" => {
            let (file, input) = match options {
                [file] => (file, None),
                [file, input] => (file, Some(Path::new(input))),
                _ => return Err("usage: danger verify-receipt FILE [INPUT]".into()),
            };
            receipt::verify_receipt(Path::new(file), input)?;
            println!("Receipt and input digests match. Any embedded Boolean certificate was replayed.");
        }
        "lock" => return lockfile::run(options).map(Some),
        "opt-report" => return opt_report::run(options).map(Some),
        "bisect" => return bisect::run(options).map(Some),
        "validate-arm64" => return crate::arm64_validate::run(options).map(Some),
        "validate-win64" => return crate::win64_validate::run(options).map(Some),
        "sim" => return sim::run(options).map(Some),
        "replay" => return crate::trace_replay::run(options).map(Some),
        "demo" => match options {
            [] => return crate::demo::run(false).map(Some),
            [option] if option == "--trace" => return crate::demo::run(true).map(Some),
            [option] if option == "--source" => examples::run(&["counter".into()])?,
            _ => return Err("usage: danger demo [--trace | --source]".into()),
        },
        "check" | "test" | "build" | "run" | "emit" => return Ok(None),
        _ => return Err(unknown(command)),
    }
    Ok(Some(ExitCode::SUCCESS))
}

mod validate;
pub(crate) use validate::options;

pub(crate) mod report;

pub(crate) fn quoted(text: &str) -> String {
    use std::fmt::Write;
    let mut value = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => value.push_str("\\\""),
            '\\' => value.push_str("\\\\"),
            '\0'..='\x1f' => write!(value, "\\u{:04x}", ch as u32).unwrap(),
            _ => value.push(ch),
        }
    }
    value.push('"');
    value
}
