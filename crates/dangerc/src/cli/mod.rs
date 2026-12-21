//! User-facing commands that do not need to compile an input project.
mod completions;
mod doctor;
pub(crate) mod examples;
mod help;
pub(crate) mod projects;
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

pub(crate) fn project() -> Result<Option<PathBuf>, String> {
    let cwd = std::env::current_dir().map_err(|e| format!("cannot read current directory: {e}"))?;
    for folder in cwd.ancestors() {
        if let Some(manifest) = crate::cargo::manifest_of(folder) {
            return Ok(Some(manifest));
        }
        if rattle_entry(folder).is_some() {
            return Ok(Some(folder.to_owned()));
        }
    }
    Ok(None)
}

pub(crate) fn unknown(name: &str) -> String {
    let mut suggestion = None;
    for candidate in completions::commands().chain(["backends"]) {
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
        Some("backends") => format!("unknown command `{name}`. Try `danger help backends`."),
        Some(cmd) => format!("unknown command `{name}`. Did you mean `danger {cmd}`?"),
        None => format!("unknown command `{name}`. Run `danger --help` to list commands."),
    }
}

pub(crate) fn early(args: &[OsString]) -> Result<Option<ExitCode>, String> {
    let Some((command, options)) = args.split_first() else {
        println!("{}\n", crate::version());
        match project()? {
            Some(path) if path.is_dir() && rattle_entry(&path) == Some("src/lib.rt") => {
                println!("Rattle library  {}\n", path.display());
                println!("  danger check           Type-check src/lib.rt");
                println!("  danger build --verdict Check the crate's proofs with a proof kit");
                println!("  danger help backends   Configure a toolchain or build host\n");
            }
            Some(path) if path.is_dir() => {
                println!("Rattle project  {}\n", path.display());
                println!("  danger build           Compile src/main.rt for Linux");
                println!("  {:<22} Run the program", projects::rattle_run());
                println!("  danger check           Explore the program with Rattle");
                println!("  danger help backends   Configure a toolchain or build host\n");
            }
            Some(manifest) => {
                println!("Cargo project  {}\n", manifest.display());
                println!("  danger build     Compile with Cargo");
                println!("  danger check     Type-check Rust or explore a .dg model");
                println!("  danger test      Run Rust tests or model expectations\n");
            }
            None => {
                println!("  danger new my-app      Create a Rust project with Cargo");
                println!("  danger run FILE.rs     Compile and run a single Rust file");
                println!("  danger build FILE.rt   Compile a Rattle program for Linux\n");
            }
        }
        println!("  danger demo      See a lost update and its failing schedule\n  danger doctor    Inspect your toolchain\n  danger --help    List commands");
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
        let text = help::page(projects::alias(name)).ok_or_else(|| unknown(name))?;
        if name.is_empty() {
            println!("{}\n", crate::version())
        }
        println!("{text}");
        return Ok(Some(ExitCode::SUCCESS));
    }
    match command {
        "-V" | "--version" | "version" => println!("{}", crate::version()),
        "completions" => completions::run(options)?,
        "doctor" => return doctor::run(options).map(Some),
        "example" => examples::run(options)?,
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

fn quoted(text: &str) -> String {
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
