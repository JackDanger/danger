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

// Keep the welcome screen and doctor in sync without invoking Cargo. Look
// only at this manifest and its own model sources, never workspace members.
struct CargoGuide {
    workspace: bool,
    models: Option<Vec<(String, PathBuf)>>,
}

impl CargoGuide {
    fn inspect(manifest: &Path) -> Self {
        let mut workspace = false;
        let mut package = false;
        let mut section_is_workspace = false;
        let mut has_members = false;
        if let Ok(text) = std::fs::read_to_string(manifest) {
            for line in text.lines() {
                let header = line.split('#').next().unwrap_or("").trim();
                if let Some(name) = header.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                    section_is_workspace = name.trim() == "workspace";
                    match name.trim() {
                        "workspace" => workspace = true,
                        "package" | "project" => package = true,
                        _ => {}
                    }
                } else if section_is_workspace
                    && header
                        .split_once('=')
                        .is_some_and(|(key, _)| key.trim() == "members")
                {
                    has_members = true;
                }
            }
        }
        // A package often includes an empty [workspace] just to opt out
        // of the enclosing workspace. Its useful entry point is the package.
        let workspace = workspace && (!package || has_members);
        let dir = manifest.parent().unwrap_or(Path::new("."));
        let models = if workspace && !package {
            Some(Vec::new())
        } else if dir.join("src").is_symlink() {
            None
        } else {
            crate::cargo::model_modules(dir).ok()
        };
        Self { workspace, models }
    }

    fn mixed(&self) -> bool {
        self.models.as_ref().is_some_and(|m| !m.is_empty())
    }

    fn title(&self) -> &'static str {
        if self.workspace {
            "Cargo workspace"
        } else if self.mixed() {
            "Cargo project with .dg models"
        } else {
            "Cargo project"
        }
    }

    fn welcome(&self, manifest: &Path) {
        println!("{}  {}\n", self.title(), manifest.display());
        if self.workspace {
            hint("danger build --workspace", "Compile every workspace member");
            hint("danger build -p NAME", "Compile one workspace member");
            hint(
                "danger test -p NAME --list",
                "List checks in a package with .dg models",
            );
        }
        match self.models.as_deref() {
            Some([]) if self.workspace => {
                hint("danger check --workspace", "Type-check every member");
            }
            Some([]) => {
                hint("danger build", "Compile with Cargo");
                hint("danger check", "Type-check Rust");
                hint("danger test", "Run Rust tests");
            }
            Some([(name, _), ..]) => {
                let module = if name.is_empty() { "crate" } else { name };
                if self.workspace {
                    println!();
                }
                let check = if module.starts_with('-') || module.contains(char::is_control) {
                    "danger check --module NAME".to_owned()
                } else {
                    format!("danger check --module {}", shell_arg(module))
                };
                hint(&check, "Explore a .dg model with Rattle");
                hint(
                    "danger test --list",
                    "List model checks without running them",
                );
                hint("danger check --cargo", "Type-check Rust");
                hint("danger test --cargo", "Run Rust tests");
                hint("danger help backends", "Set up the Danger fork of Rattle");
            }
            None => {
                hint("danger check --cargo", "Type-check Rust");
                hint("danger test --cargo", "Run Rust tests");
                hint("danger test --list", "Inspect .dg models in src/");
            }
        }
    }
}

fn hint(command: &str, action: &str) {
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
            Some("rs" | "rt" | "dg")
        ) || path.file_name().is_some_and(|s| s == "Cargo.toml")
            || (!help
                && path.is_dir()
                && (crate::cargo::manifest_of(path).is_some() || rattle_entry(path).is_some())))
    {
        let command = if help {
            "danger help check".into()
        } else {
            format!("danger check {}", shell_arg(name))
        };
        return format!("expected a command before the path. Try `{command}`.");
    }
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
        Some(cmd) if help => format!("unknown command `{name}`. Did you mean `danger help {cmd}`?"),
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
            Some(path) if path.is_dir() => {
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
            Some(manifest) => CargoGuide::inspect(&manifest).welcome(&manifest),
            None => {
                hint("danger new my-app", "Create a Rust project with Cargo");
                hint("danger run FILE.rs", "Compile and run a single Rust file");
                hint("danger check FILE.dg", "Explore a model locally");
                hint("danger build FILE.rt", "Compile a Rattle program for Linux");
            }
        }
        println!();
        hint("danger demo", "See a lost update and its failing schedule");
        hint("danger doctor", "Inspect your toolchain");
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
        let text = help::page(projects::alias(name)).ok_or_else(|| unknown_command(name, true))?;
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
