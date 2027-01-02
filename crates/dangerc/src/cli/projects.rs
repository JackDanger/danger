//! Preserve OS arguments through Cargo and rustup, including non-Unicode paths.
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, ExitCode};

pub(super) const CARGO_COMMANDS: &[&str] = &[
    "add", "bench", "clean", "clippy", "doc", "fetch", "fix", "fmt", "metadata", "remove", "rustc",
    "tree", "update",
];

pub(super) const ALIASES: &[(&str, &str)] = &[
    ("b", "build"),
    ("c", "check"),
    ("r", "run"),
    ("t", "test"),
    ("d", "doc"),
];

pub(super) fn alias(name: &str) -> &str {
    ALIASES
        .iter()
        .find(|(short, _)| *short == name)
        .map_or(name, |(_, full)| *full)
}

pub(crate) fn cargo(args: &[OsString]) -> Result<ExitCode, String> {
    launch(Command::new("cargo").args(args), "cargo")
}

// Only commands the caller explicitly selects are handed to Cargo. A typo
// in a Danger command can never invoke an unrelated installed Cargo plugin.
pub(crate) fn route(args: &mut Vec<OsString>) -> Result<Option<ExitCode>, String> {
    if let Some(choice) = args
        .first()
        .and_then(|a| a.to_str())
        .and_then(|s| s.strip_prefix('+'))
    {
        if choice.is_empty()
            || choice.starts_with('-')
            || args
                .get(1)
                .is_some_and(|v| v.as_encoded_bytes().starts_with(b"+"))
        {
            return Err("choose one Rust toolchain, for example `danger +stable build`".into());
        }
        let help = !matches!(args.get(1).and_then(|a| a.to_str()), Some("cargo"))
            && args[1..]
                .iter()
                .take_while(|v| *v != "--")
                .any(|v| v == "-h" || v == "--help");
        if !help
            && !matches!(
                args.get(1).and_then(|x| x.to_str()),
                Some("help" | "version" | "-V" | "--version")
            )
        {
            let exe = std::env::current_exe().map_err(|e| format!("cannot locate danger: {e}"))?;
            return launch(
                Command::new("rustup")
                    .arg("run")
                    .arg(choice)
                    .arg(exe)
                    .args(&args[1..]),
                "rustup",
            )
            .map(Some);
        }
        args.remove(0);
    }
    let Some(first) = args.first().and_then(|v| v.to_str()) else {
        return Ok(None);
    };
    if first != alias(first) {
        args[0] = alias(first).into();
    }
    let cmd = args[0].to_str().unwrap_or_default();
    let options = &args[1..];
    let flags = || options.iter().take_while(|v| *v != "--");
    let help = flags().any(|v| v == "-h" || v == "--help");
    if cmd == "fast" && !help {
        let has_backend = flags().any(|v| {
            v.to_str().is_some_and(|s| {
                s == "--backend"
                    || s.starts_with("--backend=")
                    || s == "--codegen"
                    || s.starts_with("--codegen=")
                    || s == "--fast"
            })
        });
        args[0] = "build".into();
        if !has_backend {
            args.insert(1, "--fast".into());
        }
        return Ok(None);
    }
    match cmd {
        "cargo" if !options.is_empty() && !(options.len() == 1 && help) => cargo(options).map(Some),
        "cargo" if options.is_empty() => {
            println!("{}", super::help::page("cargo").unwrap());
            Ok(Some(ExitCode::SUCCESS))
        }
        "new" | "init" if !help => {
            if flags().any(|v| v == "--rattle") {
                create_rattle(cmd, options)?;
                Ok(Some(ExitCode::SUCCESS))
            } else if flags().any(|v| {
                v.to_str()
                    .is_some_and(|s| s == "--model" || s.starts_with("--model="))
            }) {
                create_model(cmd, options)?;
                Ok(Some(ExitCode::SUCCESS))
            } else {
                cargo(args).map(Some)
            }
        }
        "help"
            if options.len() == 1
                && options[0]
                    .to_str()
                    .is_some_and(|s| CARGO_COMMANDS.contains(&alias(s))) =>
        {
            cargo(args).map(Some)
        }
        _ if CARGO_COMMANDS.contains(&cmd) => cargo(args).map(Some),
        _ => Ok(None),
    }
}

// Keep exit codes, terminal control, Ctrl-C and pipes intact on Unix.
fn launch(command: &mut Command, tool: &str) -> Result<ExitCode, String> {
    let missing = |e: std::io::Error| {
        format!(
            "cannot run {tool}: {e}. Install Rust from https://rustup.rs and put {tool} on PATH."
        )
    };
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // The lifeline's write end closes at the exec, so a checker under the new program would
        // stop at once.
        command.env_remove(danger_rt::lifeline::VAR);
        Err(missing(command.exec()))
    }
    #[cfg(not(unix))]
    {
        let status = command.status().map_err(missing)?;
        Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
    }
}

/// Prefer instructions that execute locally when the host can run the built artifact.
pub(super) fn rattle_run() -> &'static str {
    let runner = std::env::var_os("DANGER_RUNNER").is_some_and(|v| !v.is_empty());
    let local_native = cfg!(all(target_os = "linux", target_arch = "x86_64"))
        || (crate::backend::BuildHost::is_local()
            && (cfg!(all(target_os = "macos", target_arch = "aarch64"))
                || crate::backend::BuildHost::is_aarch64_linux()));
    if runner || local_native {
        "danger run"
    } else {
        "danger run --on-host"
    }
}

const MODEL_TEMPLATE: &str = "\
// A single reusable slot. The producer waits until the consumer has emptied it.
param ITEMS: u64 = 200_000;
model { ITEMS = 2; }
variant publish_early;
shared ready: bool = false;
shared slot: u64 = 0;

proc producer {
    for i in 0..ITEMS {
        let _ = load ready until |full| !full;
        if publish_early { store ready = true; }
        store slot = i;
        if !publish_early { store ready = true; }
    }
}

proc consumer {
    let mut received: u64 = 0;
    while received < ITEMS {
        let _ = load ready until |full| full;
        let value = load slot;
        aux { assert!(value == received, \"expected {received}, received {value}\"); }
        store ready = false;
        received += 1;
    }
    log!(\"received {received}\");
}

invariant everything_arrives: !consumer[0].done() || consumer[0].received == ITEMS;
// A full slot holds the item that the consumer wants next.
invariant slot_is_next: !ready || slot == consumer[0].received;
property handoff_ends: eventually consumer[0].done();

expect [] => pass;
expect [publish_early] => violates slot_is_next;
";

fn valid_model_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn create_model(cmd: &str, options: &[OsString]) -> Result<(), String> {
    let mut name: Option<String> = None;
    let mut dir = Path::new(".");
    let mut go_mode = false;
    let mut idx = 0;
    while idx < options.len() {
        let Some(arg) = options[idx].to_str() else {
            return Err(format!("invalid UTF-8 argument for `danger {cmd} --model`"));
        };
        if arg == "--go" {
            go_mode = true;
        } else if let Some(val) = arg.strip_prefix("--model=") {
            if name.replace(val.to_string()).is_some() {
                return Err("pass only one model name".into());
            }
        } else if arg == "--model" {
            if let Some(next) = options.get(idx + 1).and_then(|v| v.to_str()) {
                if !next.starts_with('-') && name.is_none() {
                    name = Some(next.to_string());
                    idx += 1;
                }
            }
        } else if arg.starts_with('-') {
            return Err(format!(
                "unknown option `{arg}` for `danger {cmd} --model [--go] [NAME]`"
            ));
        } else if name.is_none() {
            name = Some(arg.to_string());
        } else if dir == Path::new(".") {
            dir = Path::new(arg);
        } else {
            return Err(format!("usage: danger {cmd} --model [--go] [NAME]"));
        }
        idx += 1;
    }
    let raw = name.as_deref().unwrap_or("handoff");
    let stem = raw.strip_suffix(".dg").unwrap_or(raw);
    if !valid_model_name(stem) {
        return Err(format!(
            "invalid model name `{raw}`: use ASCII letters, digits, and underscores (starting with a letter or `_`)"
        ));
    }
    if !dir.is_dir() {
        return Err(format!(
            "`{}` is not a folder: to create {stem}.dg there, make the folder first; for a model of another name, write `danger {cmd} --model NAME`",
            dir.display()
        ));
    }
    let in_go_module = go_mode || (dir.join("go.mod").is_file() && !dir.join("Cargo.toml").is_file());
    let file = if !in_go_module && (dir.join("Cargo.toml").is_file() || dir.join("src").is_dir()) {
        let src = dir.join("src");
        fs::create_dir_all(&src).map_err(|e| format!("cannot create {}: {e}", src.display()))?;
        src.join(format!("{stem}.dg"))
    } else {
        dir.join(format!("{stem}.dg"))
    };
    fs::File::create_new(&file)
        .and_then(|mut out| out.write_all(MODEL_TEMPLATE.as_bytes()))
        .map_err(|e| format!("cannot create {}: {e}", file.display()))?;
    if in_go_module {
        let go_fn = crate::go::emit::pascal_case(stem);
        eprintln!(
            "Created {}\n\nCall Run{go_fn}() directly from sibling Go files, and verify or build via clean `-overlay`:\n  danger check\n  danger test\n  danger build",
            file.display()
        );
    } else {
        eprintln!(
            "Created {}\n\nCheck this model locally (no Rattle required):\n  danger test {}\n  danger check {} --variant publish_early\n  danger audit {}\n  danger prove {}",
            file.display(),
            file.display(),
            file.display(),
            file.display(),
            file.display()
        );
    }
    Ok(())
}

fn create_rattle(cmd: &str, options: &[OsString]) -> Result<(), String> {
    let mut dest = None;
    let mut kind = None;
    let mut flags = true;
    for v in options {
        if flags && v == "--" {
            flags = false;
        } else if flags && v == "--rattle" {
            continue;
        } else if flags && (v == "--lib" || v == "--bin") {
            if kind.replace(v == "--lib").is_some() {
                return Err("choose one of --bin or --lib for a Rattle project".into());
            }
        } else if (flags && v.as_encoded_bytes().starts_with(b"-"))
            || dest.replace(v.as_os_str()).is_some()
        {
            return Err(format!(
                "choose a single directory. See `danger {cmd} --help`."
            ));
        }
    }
    let dir = Path::new(match (cmd, dest) {
        (_, Some(v)) if !v.is_empty() => v,
        ("init", None) => OsStr::new("."),
        _ => return Err("pass a directory, for example `danger new --rattle my-app`".into()),
    });
    if cmd == "new" {
        if let Some(parent) = dir.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
        }
        fs::create_dir(dir).map_err(|e| {
            if e.kind() == std::io::ErrorKind::AlreadyExists {
                format!(
                    "{} already exists. Try `danger init --rattle` inside an empty directory.",
                    dir.display()
                )
            } else {
                format!("cannot create {}: {e}", dir.display())
            }
        })?;
    }
    if ["Cargo.toml", "src/main.rs", "src/lib.rs"]
        .iter()
        .any(|name| dir.join(name).exists())
    {
        return Err(format!(
            "{} already contains a Rust project. Choose a separate directory.",
            dir.display()
        ));
    }
    let src = dir.join("src");
    if src.is_symlink() {
        return Err(format!(
            "{} is a symlink. Choose a fresh directory.",
            src.display()
        ));
    }
    fs::create_dir_all(&src).map_err(|e| format!("cannot create {}: {e}", src.display()))?;
    let (entry, source, next) = if kind == Some(true) {
        (
            "lib.rt",
            "pub fn answer() -> u32 {\n    42\n}\n",
            "danger build --lib",
        )
    } else {
        (
            "main.rt",
            "fn main() {\n    println!(\"Hello from Rattle!\");\n}\n",
            rattle_run(),
        )
    };
    let file = src.join(entry);
    fs::File::create_new(&file)
        .and_then(|mut out| out.write_all(source.as_bytes()))
        .map_err(|e| format!("cannot create {}: {e}", file.display()))?;
    let check = if kind == Some(true) {
        "danger check --lib"
    } else {
        "danger check"
    };
    eprintln!(
        "Created {}\n\nFrom the project directory, run\n  danger doctor --probe\n  {next}\n  {check}",
        file.display()
    );
    if crate::backend::BuildHost::choose().is_err() {
        eprintln!("\nSet up a Linux compiler first with `danger help backends`.");
    }
    Ok(())
}

/// A common first attempt is "danger run src/main.rs". Preserve rustc's
/// diagnostics and explain how to load the package's dependencies instead.
pub(crate) fn standalone_error(error: String, path: &Path, command: &str) -> String {
    let manifest = path
        .ancestors()
        .skip(1)
        .take_while(|p| !p.join("Cargo.toml").exists())
        .find(|p| p.file_name().is_some_and(|name| name == "src"))
        .and_then(Path::parent)
        .and_then(crate::cargo::manifest_of);
    match manifest {
        Some(file) => format!(
            "{error}\n  A .rs path compiles one file without Cargo dependencies. Try `danger {command}` from the directory containing {}.",
            file.display()
        ),
        None => error,
    }
}
