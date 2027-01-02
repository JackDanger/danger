//! Keep ordinary Cargo invocations byte-for-byte intact. Only normalize
//! options when a source file, model or non-Cargo backend needs our parser.
use crate::backend::Backend;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

fn looks_like_input(path: &Path) -> bool {
    path.file_name()
        .is_some_and(|v| v == "Cargo.toml" || v == "go.mod")
        || matches!(
            path.extension().and_then(|v| v.to_str()),
            Some("rs" | "rt" | "dg" | "go")
        )
        || path.join("Cargo.toml").is_file()
        || path.join("go.mod").is_file()
        || crate::cli::rattle_entry(path).is_some()
}

fn takes_value(flag: &str) -> bool {
    matches!(
        flag,
        "--manifest-path"
            | "--bin"
            | "--example"
            | "--test"
            | "--bench"
            | "--package"
            | "-p"
            | "--exclude"
            | "--features"
            | "-F"
            | "--target"
            | "--target-dir"
            | "--artifact-dir"
            | "--out-dir"
            | "--jobs"
            | "-j"
            | "--profile"
            | "--config"
            | "--color"
            | "--message-format"
            | "-Z"
            | "--lockfile-path"
            | "--crate-type"
            | "--unit-graph-format"
            | "--future-incompat-report-format"
    )
}

/// Cargo treats the first positional run argument and everything that
/// follows it as program input. Delimit that tail before help, rustup or
/// backend selection can consume any of it. A recognized Danger path is
/// still the input unless the caller selected a manifest or --cargo.
pub(crate) fn protect_program_args(args: &mut Vec<OsString>) -> Result<(), String> {
    let command = usize::from(
        args.first()
            .is_some_and(|s| s.as_encoded_bytes().starts_with(b"+")),
    );
    if !matches!(
        args.get(command).and_then(|s| s.to_str()),
        Some("run" | "r")
    ) {
        return Ok(());
    }
    let in_go = matches!(crate::cli::detect_project()?, Some(crate::cli::Project::Go(_)));
    if in_go {
        // Go run handles its own flags and package/program arguments in `go::dispatch`.
        return Ok(());
    }
    let mut input = false;
    let mut i = command + 1;
    while i < args.len() {
        let value = &args[i];
        if value == "--" || value == "-h" || value == "--help" {
            break;
        }
        if value.as_encoded_bytes().starts_with(b"-") && value != "-" {
            let word = value.to_str().unwrap_or_default();
            let (flag, inline) = word
                .split_once('=')
                .map_or((word, false), |(flag, _)| (flag, true));
            if matches!(flag, "--cargo" | "--manifest-path") {
                input = true;
            }
            if !inline
                && (takes_value(flag)
                    || matches!(
                        flag,
                        "--backend"
                            | "--target-cpu"
                            | "--libc"
                            | "-o"
                            | "--output"
                            | "--variant"
                            | "--edition"
                            | "--model"
                            | "--spec"
                            | "--module"
                            | "--explorer"
                            | "--max-states"
                            | "--checkpoint"
                            | "--resume"
                            | "--shards"
                            | "--shard"
                            | "--shard-dir"
                    ))
            {
                i += 1;
            }
        } else if !input && looks_like_input(Path::new(value)) {
            input = true;
        } else {
            if input || crate::cli::project()?.is_some() {
                args.insert(i, "--".into());
            }
            break;
        }
        i += 1;
    }
    Ok(())
}

// These short options accept attached values, e.g. -pserver. Only
// normalize them inside Danger. Cargo still receives the original argv.
fn option_parts(text: &str) -> (&str, Option<&str>) {
    for short in ["-p", "-F"] {
        if let Some(value) = text.strip_prefix(short).filter(|v| !v.is_empty()) {
            return (short, Some(value.strip_prefix('=').unwrap_or(value)));
        }
    }
    text.split_once('=')
        .map_or((text, None), |(k, v)| (k, Some(v)))
}

fn danger_options(
    args: &mut Vec<OsString>,
    project: Option<PathBuf>,
    member: Option<PathBuf>,
) -> Result<(), String> {
    let cmd = args[0].to_string_lossy().into_owned();
    let mut input = None;
    let mut package = None;
    let mut options = Vec::new();
    let mut extra = Vec::new();
    let mut iter = args.split_off(1).into_iter();
    let mut seen = std::collections::HashSet::new();
    while let Some(arg) = iter.next() {
        if arg == "--" {
            extra.extend(iter);
            break;
        }
        if !arg.as_encoded_bytes().starts_with(b"-") {
            if input.replace(arg).is_some() {
                return Err(format!("choose one input path or --manifest-path. Pass program arguments after `danger {cmd} PATH --`."));
            }
            continue;
        }
        let text = arg.to_str().ok_or("expected a UTF-8 option name")?;
        let (flag, inline) = option_parts(text);
        let flag = match flag {
            "-r" => "--release",
            "-F" => "--features",
            "-p" => "--package",
            "-v" => "--verbose",
            "-o" => "--output",
            "-w" => "--watch",
            other => other,
        };
        if !matches!(flag, "--features" | "--variant" | "--only" | "--enum" | "--export") && !seen.insert(flag.to_owned()) {
            return Err(format!("pass {flag} only once"));
        }
        match flag {
            "--manifest-path" | "--package" | "--backend" | "--codegen" | "--bin" | "--target"
            | "--target-cpu" | "--machine" | "--libc" | "--output" | "--features" | "--variant" | "--model" | "--module"
            | "--spec" | "--explorer" | "--trace" | "--max-states" | "--checkpoint" | "--resume" | "--shards" | "--shard" | "--shard-dir" | "--edition" | "--arch"
            | "--memory-model" | "--only" | "--records" | "--namespace" | "--abi" | "--prod" | "--enum" | "--check" | "--protect-specs" | "--receipt" | "--refuse" | "--emit" | "--prefix" | "--export" | "--panic" | "--tests" => {
                let value = inline
                    .map(OsString::from)
                    .or_else(|| iter.next())
                    .filter(|v| !v.is_empty() && !v.as_encoded_bytes().starts_with(b"--"))
                    .ok_or_else(|| format!("{flag} needs a value. See `danger {cmd} --help`."))?;
                match flag {
                    "--manifest-path" => {
                        if input.replace(value).is_some() {
                            return Err("choose one input path or --manifest-path".into());
                        }
                    }
                    "--package" => package = Some(value),
                    "--max-states" => {
                        if !value
                            .to_str()
                            .and_then(|v| v.parse::<usize>().ok())
                            .is_some_and(|n| n > 0)
                        {
                            return Err("--max-states needs a positive integer".into());
                        }
                        extra.push(flag.into());
                        extra.push(value);
                    }
                    "--checkpoint" | "--resume" | "--shard-dir" => {
                        extra.push(flag.into());
                        extra.push(value);
                    }
                    "--shards" => {
                        if !value
                            .to_str()
                            .and_then(|v| v.parse::<usize>().ok())
                            .is_some_and(|n| n >= 2)
                        {
                            return Err("--shards needs an integer >= 2".into());
                        }
                        extra.push(flag.into());
                        extra.push(value);
                    }
                    "--shard" => {
                        let valid = value.to_str().and_then(|v| v.split_once('/')).is_some_and(|(k, m)| {
                            matches!((k.parse::<usize>(), m.parse::<usize>()), (Ok(k), Ok(m)) if m >= 2 && k < m)
                        });
                        if !valid {
                            return Err("--shard needs K/M with M >= 2 and K < M".into());
                        }
                        extra.push(flag.into());
                        extra.push(value);
                    }
                    _ => {
                        options.push(flag.into());
                        options.push(value);
                    }
                }
            }
            "--no-liveness" if inline.is_none() => extra.push(flag.into()),
            "--allow-slow-storage" | "--no-symmetry" | "--every-failure" | "--strict-vacuity" if inline.is_none() => extra.push(flag.into()),
            "--release"
            | "--fast"
            | "--native"
            | "--lib"
            | "--verdict"
            | "--unproved"
            | "--trust-deps"
            | "--no-default-features"
            | "--all-features"
            | "--locked"
            | "--offline"
            | "--frozen"
            | "--quick"
            | "--list"
            | "--on-host"
            | "--rattle-deps"
            | "--verbose"
            | "--watch"
            | "--json"
            | "--brief"
            | "--sarif"
            | "--fine"
            | "--quiet-mir"
            | "--optimize"
            | "--synthesize-orderings"
            | "--prove"
            | "--dual-kernel"
            | "--strict"
            | "--functions"
                if inline.is_none() =>
            {
                options.push(flag.into())
            }
            _ => {
                let is_dg = input.as_ref().is_some_and(|p| p.as_encoded_bytes().ends_with(b".dg"))
                    || iter.clone().take_while(|a| a.as_os_str() != "--").any(|a| a.as_encoded_bytes().ends_with(b".dg"));
                if is_dg {
                    return Err(format!("unknown option `{text}`. See `danger {cmd} --help`."));
                }
                let hint = if matches!(cmd.as_str(), "check" | "test") {
                    format!(" For a Cargo project, omit the model options and use `danger {cmd} --cargo`.")
                } else {
                    String::new()
                };
                return Err(format!(
                    "unsupported option `{text}` for this input.{hint} See `danger {cmd} --help`."
                ));
            }
        }
    }
    if seen.contains("--unproved") && seen.contains("--verdict") {
        return Err("choose either --verdict or --unproved".into());
    }
    if ["--max-states", "--no-liveness", "--allow-slow-storage", "--no-symmetry", "--every-failure", "--strict-vacuity", "--checkpoint", "--resume", "--shards", "--shard", "--shard-dir"].iter().any(|flag| seen.contains(*flag))
        && !matches!(cmd.as_str(), "check" | "test")
    {
        return Err("--max-states, --no-liveness, --no-symmetry, --allow-slow-storage, --every-failure, --strict-vacuity, --checkpoint, --resume, --shards, --shard and --shard-dir apply to model checking only".into());
    }
    let mut file = input.map(PathBuf::from).or(project).ok_or_else(|| format!(
        "no Cargo.toml, src/main.rt or src/lib.rt found. Pass a file or a project directory. See `danger {cmd} --help`."))?;
    if let Some(name) = package {
        let manifest = super::manifest_of(&file).ok_or("--package needs a Cargo project")?;
        file = match member {
            Some(path) => path,
            None => super::metadata::member_manifest(
                &manifest,
                name.to_str().ok_or("expected a UTF-8 package name")?,
            )?,
        };
    }
    args.push(file.into_os_string());
    args.extend(options);
    if !extra.is_empty() {
        args.push("--".into());
        args.extend(extra);
    }
    Ok(())
}

// Leave ordinary Cargo invocations on the exec path. A package can have a
// model next to Rust without importing it, so only advise after Cargo fails.
// Check the top level cheaply, without running metadata or lexing a workspace.
fn sibling_model(manifest: &Path) -> Option<PathBuf> {
    let src = manifest.parent()?.join("src");
    if !src.join("main.rs").is_file() && !src.join("lib.rs").is_file() {
        return None;
    }
    std::fs::read_dir(src)
        .ok()?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|ext| ext == "dg") && p.is_file())
        .min()
}

fn mixed_cargo(args: &[OsString], model: &Path) -> Result<ExitCode, String> {
    let status = Command::new("cargo").args(args).status().map_err(|e| {
        format!("cannot run cargo: {e}. Install Rust from https://rustup.rs and put cargo on PATH.")
    })?;
    if status.code() == Some(101) {
        eprintln!(
            "\nThis package also contains {}.\nIf Cargo cannot find a .dg module, try `danger {} --backend rattle` or `--backend llvm` with the Danger fork.\nSee `danger help backends` for setup.",
            model.display(), args[0].to_string_lossy()
        );
    }
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}

/// Return early via exec on Unix, or with Cargo's status on Windows.
/// For Danger inputs the caller continues with the normalized arguments.
pub fn dispatch(args: &mut Vec<OsString>, proving: bool) -> Result<Option<ExitCode>, String> {
    let command = args[0].clone();
    let cmd = command.to_str().ok_or("expected a UTF-8 command name")?;
    if cmd == "build" && args.iter().take_while(|a| *a != "--").any(|a| a == "--contracts") {
        return super::contracts::build(&args[1..]).map(Some);
    }
    // Reserve --prove before a Cargo option can swallow it as a value or
    // force a native check. danger_options validates the entire command.
    if proving {
        if args.iter().take_while(|arg| *arg != "--").any(|arg| arg == "--cargo") {
            return Err("--cargo cannot be combined with --prove".into());
        }
        danger_options(args, crate::cli::project()?, None)?;
        return Ok(None);
    }
    let checking = matches!(cmd, "check" | "test");
    let mut danger = cmd == "emit";
    let mut force_cargo = false;
    let mut check_json = false;
    let mut message_format = false;
    let mut library = false;
    // In a mixed package the bare check/test commands discover models.
    // Cargo-only options and Rust test filters unambiguously request Cargo.
    // Explicit model options still select Danger, in either argument order.
    let mut cargo_only = false;
    let mut backend = false;
    let mut explicit_manifest = None;
    let mut packages = Vec::new();
    let mut member = None;
    let mut positional = None;
    let mut forwarded = Vec::new();
    let mut iter = args[1..].iter().peekable();
    while let Some(arg) = iter.next() {
        if arg == "--" {
            if cmd == "test"
                && iter.peek().is_some_and(|s| {
                    !matches!(
                        s.to_str(),
                        Some("--max-states" | "--no-liveness" | "--no-symmetry" | "--preemptions" | "--fine" | "--allow-slow-storage" | "--strict-vacuity" | "--checkpoint" | "--resume" | "--shards" | "--shard" | "--shard-dir")
                    )
                })
            {
                cargo_only = true;
            }
            forwarded.push(arg.clone());
            forwarded.extend(iter.cloned());
            break;
        }
        let text = arg.to_str().unwrap_or("");
        let (flag, inline) = option_parts(text);
        match flag {
            "--backend" | "--codegen" => {
                if checking {
                    return Err("--backend/--codegen selects a compiler for build or run. Use --explorer mir to explore schedules.".into());
                }
                if backend {
                    return Err("choose only one --backend/--codegen".into());
                }
                backend = true;
                let value = inline
                    .or_else(|| iter.next()?.to_str())
                    .ok_or("--backend/--codegen needs native, native-o3, llvm, rustc or go")?;
                danger |= Backend::parse(value)? != Backend::Rustc;
                continue;
            }
            "--fast" | "--native" if inline.is_none() => {
                if checking {
                    return Err(format!("{flag} applies to build or run, not {cmd}."));
                }
                danger = true;
                break;
            }
            // A report format alone must not select a different checker.
            // Leave args intact so a source or model still sees --json.
            "--json" | "--brief" if cmd == "check" && inline.is_none() => {
                if check_json {
                    return Err("pass --json or --brief only once".into());
                }
                check_json = true;
                continue;
            }
            "--cargo" if inline.is_none() => {
                force_cargo = true;
                continue;
            }
            "--unproved" | "--verdict" | "--trust-deps" | "--target-cpu" | "--machine" | "--variant"
            | "--model" | "-o" | "--output" | "-w" | "--watch" | "--module" | "--explorer" | "--spec" | "--fine"
            | "--quick" | "--list" | "--max-states" | "--no-liveness" | "--no-symmetry" | "--allow-slow-storage" | "--strict-vacuity" | "--checkpoint" | "--resume" | "--shards" | "--shard" | "--shard-dir" | "--edition" | "--json" | "--brief"
            | "--on-host" | "--rattle-deps" | "--arch" | "--memory-model" | "--strict"
            | "--optimize" | "--synthesize-orderings" => {
                danger = true;
                // Our parser will handle all remaining options and their values.
                break;
            }
            _ if takes_value(flag) => {
                if cmd == "check"
                    && inline.is_none()
                    && iter.peek().is_some_and(|next| *next == "--json")
                {
                    return Err(format!(
                        "{flag} needs a value before --json. See `danger check --help`."
                    ));
                }
                message_format |= flag == "--message-format";
                cargo_only |= !matches!(
                    flag,
                    "--manifest-path" | "--bin" | "--package" | "-p" | "--features" | "-F"
                );
                forwarded.push(arg.clone());
                let value = inline.map(OsString::from).or_else(|| {
                    let value = iter.next()?;
                    forwarded.push(value.clone());
                    Some(value.clone())
                });
                if flag == "--manifest-path" {
                    explicit_manifest = value.map(PathBuf::from);
                } else if matches!(flag, "-p" | "--package") {
                    packages.push(value);
                }
                continue;
            }
            _ if !arg.as_encoded_bytes().starts_with(b"-")
                && (cmd != "test" || looks_like_input(Path::new(arg))) =>
            {
                let Some(manifest) = super::manifest_of(Path::new(arg)) else {
                    danger = true;
                    break;
                };
                positional = Some(manifest.clone());
                forwarded.push("--manifest-path".into());
                forwarded.push(manifest.into_os_string());
                continue;
            }
            _ => {
                library |= flag == "--lib";
                cargo_only |= !matches!(
                    flag,
                    "--lib" | "--release" | "-r" | "--verbose" | "-v" | "--no-default-features"
                );
            }
        }
        forwarded.push(arg.clone());
    }
    if force_cargo && danger {
        return Err(
            "--cargo cannot be combined with a source file or model and backend options".into(),
        );
    }
    let explicit = positional.as_ref().or(explicit_manifest.as_ref());
    let project = if explicit.is_none() {
        crate::cli::project()?
    } else {
        None
    };
    let selected = explicit.or(project.as_ref());
    if !force_cargo && !danger {
        if let Some(path) = selected {
            if path.is_dir() && crate::cli::rattle_entry(path).is_some() {
                danger = true;
            } else if let Some(dir) = path.parent() {
                if checking {
                    // A single -p selects the package whose models matter,
                    // even from a virtual root. Cargo owns globs, multiple
                    // packages, unknown package specs and Cargo-only flags.
                    if !cargo_only {
                        let scope = match packages.as_slice() {
                            [] => Some(dir),
                            [Some(name)] => {
                                member = name
                                    .to_str()
                                    .and_then(|n| super::metadata::member_manifest(path, n).ok());
                                member.as_deref().and_then(Path::parent)
                            }
                            _ => None,
                        };
                        if let Some(package_dir) = scope {
                            danger = !super::discover_models(package_dir, true)?.is_empty();
                        }
                    }
                } else if cmd == "build"
                    && !backend
                    && !cargo_only
                    && packages.is_empty()
                    && std::fs::read_to_string(path)
                        .is_ok_and(|s| s.contains("[package.metadata.danger.rattle]"))
                    && crate::backend::BuildHost::choose().is_ok()
                {
                    danger = true;
                } else if positional.is_some() && !super::dg_modules(dir)?.is_empty() {
                    // An explicit mixed package must not silently drop its .dg modules.
                    super::metadata::ensure_shared_roots(path)?;
                }
            }
        } else if args.len() == 1 {
            return Err(format!("no Cargo.toml, src/main.rt or src/lib.rt found. Pass a file or project directory. See `danger {cmd} --help`."));
        }
    }
    if danger {
        danger_options(args, project, member)?;
        return Ok(None);
    }
    let explain = !checking
        && !force_cargo
        && !backend
        && !forwarded.iter().take_while(|a| *a != "--").any(|v| {
            let bytes = v.as_encoded_bytes();
            v == "--quiet"
                || bytes.starts_with(b"--message-format")
                || (bytes.starts_with(b"-") && !bytes.starts_with(b"--") && bytes.contains(&b'q'))
        });
    forwarded.insert(0, command);
    if check_json {
        if message_format {
            return Err("choose --json for one Danger result or --message-format=json for Cargo’s message stream".into());
        }
        let manifest = selected.ok_or("no Cargo.toml, src/main.rt or src/lib.rt found. Pass a file or project directory. See `danger check --help`.")?;
        let output = Command::new("cargo").args(&forwarded).output().map_err(|e| {
            format!("cannot run cargo: {e}. Install Rust from https://rustup.rs and put cargo on PATH.")
        })?;
        return Ok(Some(crate::cli::report::cargo_check(
            manifest, library, output,
        )));
    }
    // Keep Cargo's native protocol for flags, quiet output, machine
    // formats and --cargo. A first bare check deserves an explicit scope.
    if forwarded[0] == "check"
        && !force_cargo
        && (args.len() == 1 || (args.len() == 2 && positional.is_some()))
    {
        if let Some(path) = selected {
            let guide = crate::cli::CargoGuide::manifest(path);
            let status = Command::new("cargo").args(&forwarded).status().map_err(|e| {
                format!("cannot run cargo: {e}. Install Rust from https://rustup.rs and put cargo on PATH. You can run `danger demo` without Rust.")
            })?;
            if status.success() {
                guide.after_cargo(path);
            } else {
                eprintln!("\nCargo could not finish the Rust type check. No thread schedules were checked.");
                if let Some(command) = &guide.submodule_hint {
                    eprintln!("Fetch the missing path dependencies, then retry `danger check`.\n  {command}");
                }
            }
            return Ok(Some(ExitCode::from(status.code().unwrap_or(1) as u8)));
        }
    }
    // Default `danger build` on Cargo packages to Danger-native LLVM.
    // Virtual workspaces have no root package for the single-package LLVM driver.
    // Only if it errors do we print a command to fall back to rustc.
    if !force_cargo
        && !backend
        && !cargo_only
        && forwarded[0] == "build"
        && packages.is_empty()
        && !forwarded.iter().any(|v| v == "--workspace" || v == "--all")
        && selected.is_some()
    {
        if selected.is_some_and(|p| crate::cli::CargoGuide::manifest(p).is_virtual_root()) {
            if explain {
                eprintln!(
                    "note: virtual workspace; building with cargo. Use `danger build -p <package> --backend llvm` to target one member."
                );
            }
        } else {
            args.push("--backend".into());
            args.push("llvm".into());
            danger_options(args, project, member)?;
            return Ok(None);
        }
    }
    if explain && positional.is_none() {
        if let Some(model) = selected.and_then(|p| sibling_model(p)) {
            return mixed_cargo(&forwarded, &model).map(Some);
        }
    }
    crate::cli::projects::cargo(&forwarded).map(Some)
}

#[cfg(test)]
mod model_option_tests {
    use super::*;

    fn parsed(argv: &[&str]) -> Result<Vec<String>, String> {
        let mut args: Vec<OsString> = argv.iter().map(OsString::from).collect();
        danger_options(&mut args, None, None)?;
        Ok(args.into_iter().map(|a| a.to_string_lossy().into_owned()).collect())
    }

    #[test]
    fn model_options_parse_identically_in_any_order() {
        let orders = [
            vec!["check", "m.dg", "--model", "small", "--spec", "S", "--no-liveness", "--max-states", "10"],
            vec!["check", "m.dg", "--max-states", "10", "--no-liveness", "--model", "small", "--spec", "S"],
            vec!["check", "--no-liveness", "--spec", "S", "--model=small", "m.dg", "--max-states=10"],
            vec!["check", "--max-states", "10", "--model", "small", "--no-liveness", "--spec", "S", "m.dg"],
        ];
        for argv in orders {
            let out = parsed(&argv).unwrap_or_else(|e| panic!("{argv:?}: {e}"));
            assert!(out.windows(2).any(|w| w == ["--model", "small"]), "{argv:?} -> {out:?}");
            assert!(out.windows(2).any(|w| w == ["--spec", "S"]), "{argv:?} -> {out:?}");
            assert!(out.contains(&"--no-liveness".to_owned()), "{argv:?} -> {out:?}");
            assert!(out.windows(2).any(|w| w == ["--max-states", "10"]), "{argv:?} -> {out:?}");
        }
    }

    #[test]
    fn unknown_option_on_dg_file_has_no_cargo_hint() {
        let err = parsed(&["check", "m.dg", "--invariant"]).unwrap_err();
        assert!(err.contains("unknown option `--invariant`"), "{err}");
        assert!(!err.contains("Cargo"), "{err}");

        let err_before = parsed(&["check", "--invariant", "m.dg"]).unwrap_err();
        assert!(err_before.contains("unknown option `--invariant`"), "{err_before}");
        assert!(!err_before.contains("Cargo"), "{err_before}");

        let cargo_err = parsed(&["check", "Cargo.toml", "--invariant"]).unwrap_err();
        assert!(cargo_err.contains("Cargo project"), "{cargo_err}");
    }
}
