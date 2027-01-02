//! Command drivers for `danger check/test/build/run/emit` on Go modules, files, and `--go` `.dg` targets.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::backend::Backend;
use crate::cargo::json::Json;
use crate::cli::quoted;
use crate::cli::report::{Case, Outcome};
use crate::home::Home;
use crate::{search, suite, Invocation, Source};

use super::{
    build_overlay, compile_dg_to_go, dg_files, ensure_go_checker, has_root_go_or_dg_files,
    module_name, normalize_go_check_target, vet,
};

pub(super) fn takes_danger_value(flag: &str) -> bool {
    matches!(
        flag,
        "--variant"
            | "--model"
            | "--spec"
            | "--module"
            | "--explorer"
            | "--arch"
            | "--max-states"
            | "--output"
            | "-o"
            | "--entry"
            | "--backend"
            | "--target"
            | "--target-cpu"
            | "--edition"
            | "--manifest-path"
            | "--package"
            | "-p"
            | "--bin"
            | "--features"
            | "-F"
            | "-tags"
            | "-run"
            | "-count"
            | "-ldflags"
            | "-gcflags"
            | "-toolexec"
            | "--toolexec"
    )
}

/// `danger emit --go FILE.dg [--variant NAME] [-o PATH]`
pub(super) fn drive_emit_go(args: &[OsString]) -> Result<ExitCode, String> {
    let mut file: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut variants: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let s = args[i].to_str().ok_or("arguments must be UTF-8")?;
        match s {
            "--go" | "--backend=go" => {}
            "--backend" => {
                let next = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--backend needs a name")?;
                if next != "go" {
                    return Err(format!("unexpected --backend {next} for `danger emit --go`"));
                }
                i += 1;
            }
            "--variant" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--variant takes a name")?;
                variants.push(v.to_string());
                i += 1;
            }
            "-o" | "--output" => {
                let p = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--output takes a path")?;
                output = Some(PathBuf::from(p));
                i += 1;
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option `{other}` for `danger emit --go`"));
            }
            other => {
                if file.replace(PathBuf::from(other)).is_some() {
                    return Err("`danger emit --go` takes one .dg source file".into());
                }
            }
        }
        i += 1;
    }
    let file = file.ok_or("pass a .dg file: `danger emit --go FILE.dg`")?;
    if !file.is_file() {
        return Err(format!("cannot find {}", file.display()));
    }
    let code = compile_dg_to_go(&file, "main", &variants, true)?;
    let dest = match output {
        Some(p) => {
            if let Some(parent) = p.parent().filter(|d| !d.as_os_str().is_empty()) {
                std::fs::create_dir_all(parent)
                    .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
            }
            std::fs::write(&p, &code)
                .map_err(|e| format!("cannot write {}: {e}", p.display()))?;
            p
        }
        None => {
            let home = Home::find()?;
            let stem = file
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("model");
            let key = crate::home::source_key(&file);
            let dir = home.work.join("go-emit").join(format!("{stem}-{key}"));
            std::fs::create_dir_all(&dir)
                .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
            let p = dir.join(format!("{stem}.go"));
            crate::write_if_changed(&p, &code)?;
            p
        }
    };
    println!("{}", dest.display());
    Ok(ExitCode::SUCCESS)
}

/// `danger build FILE.dg --backend go` / `danger run FILE.dg --backend go`
pub(super) fn drive_dg_go_backend(cmd: &str, args: &[OsString]) -> Result<ExitCode, String> {
    let mut file: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut variants: Vec<String> = Vec::new();
    let mut verbose = false;
    let mut passthrough: Vec<OsString> = Vec::new();
    let mut go_flags: Vec<OsString> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        if args[i] == "--" {
            passthrough.extend_from_slice(&args[i + 1..]);
            break;
        }
        let s = args[i].to_str().unwrap_or("");
        match s {
            "--go" | "--backend=go" | "--release" | "-r" => {}
            "--backend" => {
                i += 1;
            }
            "--verbose" | "-v" => verbose = true,
            "--variant" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--variant takes a name")?;
                variants.push(v.to_string());
                i += 1;
            }
            "-o" | "--output" => {
                let p = args.get(i + 1).ok_or("--output takes a path")?;
                output = Some(PathBuf::from(p));
                i += 1;
            }
            other if other.starts_with('-') => {
                go_flags.push(args[i].clone());
                if matches!(other, "-tags" | "-ldflags" | "-gcflags") {
                    if let Some(v) = args.get(i + 1) {
                        go_flags.push(v.clone());
                        i += 1;
                    }
                }
            }
            other => {
                if file.is_none() && Path::new(other).extension().is_some_and(|e| e == "dg") {
                    file = Some(PathBuf::from(other));
                } else {
                    passthrough.push(args[i].clone());
                }
            }
        }
        i += 1;
    }

    let file = file.ok_or("pass a .dg file")?;
    if !file.is_file() {
        return Err(format!("cannot find {}", file.display()));
    }
    let home = Home::find()?;
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("model");
    let key = crate::home::source_key(&file);
    let build_dir = home.work.join("go-build").join(format!("{stem}-{key}"));
    std::fs::create_dir_all(&build_dir)
        .map_err(|e| format!("cannot create {}: {e}", build_dir.display()))?;

    let go_code = compile_dg_to_go(&file, "main", &variants, true)?;
    let go_src = build_dir.join(format!("{stem}.go"));
    crate::write_if_changed(&go_src, &go_code)?;
    let go_mod = build_dir.join("go.mod");
    crate::write_if_changed(&go_mod, &format!("module danger_{stem}\n\ngo 1.21\n"))?;

    let bin = output.unwrap_or_else(|| {
        let var_suffix: String = variants.iter().map(|v| format!("+{v}")).collect();
        let exe_suffix = if std::env::var("GOOS").ok().as_deref() == Some("windows") {
            ".exe"
        } else if std::env::var("GOOS").is_ok() {
            ""
        } else {
            std::env::consts::EXE_SUFFIX
        };
        build_dir.join(format!("{stem}{var_suffix}-go{exe_suffix}"))
    });
    if let Some(p) = bin.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(p)
            .map_err(|e| format!("cannot create {}: {e}", p.display()))?;
    }
    let abs_bin = std::path::absolute(&bin).unwrap_or_else(|_| bin.clone());

    let started = Instant::now();
    let status = Command::new("go")
        .arg("build")
        .args(&go_flags)
        .arg("-o")
        .arg(&abs_bin)
        .arg(&go_src)
        .current_dir(&build_dir)
        .status()
        .map_err(|e| format!("cannot run `go build`: {e}. Install Go from https://go.dev/dl/."))?;
    if !status.success() {
        return Err(format!(
            "go build failed for {} (generated Go at {})",
            file.display(),
            go_src.display()
        ));
    }
    if verbose {
        eprintln!(
            "danger: go back end {:.2} s",
            started.elapsed().as_secs_f64()
        );
    }

    if cmd == "build" {
        println!("{}", bin.display());
        return Ok(ExitCode::SUCCESS);
    }
    let run_status = Command::new(&abs_bin)
        .args(&passthrough)
        .status()
        .map_err(|e| format!("cannot run {}: {e}", abs_bin.display()))?;
    Ok(ExitCode::from(run_status.code().unwrap_or(1) as u8))
}

/// Handles `danger check|build|run|test FILE.go ...`
pub(super) fn drive_go_file(cmd: &str, file: &Path, args: &[OsString]) -> Result<ExitCode, String> {
    if !file.is_file() {
        return Err(format!("cannot find {}", file.display()));
    }
    match cmd {
        "check" => {
            let mut checker_args: Vec<OsString> = Vec::new();
            let mut verbose = false;
            let mut i = 0;
            while i < args.len() {
                if args[i] == "--" {
                    checker_args.extend_from_slice(&args[i + 1..]);
                    break;
                }
                let s = args[i].to_str().unwrap_or("");
                if s == "--go" {
                    // consumed
                } else if s == "--verbose" || s == "-v" {
                    verbose = true;
                    checker_args.push("--verbose".into());
                } else if s == "--json" {
                    checker_args.push("--json".into());
                } else if s == "--max-states" || s == "--entry" {
                    checker_args.push(args[i].clone());
                    if let Some(v) = args.get(i + 1) {
                        checker_args.push(v.clone());
                        i += 1;
                    }
                } else if s.starts_with("--max-states=") || s.starts_with("--entry=") {
                    checker_args.push(args[i].clone());
                } else if Path::new(s) == file {
                    // added at end
                } else if s.starts_with('-') {
                    return Err(format!("unknown option `{s}` for `danger check {}`", file.display()));
                }
                i += 1;
            }
            let checker = ensure_go_checker(verbose)?;
            let status = danger_rt::lifeline::status(Command::new(&checker).args(&checker_args).arg(file))
                .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
            Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
        }
        "build" => {
            let mut go_args: Vec<OsString> = vec!["build".into()];
            let mut i = 0;
            while i < args.len() {
                let s = args[i].to_str().unwrap_or("");
                if s == "--go" || s == "--backend=go" {
                    i += 1;
                    continue;
                }
                if s == "--backend" {
                    i += 2;
                    continue;
                }
                if s == "--output" {
                    go_args.push("-o".into());
                    if let Some(v) = args.get(i + 1) {
                        go_args.push(v.clone());
                        i += 1;
                    }
                } else if Path::new(s) != file {
                    go_args.push(args[i].clone());
                }
                i += 1;
            }
            go_args.push(file.as_os_str().to_os_string());
            run_go_command(&go_args, None)
        }
        "run" => {
            let mut go_args: Vec<OsString> = vec!["run".into()];
            let mut prog_args: Vec<OsString> = Vec::new();
            let mut after_sep = false;
            let mut i = 0;
            while i < args.len() {
                if !after_sep && args[i] == "--" {
                    after_sep = true;
                    i += 1;
                    continue;
                }
                if after_sep {
                    prog_args.push(args[i].clone());
                    i += 1;
                    continue;
                }
                let s = args[i].to_str().unwrap_or("");
                if s == "--go" || s == "--backend=go" {
                    i += 1;
                    continue;
                }
                if s == "--backend" {
                    i += 2;
                    continue;
                }
                if Path::new(s) != file {
                    go_args.push(args[i].clone());
                }
                i += 1;
            }
            go_args.push(file.as_os_str().to_os_string());
            go_args.extend(prog_args);
            run_go_command(&go_args, None)
        }
        "test" => {
            let mut go_args: Vec<OsString> = vec!["test".into()];
            for a in args {
                if a != "--go" && Path::new(a) != file {
                    go_args.push(a.clone());
                }
            }
            go_args.push(file.as_os_str().to_os_string());
            run_go_command(&go_args, None)
        }
        _ => Err(format!("unsupported command `danger {cmd}` for .go file")),
    }
}

/// Handles `danger check|build|run|test DIR` for a standalone Go directory without `go.mod`.
pub(super) fn drive_go_dir(cmd: &str, dir: &Path, args: &[OsString]) -> Result<ExitCode, String> {
    let abs_dir = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
    match cmd {
        "check" => {
            let mut checker_args: Vec<OsString> = Vec::new();
            let mut verbose = false;
            let mut i = 0;
            while i < args.len() {
                if args[i] == "--" {
                    checker_args.extend_from_slice(&args[i + 1..]);
                    break;
                }
                let s = args[i].to_str().unwrap_or("");
                if s == "--go" {
                    // consumed
                } else if s == "--verbose" || s == "-v" {
                    verbose = true;
                    checker_args.push("--verbose".into());
                } else if s == "--json" {
                    checker_args.push("--json".into());
                } else if s == "--max-states" || s == "--entry" {
                    checker_args.push(args[i].clone());
                    if let Some(v) = args.get(i + 1) {
                        checker_args.push(v.clone());
                        i += 1;
                    }
                } else if s.starts_with("--max-states=") || s.starts_with("--entry=") {
                    checker_args.push(args[i].clone());
                } else if Path::new(s) == dir
                    || Path::new(s).canonicalize().ok().is_some_and(|c| c == abs_dir)
                {
                    // passed at end
                } else if s.starts_with('-') {
                    return Err(format!("unknown option `{s}` for `danger check {}`", dir.display()));
                }
                i += 1;
            }
            let checker = ensure_go_checker(verbose)?;
            let status = danger_rt::lifeline::status(Command::new(&checker).args(&checker_args).arg(&abs_dir))
                .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
            Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
        }
        "build" | "run" | "test" => {
            let mut go_args: Vec<OsString> = vec![cmd.into()];
            let mut prog_args: Vec<OsString> = Vec::new();
            let mut after_sep = false;
            let mut i = 0;
            while i < args.len() {
                if !after_sep && args[i] == "--" {
                    after_sep = true;
                    i += 1;
                    continue;
                }
                if after_sep {
                    prog_args.push(args[i].clone());
                    i += 1;
                    continue;
                }
                let s = args[i].to_str().unwrap_or("");
                if matches!(s, "--go" | "--backend=go" | "--release" | "-r") {
                    i += 1;
                    continue;
                }
                if s == "--backend" {
                    i += 2;
                    continue;
                }
                if s == "--output" || s == "-o" {
                    go_args.push("-o".into());
                    if let Some(v) = args.get(i + 1) {
                        let out = Path::new(v);
                        let resolved = std::path::absolute(out).unwrap_or_else(|_| out.to_path_buf());
                        go_args.push(resolved.into_os_string());
                        i += 1;
                    }
                } else if let Some(val) = s.strip_prefix("-o=") {
                    let out = Path::new(val);
                    let resolved = std::path::absolute(out).unwrap_or_else(|_| out.to_path_buf());
                    go_args.push(format!("-o={}", resolved.display()).into());
                } else if Path::new(s) == dir
                    || Path::new(s).canonicalize().ok().is_some_and(|c| c == abs_dir)
                {
                    // replaced with "."
                } else {
                    go_args.push(args[i].clone());
                }
                i += 1;
            }
            let mut files: Vec<OsString> = std::fs::read_dir(&abs_dir)
                .map_err(|e| format!("cannot read {}: {e}", abs_dir.display()))?
                .flatten()
                .filter_map(|e| {
                    let ft = e.file_type().ok()?;
                    if !ft.is_file() {
                        return None;
                    }
                    let name = e.file_name();
                    let s = name.to_str()?;
                    if !s.ends_with(".go") || s.ends_with("_dg.go") {
                        return None;
                    }
                    if cmd != "test" && s.ends_with("_test.go") {
                        return None;
                    }
                    Some(name)
                })
                .collect();
            files.sort();
            if files.is_empty() {
                go_args.push(".".into());
            } else {
                go_args.extend(files);
            }
            go_args.extend(prog_args);
            run_go_command(&go_args, Some(&abs_dir))
        }
        _ => Err(format!("unsupported command `danger {cmd}` for Go directory")),
    }
}

/// Handles `danger build|run|test|check` inside a Go module (`go.mod`).
pub(super) fn drive_go_module(
    cmd: &str,
    go_mod: &Path,
    args: &[OsString],
    force_go: bool,
) -> Result<ExitCode, String> {
    let mod_dir = go_mod.parent().unwrap_or(Path::new("."));
    let mod_dir = mod_dir.canonicalize().unwrap_or_else(|_| mod_dir.to_path_buf());

    // Parse common Danger flags while keeping Go flags intact.
    let mut variants: Vec<String> = Vec::new();
    let mut verbose = false;
    let mut json = false;
    let mut list = false;
    let mut quick = false;
    let mut fine = false;
    let mut module_filter: Option<String> = None;
    let mut model_name: Option<String> = None;
    let mut spec_name: Option<String> = None;
    let mut entry_filter: Option<String> = None;
    let mut max_states: Option<String> = None;
    let mut go_flags: Vec<OsString> = Vec::new();
    let mut go_pkgs: Vec<OsString> = Vec::new();
    let mut prog_args: Vec<OsString> = Vec::new();
    let mut has_go_test_flag = false;
    let mut toolexec = None;

    let mut i = 0;
    let mut forwarded = false;
    while i < args.len() {
        if args[i] == "--" {
            if !matches!(cmd, "check" | "test") {
                prog_args.extend_from_slice(&args[i + 1..]);
                break;
            }
            forwarded = true;
            i += 1;
            continue;
        }
        let s = args[i].to_str().unwrap_or("");
        match s {
            // Explorer limits are valid on either side of the separator.
            // Normalize once so the two engines use the same decimal count.
            _ if s == "--max-states" || s.starts_with("--max-states=") => {
                if max_states.is_some() {
                    return Err("pass --max-states only once".into());
                }
                let value = s.strip_prefix("--max-states=").or_else(|| {
                    i += 1;
                    args.get(i).and_then(|v| v.to_str())
                });
                let n = value.and_then(|s| s.parse::<usize>().ok()).filter(|&n| n > 0)
                    .ok_or("--max-states needs a positive integer")?;
                max_states = Some(n.to_string());
            }
            _ if forwarded => prog_args.push(args[i].clone()),
            "--go" | "--backend=go" | "--release" | "-r" => {}
            "--backend" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--backend needs a name")?;
                if v != "go" {
                    return Err(format!("Go modules use the Go toolchain (`--backend go`), not `{v}`"));
                }
                i += 1;
            }
            "--verbose" => verbose = true,
            "--json" | "--brief" => json = true,
            "--list" => list = true,
            "--quick" => quick = true,
            "--fine" => fine = true,
            "--variant" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--variant takes a name")?;
                variants.push(v.to_string());
                i += 1;
            }
            "--module" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--module takes a name")?;
                module_filter = Some(v.to_string());
                i += 1;
            }
            "--model" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--model takes a name")?;
                model_name = Some(v.to_string());
                i += 1;
            }
            "--spec" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--spec takes a name")?;
                spec_name = Some(v.to_string());
                i += 1;
            }
            "--entry" => {
                let v = args.get(i + 1).and_then(|v| v.to_str()).ok_or("--entry takes a name")?;
                entry_filter = Some(v.to_string());
                i += 1;
            }
            "--output" => {
                go_flags.push("-o".into());
                let v = args.get(i + 1).ok_or("--output takes a path")?;
                let resolved = std::path::absolute(Path::new(v))
                    .unwrap_or_else(|_| PathBuf::from(v));
                go_flags.push(resolved.into_os_string());
                i += 1;
            }
            other if other.starts_with("--entry=") => {
                entry_filter = Some(other["--entry=".len()..].to_string());
            }
            "-toolexec" | "--toolexec" => {
                i += 1;
                let tool = args.get(i).and_then(|v| v.to_str()).ok_or("-toolexec needs a command")?;
                toolexec = Some(tool);
                go_flags.push(format!("-toolexec={tool}").into());
            }
            other if other.starts_with("-toolexec=") || other.starts_with("--toolexec=") => {
                toolexec = other.split_once('=').map(|(_, value)| value);
                go_flags.push(args[i].clone());
            }
            other if other.starts_with("-o=") => {
                let val = &other["-o=".len()..];
                let resolved = std::path::absolute(Path::new(val))
                    .unwrap_or_else(|_| PathBuf::from(val));
                go_flags.push(format!("-o={}", resolved.display()).into());
            }
            other if other.starts_with('-') => {
                if matches!(other, "-v" | "-run" | "-race" | "-count" | "-bench" | "-cover" | "-short") {
                    has_go_test_flag = true;
                }
                if other == "-o" {
                    go_flags.push("-o".into());
                    if let Some(v) = args.get(i + 1) {
                        let resolved = std::path::absolute(Path::new(v))
                            .unwrap_or_else(|_| PathBuf::from(v));
                        go_flags.push(resolved.into_os_string());
                        i += 1;
                    }
                } else {
                    go_flags.push(args[i].clone());
                    if matches!(other, "-tags" | "-run" | "-count" | "-ldflags" | "-gcflags" | "-bench" | "-timeout" | "-coverprofile") {
                        if let Some(v) = args.get(i + 1) {
                            go_flags.push(v.clone());
                            i += 1;
                        }
                    }
                }
            }
            other => {
                let p = Path::new(other);
                let go_mod_canon = go_mod.canonicalize().unwrap_or_else(|_| go_mod.to_path_buf());
                if let Ok(c) = p.canonicalize() {
                    if c == mod_dir || c == go_mod_canon {
                        // Omit duplicating the module root itself.
                    } else if let Ok(rel) = c.strip_prefix(&mod_dir) {
                        let rel_str = rel.to_string_lossy().replace('\\', "/");
                        go_pkgs.push(format!("./{rel_str}").into());
                    } else {
                        go_pkgs.push(args[i].clone());
                    }
                } else {
                    go_pkgs.push(args[i].clone());
                }
            }
        }
        i += 1;
    }

    match cmd {
        "build" => {
            let overlay = build_overlay(&mod_dir, &variants, verbose)?;
            let mut go_args: Vec<OsString> = vec!["build".into()];
            if let Some(ov) = overlay {
                go_args.push(format!("-overlay={}", ov.display()).into());
            }
            go_args.extend(go_flags);
            if go_pkgs.is_empty() {
                if has_root_go_or_dg_files(&mod_dir) {
                    go_args.push(".".into());
                } else {
                    go_args.push("./...".into());
                }
            } else {
                go_args.extend(go_pkgs);
            }
            run_go_command(&go_args, Some(&mod_dir))
        }
        "run" => {
            let overlay = build_overlay(&mod_dir, &variants, verbose)?;
            let mut go_args: Vec<OsString> = vec!["run".into()];
            if let Some(ov) = overlay {
                go_args.push(format!("-overlay={}", ov.display()).into());
            }
            go_args.extend(go_flags);
            if go_pkgs.is_empty() {
                if has_root_go_or_dg_files(&mod_dir) {
                    go_args.push(".".into());
                } else {
                    go_args.push("./...".into());
                }
            } else {
                go_args.extend(go_pkgs);
            }
            go_args.extend(prog_args);
            run_go_command(&go_args, Some(&mod_dir))
        }
        "test" => {
            let models = dg_files(&mod_dir)?;
            let model_only = list || quick || module_filter.is_some() || json;
            let go_only = force_go || has_go_test_flag || !go_pkgs.is_empty();

            if max_states.is_some() && (go_only || models.is_empty()) {
                return Err("--max-states requires .dg model tests".into());
            }
            if !go_only && !models.is_empty() {
                let selected = select_dg_models(&models, module_filter.as_deref())?;
                let with_expects: Vec<(String, PathBuf)> = selected
                    .into_iter()
                    .filter(|(_, p)| {
                        Source::load(p).is_ok_and(|s| !s.program.expectations.is_empty())
                    })
                    .collect();
                if !with_expects.is_empty() || model_only || max_states.is_some() {
                    if with_expects.is_empty() {
                        return Err(format!(
                            "no .dg models with `expect` lines found in {}",
                            mod_dir.display()
                        ));
                    }
                    let dg_exit = run_dg_tests(
                        &with_expects,
                        &mod_dir,
                        list,
                        quick,
                        json,
                        verbose,
                        max_states.as_deref(),
                    )?;
                    if model_only || dg_exit != ExitCode::SUCCESS {
                        return Ok(dg_exit);
                    }
                }
            }

            // Run `go test` with the generated `.dg` overlay!
            let overlay = build_overlay(&mod_dir, &variants, verbose)?;
            let mut go_args: Vec<OsString> = vec!["test".into()];
            if let Some(ov) = overlay {
                if let Some(tool) = vet::tool(&mod_dir, &ov, toolexec, verbose)? {
                    go_flags.push(tool);
                }
                go_args.push(format!("-overlay={}", ov.display()).into());
            }
            go_args.extend(go_flags);
            if go_pkgs.is_empty() {
                go_args.push("./...".into());
            } else {
                go_args.extend(go_pkgs);
            }
            run_go_command(&go_args, Some(&mod_dir))
        }
        "check" => {
            let models = dg_files(&mod_dir)?;
            let dg_specific = module_filter.is_some()
                || !variants.is_empty()
                || model_name.is_some()
                || spec_name.is_some();

            // Case A: Explicit `.dg` model check (`--module`, `--variant`, `--model`, `--spec`).
            if dg_specific && !force_go {
                if models.is_empty() {
                    return Err(format!("no .dg models found in {}", mod_dir.display()));
                }
                let selected = select_dg_models(&models, module_filter.as_deref())?;
                return run_dg_checks(
                    &selected,
                    &variants,
                    model_name.as_deref(),
                    spec_name.as_deref(),
                    fine,
                    json,
                    verbose,
                    max_states.as_deref(),
                ).map(|status| ExitCode::from(status.code()));
            }

            // Case B: `--go` only, or Go module with no `.dg` models -> run `danger-go-check`.
            let run_dg = !force_go && !models.is_empty();
            let checker = ensure_go_checker(verbose)?;
            let mut checker_args: Vec<OsString> = Vec::new();
            if json {
                checker_args.push("--json".into());
            }
            if verbose {
                checker_args.push("--verbose".into());
            }
            if let Some(ref ms) = max_states {
                checker_args.push("--max-states".into());
                checker_args.push(ms.into());
            }
            if let Some(ref ef) = entry_filter {
                checker_args.push("--entry".into());
                checker_args.push(ef.into());
            }
            let target_dir = if let Some(pkg) = go_pkgs.first() {
                normalize_go_check_target(&mod_dir, pkg)
            } else {
                mod_dir.clone()
            };

            if !run_dg {
                let status = danger_rt::lifeline::status(Command::new(&checker).args(&checker_args).arg(&target_dir))
                    .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
                return Ok(ExitCode::from(status.code().unwrap_or(1) as u8));
            }

            // Case C: Mixed Go module with `.dg` models -> check BOTH `.dg` models AND Go code!
            if json {
                return run_mixed_go_check_json(
                    &mod_dir,
                    &models,
                    &checker,
                    &checker_args,
                    &target_dir,
                    fine,
                    max_states.as_deref(),
                );
            }

            println!(
                "Checking Go module {} ({} .dg model(s) + Go concurrency)\n",
                module_name(go_mod).unwrap_or_else(|| mod_dir.display().to_string()),
                models.len()
            );
            let dg_status = run_dg_checks(
                &models,
                &[],
                None,
                None,
                fine,
                false,
                verbose,
                max_states.as_deref(),
            )?;
            println!("\nChecking Go packages:");
            let go_status = danger_rt::lifeline::status(Command::new(&checker).args(&checker_args).arg(&target_dir))
                .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
            let go_code = go_status.code().unwrap_or(1) as u8;
            if dg_status == CheckStatus::Pass || go_code == 1 {
                return Ok(ExitCode::from(go_code));
            }
            // A Go-only PASS on the last line must not describe the whole module.
            println!("RESULT: {} (combined Go and .dg checks)", dg_status.name().to_uppercase());
            Ok(ExitCode::from(dg_status.code()))
        }
        _ => Err(format!("unsupported command `danger {cmd}` for Go module")),
    }
}

fn select_dg_models(
    models: &[(String, PathBuf)],
    filter: Option<&str>,
) -> Result<Vec<(String, PathBuf)>, String> {
    let Some(name) = filter else {
        return Ok(models.to_vec());
    };
    let clean = name.trim().trim_end_matches(".dg").replace("::", "/");
    let matched: Vec<(String, PathBuf)> = models
        .iter()
        .filter(|(label, _)| {
            label == &clean
                || label.rsplit('/').next().is_some_and(|short| short == clean)
        })
        .cloned()
        .collect();
    if matched.is_empty() {
        let avail = models
            .iter()
            .map(|(l, _)| l.as_str())
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!("no .dg model `{name}` (available: {avail})"));
    }
    Ok(matched)
}

// Combine all checks in a Go module in any order. A known counterexample
// survives another entry's cutoff, just as in the Go checker itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CheckStatus {
    Pass,
    Incomplete,
    Fail,
    Refused,
    Error,
}

impl CheckStatus {
    fn read(name: &str) -> Self {
        match name {
            "pass" => Self::Pass,
            "incomplete" | "vacuous" => Self::Incomplete,
            "fail" => Self::Fail,
            "refused" => Self::Refused,
            _ => Self::Error,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Incomplete => "incomplete",
            Self::Fail => "fail",
            Self::Refused => "refused",
            Self::Error => "error",
        }
    }

    fn code(self) -> u8 {
        match self {
            Self::Pass => 0,
            Self::Fail => 1,
            Self::Incomplete => 2,
            Self::Refused => 3,
            Self::Error => 4,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_dg_checks(
    models: &[(String, PathBuf)],
    variants: &[String],
    model_name: Option<&str>,
    spec_name: Option<&str>,
    fine: bool,
    json: bool,
    verbose: bool,
    max_states: Option<&str>,
) -> Result<CheckStatus, String> {
    let mut overall = CheckStatus::Pass;
    let mut passthrough = Vec::new();
    if let Some(ms) = max_states {
        passthrough.push("--max-states".to_string());
        passthrough.push(ms.to_string());
    }
    for (label, path) in models {
        let mut source = Source::load(path)?;
        source.show_timings = verbose;
        source.validate_case(variants, model_name, spec_name)?;
        let inv = make_model_invocation("check", path, variants, model_name, spec_name, fine, false, false, json, verbose, &passthrough);
        let mut output = search::Checker::new(&source, model_name, variants).explore(&inv, &Case::selected(&inv), search::Show::Nothing, None)?;
        let outcome = Outcome::for_run(&inv, "local", &mut output);
        let status = CheckStatus::read(outcome.status);
        overall = overall.max(status);
        if json {
            let _ = crate::cli::report::check(&inv, "local", output);
        } else {
            let mark = status.name().to_uppercase();
            let summary = output.report.as_ref().map(|r| outcome.summary(r)).unwrap_or_default();
            println!("  {mark}  {label}.dg  {summary}");
            if status != CheckStatus::Pass {
                for line in output.stdout.lines().filter(|l| !l.trim().is_empty()) {
                    println!("        {line}");
                }
                if let Some(report) = &output.report {
                    print!("{}", report.text());
                }
                eprint!("{}", output.stderr);
            }
        }
    }
    Ok(overall)
}

fn run_dg_tests(
    models: &[(String, PathBuf)],
    _mod_dir: &Path,
    list: bool,
    quick: bool,
    json: bool,
    verbose: bool,
    max_states: Option<&str>,
) -> Result<ExitCode, String> {
    let mut overall = ExitCode::SUCCESS;
    let mut passthrough = Vec::new();
    if let Some(ms) = max_states {
        passthrough.push("--max-states".to_string());
        passthrough.push(ms.to_string());
    }
    for (_label, path) in models {
        let mut source = Source::load(path)?;
        source.show_timings = verbose;
        let inv = make_model_invocation("test", path, &[], None, None, false, quick, list, json, verbose, &passthrough);
        let code = suite::file(&inv, &source)?;
        if code != ExitCode::SUCCESS {
            overall = code;
        }
    }
    Ok(overall)
}

fn run_mixed_go_check_json(
    mod_dir: &Path,
    models: &[(String, PathBuf)],
    checker: &Path,
    checker_args: &[OsString],
    target_dir: &Path,
    fine: bool,
    max_states: Option<&str>,
) -> Result<ExitCode, String> {
    let mut passthrough = Vec::new();
    if let Some(ms) = max_states {
        passthrough.push("--max-states".to_string());
        passthrough.push(ms.to_string());
    }
    let mut dg_results = Vec::new();
    let mut dg_failed = 0usize;
    let mut dg_passed = 0usize;
    let mut dg_incomplete = 0usize;
    let mut overall = CheckStatus::Pass;
    for (label, path) in models {
        let mut source = Source::load(path)?;
        source.show_timings = false;
        let inv = make_model_invocation("check", path, &[], None, None, fine, false, false, true, false, &passthrough);
        let mut output = search::Checker::new(&source, None, &[]).explore(&inv, &Case::selected(&inv), search::Show::Nothing, None)?;
        let result = Outcome::for_run(&inv, "local", &mut output);
        let status = CheckStatus::read(result.status);
        overall = overall.max(status);
        match status {
            CheckStatus::Pass => dg_passed += 1,
            CheckStatus::Incomplete => dg_incomplete += 1,
            _ => dg_failed += 1,
        }
        dg_results.push(format!(
            "{{\"module\":{},{}}}",
            quoted(label),
            result.json(&output, status != CheckStatus::Pass)
        ));
    }

    let go_out = danger_rt::lifeline::output(Command::new(checker).args(checker_args).arg(target_dir))
        .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
    // Exit 2 can mean either a state cutoff or a checker error.
    let stdout = String::from_utf8_lossy(&go_out.stdout);
    let go_json = stdout.trim();
    let report = Json::parse(go_json).map_err(|e| {
        format!("invalid Go checker report: {e}\n{}", String::from_utf8_lossy(&go_out.stderr))
    })?;
    let go = CheckStatus::read(report.get("outcome").text());
    if go_out.status.code() != Some(go.code().into())
        || (go == CheckStatus::Pass) != (report.get("verdict").text() == "pass")
    {
        return Err("Go checker status and verdict disagree".into());
    }
    overall = overall.max(go);
    let exit_code = overall.code();
    let verdict = if overall == CheckStatus::Pass { "\"pass\"" } else { "null" };
    println!(
        "{{\"version\":1,\"command\":\"check\",\"kind\":\"go_mixed_check\",\"input\":{},\"outcome\":{},\"verdict\":{verdict},\"exit_code\":{exit_code},\"dg_passed\":{dg_passed},\"dg_failed\":{dg_failed},\"dg_incomplete\":{dg_incomplete},\"dg_results\":[{}],\"go\":{go_json}}}",
        quoted(&mod_dir.to_string_lossy()),
        quoted(overall.name()),
        dg_results.join(",")
    );
    Ok(ExitCode::from(exit_code))
}

#[allow(clippy::too_many_arguments)]
fn make_model_invocation(
    command: &str,
    path: &Path,
    variants: &[String],
    model: Option<&str>,
    spec: Option<&str>,
    fine: bool,
    quick: bool,
    list: bool,
    json: bool,
    verbose: bool,
    passthrough: &[String],
) -> Invocation {
    Invocation {
        command: command.to_string(),
        file: path.to_path_buf(),
        explorer: None,
        variants: variants.to_vec(),
        model: model.map(String::from),
        spec: spec.map(String::from),
        trace: None,
        module: None,
        fine,
        quick,
        list,
        json,
        quiet_mir: false,
        verbose,
        watch: false,
        on_host: false,
        rattle_deps: false,
        backend: Some(Backend::Rustc),
        fast: false,
        native: false,
        target: None,
        release: false,
        edition: None,
        target_cpu: None,
        verdict: None,
        machine: None,
        trust_deps: false,
        output: None,
        bin: None,
        bench: None,
        lib: false,
        libc: None,
        selection: crate::cargo::Selection::default(),
        passthrough: passthrough.to_vec(),
        arch: None,
        optimize: false,
        prove: false,
        dual_kernel: false,
        strict: false,
        functions: false,
        records: None,
        namespace: None,
        abi: false,
        prod: None,
        enum_prefixes: Vec::new(),
        check: None,
        emit_kind: None,
        prefix: None,
        exports: None,
        refuse_panics: None,
        tests: None,
        protect_specs: None,
        receipt: None,
    }
}

fn run_go_command(args: &[OsString], cwd: Option<&Path>) -> Result<ExitCode, String> {
    let mut cmd = Command::new("go");
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let status = cmd
        .status()
        .map_err(|e| format!("cannot run `go`: {e}. Install Go from https://go.dev/dl/."))?;
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}
