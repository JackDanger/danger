//! First-class Go support alongside Rust and Rattle:
//! - Auto-detects `go.mod` modules and standalone `*.go` files
//! - Compiles `.dg` models directly to idiomatic Go (`emit.rs`)
//! - Integrates `.dg` files into existing Go modules with zero working-tree pollution via `go -overlay`
//! - Runs `danger-go-check` to model-check existing Go programs for deadlocks, goroutine leaks,
//!   closed-channel panics, lock-order inversions, data races, and `//danger:invariant` violations.

pub(crate) mod emit;
pub(crate) mod guide;
mod vet;

use std::collections::hash_map::DefaultHasher;
use std::ffi::OsString;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::ast::Only;
use crate::backend::Backend;
use crate::cargo::json::Json;
use crate::cli::quoted;
use crate::cli::report::{Case, Outcome};
use crate::home::Home;
use crate::{helpers, search, sema, suite, Invocation, Source};

/// Returns the `go.mod` path if `path` is `go.mod` or a directory containing `go.mod`.
pub(crate) fn manifest_of(path: &Path) -> Option<PathBuf> {
    if path.file_name().is_some_and(|n| n == "go.mod") && path.is_file() {
        return Some(path.to_path_buf());
    }
    let inside = path.join("go.mod");
    (path.is_dir() && inside.is_file()).then_some(inside)
}

/// Returns true if `path` has a `.go` extension.
pub(crate) fn is_go_file(path: &Path) -> bool {
    path.extension().is_some_and(|e| e == "go")
}

/// Reads the `module <name>` directive from `go.mod`.
pub(crate) fn module_name(go_mod: &Path) -> Option<String> {
    let text = std::fs::read_to_string(go_mod).ok()?;
    for line in text.lines() {
        let trimmed = line.split("//").next().unwrap_or("").trim();
        if let Some(rest) = trimmed.strip_prefix("module ") {
            let name = rest.trim().trim_matches('"');
            if !name.is_empty() {
                return Some(name.to_string());
            }
        }
    }
    None
}

/// Runs `go version` for `danger doctor`.
pub(crate) fn go_version() -> Result<String, String> {
    let out = Command::new("go")
        .arg("version")
        .output()
        .map_err(|_| "go is missing from PATH. Install Go from https://go.dev/dl/.".to_string())?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout)
            .lines()
            .next()
            .unwrap_or("go")
            .trim()
            .to_string())
    } else {
        Err("`go version` failed. Check your Go installation.".into())
    }
}

/// Recursively finds all `*.dg` files in a Go module, returning `(label, path)` sorted by label.
pub(crate) fn dg_files(mod_dir: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let mut found = Vec::new();
    fn walk(root: &Path, dir: &Path, out: &mut Vec<(String, PathBuf)>) -> Result<(), String> {
        let entries =
            std::fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
            let path = entry.path();
            let ft = entry
                .file_type()
                .map_err(|e| format!("cannot inspect {}: {e}", path.display()))?;
            if ft.is_symlink() {
                continue;
            }
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if ft.is_dir() {
                if name.starts_with('.')
                    || matches!(name, "vendor" | "target" | "testdata" | "node_modules")
                {
                    continue;
                }
                walk(root, &path, out)?;
            } else if ft.is_file() && path.extension().is_some_and(|e| e == "dg") {
                let rel = path.strip_prefix(root).unwrap_or(&path);
                let label = rel.with_extension("").to_string_lossy().replace('\\', "/");
                out.push((label, path));
            }
        }
        Ok(())
    }
    walk(mod_dir, mod_dir, &mut found)?;
    found.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

/// Finds non-test `.go` source files in a Go module for welcome/doctor counts.
pub(crate) fn go_files(mod_dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_symlink() {
                continue;
            }
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if ft.is_dir() {
                if !name.starts_with('.')
                    && !matches!(name, "vendor" | "target" | "testdata" | "node_modules")
                {
                    walk(&path, out);
                }
            } else if ft.is_file()
                && name.ends_with(".go")
                && !name.ends_with("_test.go")
                && !name.ends_with("_dg.go")
            {
                out.push(path);
            }
        }
    }
    walk(mod_dir, &mut found);
    found.sort();
    found
}

/// Determines the Go package name for a directory containing a `.dg` file by inspecting sibling `.go` files.
pub(crate) fn package_name_for_dir(dir: &Path, mod_dir: &Path) -> (String, bool) {
    let mut has_sibling_go = false;
    if let Ok(entries) = std::fs::read_dir(dir) {
        let mut candidates: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.is_file()
                    && p.file_name()
                        .and_then(|n| n.to_str())
                        .is_some_and(|n| n.ends_with(".go") && !n.ends_with("_dg.go"))
            })
            .collect();
        candidates.sort();
        for file in &candidates {
            let is_test = file
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with("_test.go"));
            if !is_test {
                has_sibling_go = true;
            }
            if let Ok(text) = std::fs::read_to_string(file) {
                if let Some(pkg) = parse_go_package(&text) {
                    let pkg = pkg.strip_suffix("_test").unwrap_or(&pkg);
                    if !pkg.is_empty() {
                        return (pkg.to_string(), has_sibling_go || !is_test);
                    }
                }
            }
        }
    }
    if dir == mod_dir {
        return ("main".into(), has_sibling_go);
    }
    let fallback = dir
        .file_name()
        .and_then(|n| n.to_str())
        .map(sanitize_go_pkg)
        .unwrap_or_else(|| "main".into());
    (fallback, has_sibling_go)
}

fn parse_go_package(text: &str) -> Option<String> {
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("package ") {
            let pkg = rest
                .split(|c: char| c.is_whitespace() || c == '/' || c == ';')
                .next()
                .unwrap_or("");
            if !pkg.is_empty() {
                return Some(pkg.to_string());
            }
        }
    }
    None
}

fn sanitize_go_pkg(name: &str) -> String {
    let mut s: String = name
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
        .map(|c| c.to_ascii_lowercase())
        .collect();
    if s.is_empty() || s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        s.insert(0, 'p');
    }
    s
}

/// Lowers a single `.dg` file to Go source text.
pub(crate) fn compile_dg_to_go(
    file: &Path,
    package: &str,
    variants: &[String],
    emit_main: bool,
) -> Result<String, String> {
    let source = Source::load(file)?;
    source.known_variants(variants)?;
    let located = |e: crate::diag::Error| crate::located(&source.display, &source.text, e);
    source.program.check_inlined().map_err(located)?;
    let program = helpers::with_sources(&source.program, &source.file).map_err(located)?;
    let native_program = program.for_build(Only::Native);
    let (symbols, _) = sema::analyze(&native_program).map_err(located)?;
    if let Some(s) = native_program
        .shared
        .iter()
        .find(|s| matches!(s.kind, crate::ast::SharedKind::Mutex { len: Some(_), .. }))
    {
        return Err(located(crate::diag::Error::at(
            s.line,
            "the Go back end does not yet emit an array of locks",
        )));
    }
    for proc in &native_program.procs {
        let mut refused = None;
        crate::ast::walk(&proc.body, &mut |s| {
            if matches!(s.kind, crate::ast::StmtKind::Match { .. }) && s.needs_lowering() {
                refused.get_or_insert(s.line);
            }
        });
        if let Some(line) = refused {
            return Err(located(crate::diag::Error::at(line, "the Go back end does not yet emit a `match` or `if let` whose arm interleaves or leaves its loop")));
        }
    }
    let opts = emit::EmitOptions {
        package,
        stem: &source.stem,
        variants,
        emit_main,
    };
    Ok(emit::generate(&native_program, &symbols, &opts))
}

/// Builds a Go `-overlay` JSON file mapping every `foo.dg` in `mod_dir` to a cached `foo_dg.go`
/// without creating ANY files inside the user's Go repository.
pub(crate) fn build_overlay(
    mod_dir: &Path,
    variants: &[String],
    verbose: bool,
) -> Result<Option<PathBuf>, String> {
    let models = dg_files(mod_dir)?;
    if models.is_empty() {
        return Ok(None);
    }
    let started = Instant::now();
    let home = Home::find()?;
    let canon_mod = mod_dir
        .canonicalize()
        .unwrap_or_else(|_| mod_dir.to_path_buf());
    let mod_key = crate::home::source_key(&canon_mod);

    // Compile all `.dg` files and hash their generated contents for an immutable cache directory.
    let mut compiled: Vec<(PathBuf, PathBuf, String)> = Vec::new();
    let mut hasher = DefaultHasher::new();
    variants.hash(&mut hasher);
    for (label, dg_path) in &models {
        let canon_dg = dg_path
            .canonicalize()
            .unwrap_or_else(|_| dg_path.to_path_buf());
        let parent = canon_dg.parent().unwrap_or(&canon_mod);
        let (pkg, has_sibling_go) = package_name_for_dir(parent, &canon_mod);
        let stem = canon_dg
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("model");
        let emit_main = pkg == "main" && !has_sibling_go && models.len() == 1;
        let go_code = compile_dg_to_go(&canon_dg, &pkg, variants, emit_main)?;
        label.hash(&mut hasher);
        pkg.hash(&mut hasher);
        go_code.hash(&mut hasher);
        let virtual_path = parent.join(format!("{stem}_dg.go"));
        let rel_dir = parent.strip_prefix(&canon_mod).unwrap_or(Path::new(""));
        let cache_rel = rel_dir.join(format!("{stem}_dg.go"));
        compiled.push((virtual_path, cache_rel, go_code));
    }

    let hash = format!("{:016x}", hasher.finish());
    let overlay_dir = home.work.join("go-overlay").join(&mod_key).join(&hash);
    std::fs::create_dir_all(&overlay_dir)
        .map_err(|e| format!("cannot create {}: {e}", overlay_dir.display()))?;

    let mut replace_entries = Vec::new();
    for (virtual_path, cache_rel, go_code) in compiled {
        let dest = overlay_dir.join(&cache_rel);
        if let Some(p) = dest.parent() {
            std::fs::create_dir_all(p)
                .map_err(|e| format!("cannot create {}: {e}", p.display()))?;
        }
        crate::write_if_changed(&dest, &go_code)?;
        let abs_dest = dest.canonicalize().unwrap_or(dest);
        replace_entries.push(format!(
            "    {}: {}",
            quoted(&virtual_path.to_string_lossy()),
            quoted(&abs_dest.to_string_lossy())
        ));
    }

    let overlay_json = format!(
        "{{\n  \"Replace\": {{\n{}\n  }}\n}}\n",
        replace_entries.join(",\n")
    );
    let overlay_path = overlay_dir.join("overlay.json");
    crate::write_if_changed(&overlay_path, &overlay_json)?;
    if verbose {
        eprintln!(
            "danger: compiled {} .dg file(s) to Go overlay in {:.1} ms ({})",
            models.len(),
            started.elapsed().as_secs_f64() * 1e3,
            overlay_path.display()
        );
    }
    Ok(Some(overlay_path))
}

/// Returns true if `dir` directly contains any non-test `.go` or `.dg` files.
fn has_root_go_or_dg_files(dir: &Path) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    entries.flatten().any(|entry| {
        let path = entry.path();
        let Ok(ft) = entry.file_type() else {
            return false;
        };
        if !ft.is_file() {
            return false;
        }
        path.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
            (n.ends_with(".go") && !n.ends_with("_test.go") && !n.ends_with("_dg.go"))
                || n.ends_with(".dg")
        })
    })
}

/// Returns true if `dir` directly contains any `.go` file.
fn dir_has_go_files(dir: &Path) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    entries.flatten().any(|entry| {
        entry.file_type().is_ok_and(|ft| ft.is_file())
            && entry.path().extension().is_some_and(|ext| ext == "go")
    })
}

/// Finds the nearest ancestor `go.mod` for a directory, stopping if a closer Cargo/Rattle root exists
/// unless `force_go` is set.
fn ancestor_go_mod(dir: &Path, force_go: bool) -> Option<PathBuf> {
    let abs = dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf());
    for ancestor in abs.ancestors() {
        if let Some(go_mod) = manifest_of(ancestor) {
            if !force_go && crate::cargo::manifest_of(ancestor).is_some() {
                return None;
            }
            return Some(go_mod);
        }
        if !force_go
            && (crate::cargo::manifest_of(ancestor).is_some()
                || crate::cli::rattle_entry(ancestor).is_some())
        {
            return None;
        }
    }
    None
}

/// Normalizes a Go package pattern (`./...`, `...`, `subpkg/...`) into a filesystem directory for `danger-go-check`.
fn normalize_go_check_target(mod_dir: &Path, pkg: &OsString) -> PathBuf {
    let raw = pkg.to_string_lossy();
    let trimmed = raw
        .strip_suffix("/...")
        .or_else(|| raw.strip_suffix("\\..."))
        .unwrap_or(&raw);
    if matches!(trimmed, "" | "." | "./" | ".\\" | "...") {
        return mod_dir.to_path_buf();
    }
    mod_dir.join(trimmed)
}

/// Locates or auto-compiles `tools/danger-go-check` (zero external dependencies) into Danger's cache.
pub(crate) fn ensure_go_checker(verbose: bool) -> Result<PathBuf, String> {
    let exe_name = format!("danger-go-check{}", std::env::consts::EXE_SUFFIX);
    // 1. Check beside the running `danger` executable (installed release), including through symlinks.
    if let Ok(exe) = std::env::current_exe() {
        for candidate in [Some(exe.clone()), exe.canonicalize().ok()]
            .into_iter()
            .flatten()
        {
            if let Some(dir) = candidate.parent() {
                let sibling = dir.join(&exe_name);
                if sibling.is_file() {
                    return Ok(sibling);
                }
            }
        }
    }
    // 2. Compile from `<danger_home>/tools/danger-go-check` and cache by source hash.
    let home = Home::find()?;
    let src_dir = home.root.join("tools").join("danger-go-check");
    if !src_dir.join("go.mod").is_file() {
        return Err(format!(
            "cannot find Go concurrency checker sources at {}. Set DANGER_HOME to a Danger checkout.",
            src_dir.display()
        ));
    }

    let mut hasher = DefaultHasher::new();
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&src_dir)
        .map_err(|e| format!("cannot read {}: {e}", src_dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.is_file()
                && p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                    (n.ends_with(".go") && !n.ends_with("_test.go")) || n == "go.mod"
                })
        })
        .collect();
    entries.sort();
    for file in &entries {
        if let Some(name) = file.file_name().and_then(|n| n.to_str()) {
            name.hash(&mut hasher);
        }
        let bytes =
            std::fs::read(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        bytes.hash(&mut hasher);
    }
    let hash = format!("{:016x}", hasher.finish());
    let bin_dir = home.work.join("go-checker").join(&hash);
    let bin_path = bin_dir.join(&exe_name);
    if bin_path.is_file() {
        return Ok(bin_path);
    }

    let _lock = crate::home::lock(&bin_dir)?;
    if bin_path.is_file() {
        return Ok(bin_path);
    }

    let started = Instant::now();
    let tmp_bin = bin_dir.join(format!("{exe_name}.{}.partial", std::process::id()));
    // This helper runs on the host. Apply user tool wrappers only to
    // their program, after command-line flags have overridden GOFLAGS.
    let output = Command::new("go")
        .env_remove("GOOS")
        .env_remove("GOARCH")
        .args(["build", "-toolexec=", "-o"])
        .arg(&tmp_bin)
        .arg(".")
        .current_dir(&src_dir)
        .output()
        .map_err(|e| {
            format!("cannot run `go build` to build danger-go-check ({e}). Install Go from https://go.dev/dl/.")
        })?;
    if !output.status.success() {
        let _ = std::fs::remove_file(&tmp_bin);
        return Err(format!(
            "failed to build danger-go-check:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    std::fs::rename(&tmp_bin, &bin_path)
        .map_err(|e| format!("cannot install {}: {e}", bin_path.display()))?;
    if verbose {
        eprintln!(
            "danger: built danger-go-check in {:.2} s",
            started.elapsed().as_secs_f64()
        );
    }
    Ok(bin_path)
}

/// Main Go dispatcher invoked before Cargo dispatch.
/// Returns `Ok(Some(code))` if the command targets Go; `Ok(None)` to let Rust/Cargo/Rattle handle it.
pub(crate) fn dispatch(args: &[OsString]) -> Result<Option<ExitCode>, String> {
    let Some(first) = args.first().and_then(|s| s.to_str()) else {
        return Ok(None);
    };
    let cmd = first.to_string();
    if !matches!(cmd.as_str(), "check" | "test" | "build" | "run" | "emit") {
        return Ok(None);
    }

    let tail = &args[1..];
    let mut force_go = false;
    let mut force_cargo = false;
    let mut backend_go = false;
    let mut positional: Option<PathBuf> = None;

    // Scan flags before `--`.
    let mut i = 0;
    while i < tail.len() {
        let arg = &tail[i];
        if arg == "--" {
            break;
        }
        let s = arg.to_str().unwrap_or("");
        if s == "--go" {
            force_go = true;
        } else if s == "--cargo" {
            force_cargo = true;
        } else if s == "--backend=go" {
            backend_go = true;
        } else if s == "--backend" {
            if tail.get(i + 1).and_then(|v| v.to_str()) == Some("go") {
                backend_go = true;
            }
            i += 1;
        } else if takes_danger_value(s) {
            i += 1;
        } else if !s.starts_with('-') && positional.is_none() {
            let p = Path::new(s);
            if p.exists()
                || is_go_file(p)
                || p.extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| matches!(e, "dg" | "rs" | "rt"))
                || p.file_name()
                    .is_some_and(|n| n == "go.mod" || n == "Cargo.toml")
            {
                positional = Some(p.to_path_buf());
            }
        }
        i += 1;
    }

    if force_go && force_cargo {
        return Err("choose either --go or --cargo, not both".into());
    }

    // 1. `danger emit --go FILE.dg`
    if cmd == "emit" {
        if force_go || backend_go {
            return drive_emit_go(tail).map(Some);
        }
        return Ok(None);
    }

    // 2. `danger build FILE.dg --backend go` / `danger run FILE.dg --backend go`
    if matches!(cmd.as_str(), "build" | "run")
        && backend_go
        && positional
            .as_deref()
            .is_some_and(|p| p.extension().is_some_and(|e| e == "dg"))
    {
        return drive_dg_go_backend(&cmd, tail).map(Some);
    }

    // 3. Explicit `.go` file input
    if let Some(ref p) = positional {
        if is_go_file(p) {
            if force_cargo {
                return Err("--cargo cannot be used with a .go file".into());
            }
            return drive_go_file(&cmd, p, tail).map(Some);
        }
        if let Some(go_mod) = manifest_of(p) {
            // If directory has both Cargo.toml and go.mod, respect `--go` vs `--cargo`.
            if crate::cargo::manifest_of(p).is_some() && !force_go {
                return Ok(None);
            }
            return drive_go_module(&cmd, &go_mod, tail, force_go).map(Some);
        }
        // If explicit path is a .rs/.rt/.dg or Cargo.toml, do not intercept unless --go was passed.
        if p.extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| matches!(e, "rs" | "rt" | "dg"))
            || crate::cargo::manifest_of(p).is_some()
            || crate::cli::rattle_entry(p).is_some()
        {
            if force_go
                && p.extension().is_some_and(|e| e == "dg")
                && matches!(cmd.as_str(), "build" | "run")
            {
                return drive_dg_go_backend(&cmd, tail).map(Some);
            }
            return Ok(None);
        }
        if p.is_dir() && !force_cargo {
            if let Some(go_mod) = ancestor_go_mod(p, force_go) {
                return drive_go_module(&cmd, &go_mod, tail, force_go).map(Some);
            }
            if dir_has_go_files(p) {
                return drive_go_dir(&cmd, p, tail).map(Some);
            }
        }
    }

    if force_cargo {
        return Ok(None);
    }

    // 4. Implicit project detection from cwd
    if force_go {
        let cwd = std::env::current_dir().map_err(|e| format!("cannot read cwd: {e}"))?;
        let go_mod = cwd
            .ancestors()
            .find_map(manifest_of)
            .ok_or("no go.mod found in current directory or its ancestors")?;
        return drive_go_module(&cmd, &go_mod, tail, true).map(Some);
    }

    if let Some(crate::cli::Project::Go(go_mod)) = crate::cli::detect_project()? {
        return drive_go_module(&cmd, &go_mod, tail, false).map(Some);
    }

    Ok(None)
}

fn takes_danger_value(flag: &str) -> bool {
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
fn drive_emit_go(args: &[OsString]) -> Result<ExitCode, String> {
    let mut file: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut variants: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let s = args[i].to_str().ok_or("arguments must be UTF-8")?;
        match s {
            "--go" | "--backend=go" => {}
            "--backend" => {
                let next = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--backend needs a name")?;
                if next != "go" {
                    return Err(format!(
                        "unexpected --backend {next} for `danger emit --go`"
                    ));
                }
                i += 1;
            }
            "--variant" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--variant takes a name")?;
                variants.push(v.to_string());
                i += 1;
            }
            "-o" | "--output" => {
                let p = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--output takes a path")?;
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
            std::fs::write(&p, &code).map_err(|e| format!("cannot write {}: {e}", p.display()))?;
            p
        }
        None => {
            let home = Home::find()?;
            let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("model");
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
fn drive_dg_go_backend(cmd: &str, args: &[OsString]) -> Result<ExitCode, String> {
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
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--variant takes a name")?;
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
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("model");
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
        std::fs::create_dir_all(p).map_err(|e| format!("cannot create {}: {e}", p.display()))?;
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
fn drive_go_file(cmd: &str, file: &Path, args: &[OsString]) -> Result<ExitCode, String> {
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
                    return Err(format!(
                        "unknown option `{s}` for `danger check {}`",
                        file.display()
                    ));
                }
                i += 1;
            }
            let checker = ensure_go_checker(verbose)?;
            let status = Command::new(&checker)
                .args(&checker_args)
                .arg(file)
                .status()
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
fn drive_go_dir(cmd: &str, dir: &Path, args: &[OsString]) -> Result<ExitCode, String> {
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
                    || Path::new(s)
                        .canonicalize()
                        .ok()
                        .is_some_and(|c| c == abs_dir)
                {
                    // passed at end
                } else if s.starts_with('-') {
                    return Err(format!(
                        "unknown option `{s}` for `danger check {}`",
                        dir.display()
                    ));
                }
                i += 1;
            }
            let checker = ensure_go_checker(verbose)?;
            let status = Command::new(&checker)
                .args(&checker_args)
                .arg(&abs_dir)
                .status()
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
                        let resolved =
                            std::path::absolute(out).unwrap_or_else(|_| out.to_path_buf());
                        go_args.push(resolved.into_os_string());
                        i += 1;
                    }
                } else if let Some(val) = s.strip_prefix("-o=") {
                    let out = Path::new(val);
                    let resolved = std::path::absolute(out).unwrap_or_else(|_| out.to_path_buf());
                    go_args.push(format!("-o={}", resolved.display()).into());
                } else if Path::new(s) == dir
                    || Path::new(s)
                        .canonicalize()
                        .ok()
                        .is_some_and(|c| c == abs_dir)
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
        _ => Err(format!(
            "unsupported command `danger {cmd}` for Go directory"
        )),
    }
}

/// Handles `danger build|run|test|check` inside a Go module (`go.mod`).
fn drive_go_module(
    cmd: &str,
    go_mod: &Path,
    args: &[OsString],
    force_go: bool,
) -> Result<ExitCode, String> {
    let mod_dir = go_mod.parent().unwrap_or(Path::new("."));
    let mod_dir = mod_dir
        .canonicalize()
        .unwrap_or_else(|_| mod_dir.to_path_buf());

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
                let n = value
                    .and_then(|s| s.parse::<usize>().ok())
                    .filter(|&n| n > 0)
                    .ok_or("--max-states needs a positive integer")?;
                max_states = Some(n.to_string());
            }
            _ if forwarded => prog_args.push(args[i].clone()),
            "--go" | "--backend=go" | "--release" | "-r" => {}
            "--backend" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--backend needs a name")?;
                if v != "go" {
                    return Err(format!(
                        "Go modules use the Go toolchain (`--backend go`), not `{v}`"
                    ));
                }
                i += 1;
            }
            "--verbose" => verbose = true,
            "--json" => json = true,
            "--list" => list = true,
            "--quick" => quick = true,
            "--fine" => fine = true,
            "--variant" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--variant takes a name")?;
                variants.push(v.to_string());
                i += 1;
            }
            "--module" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--module takes a name")?;
                module_filter = Some(v.to_string());
                i += 1;
            }
            "--model" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--model takes a name")?;
                model_name = Some(v.to_string());
                i += 1;
            }
            "--spec" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--spec takes a name")?;
                spec_name = Some(v.to_string());
                i += 1;
            }
            "--entry" => {
                let v = args
                    .get(i + 1)
                    .and_then(|v| v.to_str())
                    .ok_or("--entry takes a name")?;
                entry_filter = Some(v.to_string());
                i += 1;
            }
            "--output" => {
                go_flags.push("-o".into());
                let v = args.get(i + 1).ok_or("--output takes a path")?;
                let resolved =
                    std::path::absolute(Path::new(v)).unwrap_or_else(|_| PathBuf::from(v));
                go_flags.push(resolved.into_os_string());
                i += 1;
            }
            other if other.starts_with("--entry=") => {
                entry_filter = Some(other["--entry=".len()..].to_string());
            }
            "-toolexec" | "--toolexec" => {
                i += 1;
                let tool = args
                    .get(i)
                    .and_then(|v| v.to_str())
                    .ok_or("-toolexec needs a command")?;
                toolexec = Some(tool);
                go_flags.push(format!("-toolexec={tool}").into());
            }
            other if other.starts_with("-toolexec=") || other.starts_with("--toolexec=") => {
                toolexec = other.split_once('=').map(|(_, value)| value);
                go_flags.push(args[i].clone());
            }
            other if other.starts_with("-o=") => {
                let val = &other["-o=".len()..];
                let resolved =
                    std::path::absolute(Path::new(val)).unwrap_or_else(|_| PathBuf::from(val));
                go_flags.push(format!("-o={}", resolved.display()).into());
            }
            other if other.starts_with('-') => {
                if matches!(
                    other,
                    "-v" | "-run" | "-race" | "-count" | "-bench" | "-cover" | "-short"
                ) {
                    has_go_test_flag = true;
                }
                if other == "-o" {
                    go_flags.push("-o".into());
                    if let Some(v) = args.get(i + 1) {
                        let resolved =
                            std::path::absolute(Path::new(v)).unwrap_or_else(|_| PathBuf::from(v));
                        go_flags.push(resolved.into_os_string());
                        i += 1;
                    }
                } else {
                    go_flags.push(args[i].clone());
                    if matches!(
                        other,
                        "-tags"
                            | "-run"
                            | "-count"
                            | "-ldflags"
                            | "-gcflags"
                            | "-bench"
                            | "-timeout"
                            | "-coverprofile"
                    ) {
                        if let Some(v) = args.get(i + 1) {
                            go_flags.push(v.clone());
                            i += 1;
                        }
                    }
                }
            }
            other => {
                let p = Path::new(other);
                let go_mod_canon = go_mod
                    .canonicalize()
                    .unwrap_or_else(|_| go_mod.to_path_buf());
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
                )
                .map(|status| ExitCode::from(status.code()));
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
                let status = Command::new(&checker)
                    .args(&checker_args)
                    .arg(&target_dir)
                    .status()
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
            let go_status = Command::new(&checker)
                .args(&checker_args)
                .arg(&target_dir)
                .status()
                .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
            let go_code = go_status.code().unwrap_or(1) as u8;
            if dg_status == CheckStatus::Pass || go_code == 1 {
                return Ok(ExitCode::from(go_code));
            }
            // A Go-only PASS on the last line must not describe the whole module.
            println!(
                "RESULT: {} (combined Go and .dg checks)",
                dg_status.name().to_uppercase()
            );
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
            label == &clean || label.rsplit('/').next().is_some_and(|short| short == clean)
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
        let inv = make_model_invocation(
            "check",
            path,
            variants,
            model_name,
            spec_name,
            fine,
            false,
            false,
            json,
            verbose,
            &passthrough,
        );
        let _lock = crate::home::lock(&source.crate_dir)?;
        source.generate(model_name)?;
        let bin = source.build_checker(variants)?;
        let mut output = search::local(
            &bin,
            &source,
            &inv,
            &Case::selected(&inv),
            search::Show::Nothing,
            None,
        )?;
        let outcome = Outcome::for_run(&inv, "local", &mut output);
        let status = CheckStatus::read(outcome.status);
        overall = overall.max(status);
        if json {
            let _ = crate::cli::report::check(&inv, "local", output);
        } else {
            let mark = status.name().to_uppercase();
            let summary = output
                .report
                .as_ref()
                .map(|r| outcome.summary(r))
                .unwrap_or_default();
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
        let inv = make_model_invocation(
            "test",
            path,
            &[],
            None,
            None,
            false,
            quick,
            list,
            json,
            verbose,
            &passthrough,
        );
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
        let inv = make_model_invocation(
            "check",
            path,
            &[],
            None,
            None,
            fine,
            false,
            false,
            true,
            false,
            &passthrough,
        );
        let _lock = crate::home::lock(&source.crate_dir)?;
        source.generate(None)?;
        let bin = source.build_checker(&[])?;
        let mut output = search::local(
            &bin,
            &source,
            &inv,
            &Case::selected(&inv),
            search::Show::Nothing,
            None,
        )?;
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

    let go_out = Command::new(checker)
        .args(checker_args)
        .arg(target_dir)
        .output()
        .map_err(|e| format!("cannot run {}: {e}", checker.display()))?;
    // Exit 2 can mean either a state cutoff or a checker error.
    let stdout = String::from_utf8_lossy(&go_out.stdout);
    let go_json = stdout.trim();
    let report = Json::parse(go_json).map_err(|e| {
        format!(
            "invalid Go checker report: {e}\n{}",
            String::from_utf8_lossy(&go_out.stderr)
        )
    })?;
    let go = CheckStatus::read(report.get("outcome").text());
    if go_out.status.code() != Some(go.code().into())
        || (go == CheckStatus::Pass) != (report.get("verdict").text() == "pass")
    {
        return Err("Go checker status and verdict disagree".into());
    }
    overall = overall.max(go);
    let exit_code = overall.code();
    let verdict = if overall == CheckStatus::Pass {
        "\"pass\""
    } else {
        "null"
    };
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
        verbose,
        watch: false,
        on_host: false,
        rattle_deps: false,
        backend: Some(Backend::Rustc),
        target: None,
        release: false,
        edition: None,
        target_cpu: None,
        verdict: None,
        trust_deps: false,
        output: None,
        bin: None,
        bench: None,
        lib: false,
        selection: crate::cargo::Selection::default(),
        passthrough: passthrough.to_vec(),
        arch: None,
        optimize: false,
        prove: false,
        strict: false,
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
