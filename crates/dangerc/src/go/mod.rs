//! First-class Go support alongside Rust and Rattle:
//! - Auto-detects `go.mod` modules and standalone `*.go` files
//! - Compiles `.dg` models directly to idiomatic Go (`emit.rs`)
//! - Integrates `.dg` files into existing Go modules with zero working-tree pollution via `go -overlay`
//! - Runs `danger-go-check` to model-check existing Go programs for deadlocks, goroutine leaks,
//!   closed-channel panics, lock-order inversions, data races, and `//danger:invariant` violations.

pub(crate) mod emit;
pub(crate) mod guide;
mod driver;
mod vet;

use std::collections::hash_map::DefaultHasher;
use std::ffi::OsString;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use crate::ast::Only;
use crate::cli::quoted;
use crate::home::Home;
use crate::{helpers, sema, Source};

use self::driver::{drive_dg_go_backend, drive_emit_go, drive_go_dir, drive_go_file, drive_go_module, takes_danger_value};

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
                let label = rel
                    .with_extension("")
                    .to_string_lossy()
                    .replace('\\', "/");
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
    if let Some(s) = native_program.shared.iter().find(|s| matches!(s.kind, crate::ast::SharedKind::Mutex { len: Some(_), .. })) {
        return Err(located(crate::diag::Error::at(s.line, "the Go back end does not yet emit an array of locks")));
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

    let overlay_json = format!("{{\n  \"Replace\": {{\n{}\n  }}\n}}\n", replace_entries.join(",\n"));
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
pub(super) fn has_root_go_or_dg_files(dir: &Path) -> bool {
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
            && entry
                .path()
                .extension()
                .is_some_and(|ext| ext == "go")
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
pub(super) fn normalize_go_check_target(mod_dir: &Path, pkg: &OsString) -> PathBuf {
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
                || p.file_name().is_some_and(|n| n == "go.mod" || n == "Cargo.toml")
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
            if force_go && p.extension().is_some_and(|e| e == "dg") && matches!(cmd.as_str(), "build" | "run") {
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

