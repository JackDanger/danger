//! Zero-overhead local incremental build path for Cargo packages using
//! `--backend rattle` (persistent `rattle build --incremental` daemon) and
//! `--backend rattle-o3` (direct local `rattle build -O3` with prebuilt stdlib).

use super::{
    dg_modules, host, is_immutable_package, metadata, prepare_units, scripts, units,
    PrepareOptions, Request,
};
use crate::backend::{self, Backend};
use crate::cli::toolchain::sha256_bytes;
use crate::daemon::{self, DirectRattleSpec, FileStamp};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

const PLAN_VERSION: &str = "fast-plan-v2";

struct FastPlan {
    // Only plans with a closed set of inputs may bypass Cargo next time.
    reusable: bool,
    program: String,
    daemon_output: PathBuf,
    stage_dir: PathBuf,
    rattle_path: PathBuf,
    rattle_stamp: FileStamp,
    stdlib_key: String,
    /// Metadata, staged inputs and outputs. None means the file was absent.
    watched_files: Vec<(PathBuf, Option<FileStamp>)>,
    /// Local source inventories also capture Cargo’s auto-discovered targets.
    local_dirs: Vec<PathBuf>,
    local_files: Vec<(PathBuf, FileStamp)>,
    /// Map staged crate name -> original package directory (for clean diagnostic paths).
    origins: HashMap<String, PathBuf>,
    user_specs: Vec<String>,
    extra_options: Vec<String>,
}

/// Attempts a fast local Rattle build for a Cargo package (both executables and `--lib`).
/// Returns `Ok(Some(Product))` when handled, or `Ok(None)` to fall back
/// to the standard remote/script pipeline.
pub(super) fn try_local_rattle(
    request: &Request,
    host_cfg: &backend::BuildHost,
    work: &Path,
    verbose: bool,
) -> Result<Option<super::Product>, String> {
    if !matches!(request.backend, Backend::Rattle | Backend::RattleO3) || request.verdict {
        return Ok(None);
    }
    let Some(tc) = host_cfg.local_toolchain() else {
        return Ok(None);
    };

    let started = Instant::now();
    let canonical_manifest = request
        .manifest
        .canonicalize()
        .unwrap_or_else(|_| request.manifest.clone());

    let plan_key = compute_key(
        &canonical_manifest,
        request.bin.as_deref(),
        request.lib,
        request.backend.name(),
        request.target.name(),
        request.release,
        &request.selection.arguments(),
    );
    let daemon_key = compute_key(
        &canonical_manifest,
        request.bin.as_deref(),
        request.lib,
        "rattle",
        request.target.name(),
        request.release,
        &request.selection.arguments(),
    );

    let (stdlib_key, stdlib_specs) =
        daemon::ensure_stdlib_built(&tc, request.target, request.release)?;

    let plan_path = work.join(format!("fast-plan-{plan_key}.txt"));
    let plan = match load_plan(&plan_path).and_then(|mut plan| {
        refresh_plan(&mut plan, &plan_path, work, &tc.rattle, &stdlib_key).then_some(plan)
    }) {
        Some(cached) => {
            if verbose {
                eprintln!(
                    "danger: fast plan hit ({:.1} ms)",
                    started.elapsed().as_secs_f64() * 1000.0
                );
            }
            cached
        }
        None => {
            // A failed replan can leave a partially refreshed staging tree.
            // The previous descriptor must not point into it on a later run.
            if plan_path.exists() {
                fs::remove_file(&plan_path)
                    .map_err(|e| format!("cannot retire {}: {e}", plan_path.display()))?;
            }
            let Some(built) =
                build_plan(request, &tc.rattle, &stdlib_key, &plan_key, work, verbose)?
            else {
                return Ok(None);
            };
            if built.reusable {
                save_plan(&plan_path, &built)?;
            }
            built
        }
    };

    let stage_units = plan.stage_dir.join("units");
    let origins = plan.origins.clone();
    let rewrite = move |buf: &mut Vec<u8>| {
        rewrite_staged_paths(buf, &stage_units, &origins);
    };

    let is_lib = request.lib
        || plan
            .daemon_output
            .file_name()
            .is_some_and(|n| n == "__dg_lib_check.bin");
    let spec = DirectRattleSpec {
        rattle: tc.rattle.clone(),
        backend: request.backend,
        target: request.target,
        crate_name: if is_lib {
            "__dg_lib_check".to_string()
        } else {
            plan.program.clone()
        },
        output: plan.daemon_output.clone(),
        stdlib_specs,
        user_specs: plan.user_specs.clone(),
        extra_options: plan.extra_options.clone(),
        work_dir: Some(plan.stage_dir.clone()),
    };

    let build_started = Instant::now();
    if request.backend == Backend::Rattle && daemon::enabled() {
        let kind = if is_lib { "cargo-lib" } else { "cargo" };
        let label = format!("{kind}:{} ({})", plan.program, canonical_manifest.display());
        daemon::run_via_daemon(&daemon_key, &label, &stdlib_key, &spec, Some(&rewrite))?;
    } else {
        daemon::run_direct_once(&spec, Some(&rewrite))?;
    }

    let elapsed = build_started.elapsed().as_secs_f64();
    if elapsed < 1.0 {
        eprintln!(
            "danger: {} (unproved) back end {:.1} ms",
            request.backend.name(),
            elapsed * 1000.0
        );
    } else {
        eprintln!(
            "danger: {} (unproved) back end {:.1} s",
            request.backend.name(),
            elapsed
        );
    }

    if is_lib {
        return Ok(Some(super::Product::Library));
    }

    let final_output = match &request.output {
        Some(dest) => {
            daemon::copy_or_link_executable(&plan.daemon_output, dest)?;
            dest.clone()
        }
        None => plan.daemon_output.clone(),
    };

    Ok(Some(super::Product::Executable(final_output)))
}

/// Runs `rattle build --watch` in the foreground for a Cargo package using the
/// prebuilt stdlib cache and direct workspace source paths.
pub(super) fn watch_local_rattle(
    request: &Request,
    host_cfg: &backend::BuildHost,
    work: &Path,
    verbose: bool,
) -> Result<(), String> {
    if request.backend != Backend::Rattle {
        return Err("--watch requires --backend rattle".into());
    }
    if request.verdict {
        return Err(
            "--watch does not support --verdict (omit --verdict or pass --unproved)".into(),
        );
    }
    let Some(tc) = host_cfg.local_toolchain() else {
        return Err(
            "--watch requires a local Rattle toolchain. Install one with `danger toolchain install`."
                .into(),
        );
    };

    let canonical_manifest = request
        .manifest
        .canonicalize()
        .unwrap_or_else(|_| request.manifest.clone());

    let plan_key = compute_key(
        &canonical_manifest,
        request.bin.as_deref(),
        request.lib,
        request.backend.name(),
        request.target.name(),
        request.release,
        &request.selection.arguments(),
    );

    let (stdlib_key, stdlib_specs) =
        daemon::ensure_stdlib_built(&tc, request.target, request.release)?;

    let plan_path = work.join(format!("fast-plan-{plan_key}.txt"));
    let plan = match load_plan(&plan_path).and_then(|mut plan| {
        refresh_plan(&mut plan, &plan_path, work, &tc.rattle, &stdlib_key).then_some(plan)
    }) {
        Some(cached) => cached,
        None => {
            if plan_path.exists() {
                fs::remove_file(&plan_path)
                    .map_err(|e| format!("cannot retire {}: {e}", plan_path.display()))?;
            }
            let Some(built) =
                build_plan(request, &tc.rattle, &stdlib_key, &plan_key, work, verbose)?
            else {
                return Err("`--watch` does not support packages that link native libraries yet; run `danger build --backend rattle` without `--watch`".into());
            };
            if built.reusable {
                save_plan(&plan_path, &built)?;
            }
            built
        }
    };

    if !plan.origins.is_empty() && verbose {
        eprintln!(
            "danger: note: {} crate(s) are staged (proc-macros or build scripts); restart --watch after changing Cargo.toml or macro inputs",
            plan.origins.len()
        );
    }

    let stage_units = plan.stage_dir.join("units");
    let origins = plan.origins.clone();
    let rewriter: daemon::OwnedStderrRewriter = Box::new(move |buf: &mut Vec<u8>| {
        rewrite_staged_paths(buf, &stage_units, &origins);
    });

    let spec = DirectRattleSpec {
        rattle: tc.rattle.clone(),
        backend: request.backend,
        target: request.target,
        crate_name: if request.lib {
            "__dg_lib_check".to_string()
        } else {
            plan.program.clone()
        },
        output: plan.daemon_output.clone(),
        stdlib_specs,
        user_specs: plan.user_specs.clone(),
        extra_options: plan.extra_options.clone(),
        work_dir: Some(plan.stage_dir.clone()),
    };

    daemon::run_watch(
        &spec,
        request.output.as_deref(),
        request.lib,
        Some(rewriter),
    )
}

fn compute_key(
    manifest: &Path,
    bin: Option<&str>,
    lib: bool,
    backend: &str,
    target: &str,
    release: bool,
    selection_args: &[String],
) -> String {
    let mut s = format!(
        "cargo-fast-v2\n{}\n{}\n{lib}\n{backend}\n{target}\n{release}\nexe={}\n",
        manifest.display(),
        bin.unwrap_or(""),
        daemon::current_exe_stamp(),
    );
    // The same manifest can be built from different Cargo configuration
    // roots or with a different compiler/toolchain selected.
    for config in metadata::cargo_config_files() {
        s.push_str(&format!("config={:?}\n", config));
    }
    for key in [
        "RUSTUP_TOOLCHAIN",
        "RUSTC",
        "RUSTFLAGS",
        "CARGO_ENCODED_RUSTFLAGS",
    ] {
        s.push_str(&format!("{key}={:?}\n", std::env::var_os(key)));
    }
    for a in selection_args {
        s.push_str(a);
        s.push('\n');
    }
    sha256_bytes(s.as_bytes())[..24].to_string()
}

fn build_plan(
    request: &Request,
    rattle_path: &Path,
    stdlib_key: &str,
    plan_key: &str,
    work: &Path,
    verbose: bool,
) -> Result<Option<FastPlan>, String> {
    let platform = metadata::TargetPlatform::for_build(request.target, true);
    let started = Instant::now();
    let mut graph = metadata::Graph::load(&request.manifest, work, &request.selection, platform)?;
    let root_pkg = graph.package(&graph.root)?;
    let effective_lib = request.lib
        || (request.bin.is_none() && root_pkg.bins.is_empty() && root_pkg.lib.is_some());
    let mut effective_request = request.clone();
    effective_request.lib = effective_lib;
    let request = &effective_request;
    let has_dg = !dg_modules(&root_pkg.dir)?.is_empty();
    if verbose {
        eprintln!(
            "danger: cargo metadata {:.2} s, {} packages",
            started.elapsed().as_secs_f64(),
            graph.packages.len()
        );
    }
    let (units_initial, _) = units(&graph, request)?;
    super::panic::resolve(&graph, &units_initial, request)?;
    let started = Instant::now();
    let bin_name = if request.lib {
        None
    } else {
        units_initial.last().map(|u| u.target.name.clone())
    };
    let report = scripts::run(
        &graph,
        work,
        &request.selection,
        bin_name.as_deref(),
        request.release,
        has_dg,
    )?;
    graph.narrow_to_artifacts(&report.artifacts);
    let outputs = report.outputs;
    let (units_list, macros) = units(&graph, request)?;
    if verbose {
        eprintln!(
            "danger: build scripts {:.1} s, {} ran",
            started.elapsed().as_secs_f64(),
            outputs.len()
        );
    }
    if request.backend == Backend::Rattle
        && request.target == backend::Target::X86_64
        && units_list.iter().any(|u| {
            outputs
                .get(&u.package)
                .is_some_and(|o| !o.linked_libs.is_empty())
        })
    {
        return Ok(None);
    }
    let started = Instant::now();
    let crates = host::build(&graph, &outputs, work, &macros)?;
    let prep = PrepareOptions {
        release: request.release,
        model_check: None,
        allow_native_links: false,
        is_local_host: true,
    };
    let (prepared, stats) = prepare_units(&graph, work, &units_list, &outputs, &crates, &prep)?;
    if verbose {
        eprintln!(
            "danger: {} procedural macro crates, {} expansions, {} crates prepared ({} cached) {:.1} s",
            crates.len(),
            prepared.expansions,
            units_list.len(),
            stats.cached,
            started.elapsed().as_secs_f64()
        );
    }

    let stage_dir = work.join("inc-stage").join(plan_key);
    let stage_units_dir = stage_dir.join("units");
    fs::create_dir_all(&stage_units_dir)
        .map_err(|e| format!("cannot create {}: {e}", stage_units_dir.display()))?;

    // Sync only non-direct crates into persistent `inc-stage/<plan_key>/units/<name>`
    // preserving mtimes of unchanged files so Rattle's incremental session stays warm!
    let mut active_staged_names = HashSet::new();
    let mut watch_set: BTreeMap<PathBuf, Option<FileStamp>> = BTreeMap::new();
    let mut add_watch = |path: PathBuf| {
        let stamp = FileStamp::of(&path);
        watch_set.insert(path, stamp);
    };
    let mut user_specs = Vec::with_capacity(units_list.len());
    let mut local_dirs = Vec::new();
    let mut direct_manifest_dirs: HashMap<String, PathBuf> = HashMap::new();

    for unit in &units_list {
        let pkg = graph.package(&unit.package)?;
        if !is_immutable_package(&pkg.id) {
            local_dirs.push(pkg.dir.clone());
        }
        let is_direct = prepared.direct_units.contains(&unit.name);
        let root_path = if is_direct {
            direct_manifest_dirs.insert(unit.name.clone(), pkg.dir.clone());
            unit.target.root.clone()
        } else {
            active_staged_names.insert(unit.name.clone());
            let src_unit = prepared.dir.join("units").join(&unit.name);
            let dst_unit = stage_units_dir.join(&unit.name);
            sync_dir_if_changed(&src_unit, &dst_unit, &mut |dest| {
                // Include literal resources such as .inc / .bin files. They
                // can change the rewritten source without editing any Rust.
                if !is_immutable_package(&pkg.id) {
                    let relative = dest
                        .strip_prefix(&dst_unit)
                        .expect("inside the staged unit");
                    add_watch(pkg.dir.join(relative));
                }
                add_watch(dest.to_owned());
            })?;
            let relative = unit
                .target
                .root
                .strip_prefix(&pkg.dir)
                .map_err(|_| format!("{}'s root is outside its folder", pkg.name))?;
            dst_unit.join(relative)
        };
        let mut deps = String::from("core,std");
        for (_, dep) in &unit.deps {
            deps.push(',');
            deps.push_str(dep);
        }
        user_specs.push(format!("{}={},{}", unit.name, root_path.display(), deps));
    }

    if request.lib {
        let lib_check_rs = stage_dir.join("__dg_lib_check.rs");
        let stub = "fn main() {}\n";
        if fs::read_to_string(&lib_check_rs).ok().as_deref() != Some(stub) {
            fs::write(&lib_check_rs, stub)
                .map_err(|e| format!("cannot write {}: {e}", lib_check_rs.display()))?;
        }
        add_watch(lib_check_rs.clone());
        user_specs.push(format!(
            "__dg_lib_check={},core,std,{}",
            lib_check_rs.display(),
            prepared.program
        ));
    }

    // Remove any obsolete crate directories from previous plans.
    if let Ok(entries) = fs::read_dir(&stage_units_dir) {
        for entry in entries.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if !active_staged_names.contains(&name) {
                let _ = fs::remove_dir_all(entry.path());
            }
        }
    }

    // Load options written by prepare_units, expanding `@DIR@` to `stage_dir`
    // and pointing direct crates' `CARGO_MANIFEST_DIR` at their real package dir.
    let options_text = fs::read_to_string(prepared.dir.join("options.txt"))
        .map_err(|e| format!("cannot read options.txt: {e}"))?;
    let stage_str = stage_dir.to_string_lossy();
    let raw_opts: Vec<String> = options_text
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| l.replace("@DIR@", &stage_str))
        .collect();
    let mut extra_options = Vec::with_capacity(raw_opts.len());
    let mut idx = 0;
    while idx < raw_opts.len() {
        if raw_opts[idx] == "--env" && idx + 1 < raw_opts.len() {
            let val = &raw_opts[idx + 1];
            if let Some((crate_name, rest)) = val.split_once('/') {
                if rest.starts_with("CARGO_MANIFEST_DIR=") {
                    if let Some(real_dir) = direct_manifest_dirs.get(crate_name) {
                        extra_options.push("--env".to_string());
                        extra_options.push(format!(
                            "{crate_name}/CARGO_MANIFEST_DIR={}",
                            real_dir.display()
                        ));
                        idx += 2;
                        continue;
                    }
                }
            }
        }
        extra_options.push(raw_opts[idx].clone());
        idx += 1;
    }

    // Cargo discovers workspace roots and configuration in ancestors.
    // Watch absent candidates so adding a file invalidates the plan too.
    if let Some(ws_dir) = graph.manifest.parent() {
        for anc in ws_dir.ancestors() {
            add_watch(anc.join("Cargo.toml"));
            add_watch(anc.join("Cargo.lock"));
        }
    }
    for file in metadata::cargo_config_files() {
        add_watch(file);
    }
    if let Ok(danger) = std::env::current_exe() {
        add_watch(danger);
    }
    for pkg in graph.packages.values() {
        if !is_immutable_package(&pkg.id) {
            add_watch(pkg.dir.join("Cargo.toml"));
            add_watch(pkg.dir.join("build.rs"));
        }
    }

    local_dirs.sort();
    local_dirs.dedup();
    let mut local_files = Vec::new();
    for dir in &local_dirs {
        collect_local_code_files(dir, work, &mut local_files)?;
    }
    local_files.sort_by(|a, b| a.0.cmp(&b.0));

    let rattle_stamp = FileStamp::of(rattle_path)
        .ok_or_else(|| format!("cannot stat Rattle compiler {}", rattle_path.display()))?;

    let release = if request.release { "-release" } else { "" };
    let daemon_output = if request.lib {
        stage_dir.join("__dg_lib_check.bin")
    } else {
        work.join(format!(
            "{}-{}{release}",
            prepared.program,
            request.backend.name()
        ))
    };

    // Build scripts own arbitrary rerun-if-changed / rerun-if-env-changed
    // dependencies. Let Cargo decide when to execute them. Macro expansion
    // also depends on host crates outside the target's source inventory.
    let reusable = macros.is_empty() && !graph.packages.values().any(|pkg| pkg.has_build_script);
    Ok(Some(FastPlan {
        reusable,
        program: prepared.program,
        daemon_output,
        stage_dir,
        rattle_path: rattle_path.to_path_buf(),
        rattle_stamp,
        stdlib_key: stdlib_key.to_string(),
        watched_files: watch_set.into_iter().collect(),
        local_dirs,
        local_files,
        origins: prepared.origins,
        user_specs,
        extra_options,
    }))
}

fn refresh_plan(
    plan: &mut FastPlan,
    plan_path: &Path,
    work: &Path,
    rattle_path: &Path,
    stdlib_key: &str,
) -> bool {
    if plan.rattle_path != rattle_path || plan.stdlib_key != stdlib_key || !plan.stage_dir.is_dir()
    {
        return false;
    }
    if FileStamp::of(rattle_path) != Some(plan.rattle_stamp) {
        return false;
    }
    for (path, expected) in &plan.watched_files {
        if FileStamp::of(path) != *expected {
            return false;
        }
    }
    if !plan.local_dirs.is_empty() {
        let mut current = Vec::new();
        for dir in &plan.local_dirs {
            if collect_local_code_files(dir, work, &mut current).is_err() {
                return false;
            }
        }
        current.sort_by(|a, b| a.0.cmp(&b.0));
        if current == plan.local_files {
            return true;
        }
        if current.len() != plan.local_files.len() {
            return false;
        }
        for ((path, stamp), (old_path, old_stamp)) in current.iter().zip(&plan.local_files) {
            if path != old_path {
                return false;
            }
            if stamp != old_stamp {
                // Staged edits already failed the watch check above. A plain
                // direct edit is handled by Rattle's open session. Replan if
                // this edition of the file can now require a Danger rewrite.
                let Ok(text) = fs::read_to_string(path) else {
                    return false;
                };
                if text.contains("include")
                    || !super::forms::rewrite_unsized_ref_wrappers(text.clone())
                        .is_ok_and(|rewritten| rewritten == text)
                {
                    return false;
                }
            }
        }
        // Do the rewrite check only once per direct edit. Failure to cache
        // the new stamps is harmless. The next invocation will recheck.
        plan.local_files = current;
        let _ = save_plan(plan_path, plan);
    }
    true
}

fn collect_local_code_files(
    dir: &Path,
    skip_work: &Path,
    out: &mut Vec<(PathBuf, FileStamp)>,
) -> Result<(), String> {
    fn walk(
        root: &Path,
        dir: &Path,
        skip_work: &Path,
        out: &mut Vec<(PathBuf, FileStamp)>,
    ) -> Result<(), String> {
        if dir == skip_work {
            return Ok(());
        }
        let entries =
            fs::read_dir(dir).map_err(|e| format!("cannot read {}: {e}", dir.display()))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("cannot inspect {}: {e}", dir.display()))?;
            let ft = entry
                .file_type()
                .map_err(|e| format!("cannot inspect {}: {e}", entry.path().display()))?;
            if ft.is_symlink() {
                continue;
            }
            let path = entry.path();
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name.starts_with('.') || matches!(name.as_ref(), "target" | "node_modules") {
                continue;
            }
            if ft.is_dir() {
                if dir == root && matches!(name.as_ref(), "tests" | "examples" | "benches" | "fuzz")
                {
                    continue;
                }
                walk(root, &path, skip_work, out)?;
            } else if ft.is_file()
                && matches!(
                    path.extension().and_then(|e| e.to_str()),
                    Some("rs" | "rt" | "dg")
                )
            {
                if let Some(st) = FileStamp::of(&path) {
                    out.push((path, st));
                }
            }
        }
        Ok(())
    }
    walk(dir, dir, skip_work, out)
}

/// Syncs `src` into `dst`, writing files ONLY when their contents differ so
/// unchanged files preserve their mtimes for `rattle build --incremental`.
fn sync_dir_if_changed(
    src: &Path,
    dst: &Path,
    watch: &mut impl FnMut(&Path),
) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("cannot create {}: {e}", dst.display()))?;
    let mut expected_entries = HashSet::new();
    for entry in fs::read_dir(src).map_err(|e| format!("cannot read {}: {e}", src.display()))? {
        let entry = entry.map_err(|e| format!("cannot read {}: {e}", src.display()))?;
        let name = entry.file_name();
        expected_entries.insert(name.clone());
        let src_path = entry.path();
        let dst_path = dst.join(&name);
        let ft = entry.file_type().map_err(|e| e.to_string())?;
        if ft.is_dir() {
            sync_dir_if_changed(&src_path, &dst_path, watch)?;
        } else if ft.is_file() {
            let new_bytes = fs::read(&src_path)
                .map_err(|e| format!("cannot read {}: {e}", src_path.display()))?;
            let same = fs::read(&dst_path)
                .map(|old| old == new_bytes)
                .unwrap_or(false);
            if !same {
                fs::write(&dst_path, &new_bytes)
                    .map_err(|e| format!("cannot write {}: {e}", dst_path.display()))?;
            }
            watch(&dst_path);
        }
    }
    if let Ok(entries) = fs::read_dir(dst) {
        for entry in entries.flatten() {
            if !expected_entries.contains(&entry.file_name()) {
                let p = entry.path();
                if p.is_dir() {
                    let _ = fs::remove_dir_all(p);
                } else {
                    let _ = fs::remove_file(p);
                }
            }
        }
    }
    Ok(())
}

fn rewrite_staged_paths(buf: &mut Vec<u8>, stage_units: &Path, origins: &HashMap<String, PathBuf>) {
    let Ok(text) = std::str::from_utf8(buf) else {
        return;
    };
    let prefix = format!("{}/", stage_units.display());
    if !text.contains(&prefix) {
        return;
    }
    let mut replaced = text.to_string();
    for (crate_name, origin) in origins {
        let from = format!("{prefix}{crate_name}/");
        let to = format!("{}/", origin.display());
        if replaced.contains(&from) {
            replaced = replaced.replace(&from, &to);
        }
    }
    *buf = replaced.into_bytes();
}

fn save_plan(path: &Path, plan: &FastPlan) -> Result<(), String> {
    let mut out = String::new();
    out.push_str(&format!("v={PLAN_VERSION}\n"));
    out.push_str(&format!("program={}\n", plan.program));
    out.push_str(&format!("daemon_output={}\n", plan.daemon_output.display()));
    out.push_str(&format!("stage_dir={}\n", plan.stage_dir.display()));
    out.push_str(&format!(
        "rattle={}|{}\n",
        plan.rattle_path.display(),
        plan.rattle_stamp.encode()
    ));
    out.push_str(&format!("stdlib={}\n", plan.stdlib_key));
    for (p, st) in &plan.watched_files {
        let st_s = st.map(FileStamp::encode).unwrap_or_else(|| "absent".into());
        out.push_str(&format!("watch={}|{st_s}\n", p.display()));
    }
    for d in &plan.local_dirs {
        out.push_str(&format!("local_dir={}\n", d.display()));
    }
    for (p, st) in &plan.local_files {
        out.push_str(&format!("local_file={}|{}\n", p.display(), st.encode()));
    }
    for (k, v) in &plan.origins {
        out.push_str(&format!("origin={k}|{}\n", v.display()));
    }
    for s in &plan.user_specs {
        out.push_str(&format!("spec={s}\n"));
    }
    for o in &plan.extra_options {
        out.push_str(&format!("opt={o}\n"));
    }
    let digest = sha256_bytes(out.as_bytes());
    out.push_str(&format!("checksum={digest}\n"));
    let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
    fs::write(&tmp, out).map_err(|e| format!("cannot write {}: {e}", tmp.display()))?;
    fs::rename(&tmp, path).map_err(|e| format!("cannot save {}: {e}", path.display()))?;
    Ok(())
}

fn load_plan(path: &Path) -> Option<FastPlan> {
    let text = fs::read_to_string(path).ok()?;
    let (text, checksum) = text.strip_suffix('\n')?.rsplit_once("checksum=")?;
    if sha256_bytes(text.as_bytes()) != checksum {
        return None;
    }
    let mut version_ok = false;
    let mut program = None;
    let mut daemon_output = None;
    let mut stage_dir = None;
    let mut rattle = None;
    let mut stdlib_key = None;
    let mut watched_files = Vec::new();
    let mut local_dirs = Vec::new();
    let mut local_files = Vec::new();
    let mut origins = HashMap::new();
    let mut user_specs = Vec::new();
    let mut extra_options = Vec::new();

    for line in text.lines() {
        let (key, val) = line.split_once('=')?;
        match key {
            "v" => version_ok = val == PLAN_VERSION,
            "program" => program = Some(val.to_string()),
            "daemon_output" => daemon_output = Some(PathBuf::from(val)),
            "stage_dir" => stage_dir = Some(PathBuf::from(val)),
            "rattle" => {
                let (p, st) = val.rsplit_once('|')?;
                rattle = Some((PathBuf::from(p), FileStamp::decode(st)?));
            }
            "stdlib" => stdlib_key = Some(val.to_string()),
            "watch" => {
                let (p, st) = val.rsplit_once('|')?;
                let stamp = if st == "absent" {
                    None
                } else {
                    Some(FileStamp::decode(st)?)
                };
                watched_files.push((PathBuf::from(p), stamp));
            }
            "local_dir" => local_dirs.push(PathBuf::from(val)),
            "local_file" => {
                let (p, st) = val.rsplit_once('|')?;
                local_files.push((PathBuf::from(p), FileStamp::decode(st)?));
            }
            "origin" => {
                let (k, v) = val.split_once('|')?;
                origins.insert(k.to_string(), PathBuf::from(v));
            }
            "spec" => user_specs.push(val.to_string()),
            "opt" => extra_options.push(val.to_string()),
            _ => {}
        }
    }
    if !version_ok {
        return None;
    }
    let (rattle_path, rattle_stamp) = rattle?;
    Some(FastPlan {
        reusable: true,
        program: program?,
        daemon_output: daemon_output?,
        stage_dir: stage_dir?,
        rattle_path,
        rattle_stamp,
        stdlib_key: stdlib_key?,
        watched_files,
        local_dirs,
        local_files,
        origins,
        user_specs,
        extra_options,
    })
}
