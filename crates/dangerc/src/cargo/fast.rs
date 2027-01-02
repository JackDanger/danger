//! Zero-overhead local incremental build path for Cargo packages using
//! `--backend rattle` (persistent `rattle build --incremental` daemon) and
//! `--backend rattle-o3` (direct local `rattle build -O3` with prebuilt stdlib).

use super::{
    collect_dir_files, dg_modules, host, image, is_immutable_package, metadata, prepare_units, scripts, units,
    PrepareOptions, Request,
};
use crate::backend::{self, Backend};
use crate::cli::toolchain::sha256_bytes;
use crate::daemon::{self, DirectRattleSpec, FileStamp};
use super::files::{Alone, Inputs};
use super::json::Json;
use super::listing::Listing;
use super::reuse::Made;
use super::scripts::Said;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

const PLAN_VERSION: &str = "fast-plan-v14";

struct LazyAlone {
    package_dir: PathBuf,
    has_again: bool,
    has_out_dir: bool,
    raw: String,
    parsed: OnceCell<Option<Alone>>,
}

impl LazyAlone {
    fn from_alone(alone: Alone) -> Option<Self> {
        let package_dir = alone.scope.source_dir.as_ref()?.1.clone();
        let has_again = !alone.linked.again.is_empty();
        let has_out_dir = alone.scope.out_dir.is_some();
        let raw = alone.json();
        let parsed = OnceCell::new();
        let _ = parsed.set(Some(alone));
        Some(Self { package_dir, has_again, has_out_dir, raw, parsed })
    }

    fn from_line(val: &str) -> Option<Self> {
        let (dir, rest) = val.split_once('|')?;
        let (again, rest) = rest.split_once('|')?;
        let (out_dir, raw) = rest.split_once('|')?;
        let has_again = match again {
            "1" => true,
            "0" => false,
            _ => return None,
        };
        let has_out_dir = match out_dir {
            "1" => true,
            "0" => false,
            _ => return None,
        };
        Some(Self {
            package_dir: PathBuf::from(dir),
            has_again,
            has_out_dir,
            raw: raw.to_owned(),
            parsed: OnceCell::new(),
        })
    }

    fn encode(&self) -> String {
        format!(
            "{}|{}|{}|{}",
            self.package_dir.display(),
            u8::from(self.has_again),
            u8::from(self.has_out_dir),
            self.raw
        )
    }

    fn get(&self) -> Option<&Alone> {
        self.parsed
            .get_or_init(|| Json::parse(&self.raw).ok().and_then(|json| Alone::read(&json)))
            .as_ref()
    }
}

struct FastPlan {
    reusable: bool,
    scripts: PathBuf,
    said: Said,
    program: String,
    daemon_output: PathBuf,
    stage_dir: PathBuf,
    rattle_path: PathBuf,
    rattle_stamp: FileStamp,
    stdlib_key: String,
    panics: super::panic::Panics,
    root_unwinds: BTreeMap<PathBuf, bool>,
    watched_files: Vec<(PathBuf, Option<FileStamp>)>,
    local_dirs: Vec<PathBuf>,
    local: Listing,
    resource_dirs: Vec<PathBuf>,
    resources: Listing,
    origins: HashMap<String, PathBuf>,
    alone: Vec<LazyAlone>,
    macro_sources: Inputs,
    names: BTreeMap<PathBuf, String>,
    user_specs: Vec<String>,
    extra_options: Vec<String>,
}

impl FastPlan {
    fn set_scripts(&mut self, said: Option<(PathBuf, Said)>) {
        self.reusable = said.is_some();
        (self.scripts, self.said) = said.unwrap_or_default();
    }
}

pub(super) enum Outcome {
    Built(super::Product),
    NeedHostedImage(PathBuf),
    Fallback,
}

enum PlanBuild {
    Ready(Box<FastPlan>, String, Vec<String>),
    NeedHostedImage(PathBuf),
}

pub(super) fn try_local_rattle(
    request: &Request,
    host_cfg: &backend::BuildHost,
    work: &Path,
    verbose: bool,
) -> Result<Outcome, String> {
    build_here(request, host_cfg, work, verbose, true)
}

fn panics_label(panics: super::panic::Panics) -> &'static str {
    match panics {
        super::panic::Panics::Abort => "abort",
        super::panic::Panics::UnwindMarked => "marked",
        super::panic::Panics::UnwindAll => "all",
    }
}

fn parse_panics_label(label: &str) -> Option<super::panic::Panics> {
    match label {
        "abort" => Some(super::panic::Panics::Abort),
        "marked" => Some(super::panic::Panics::UnwindMarked),
        "all" => Some(super::panic::Panics::UnwindAll),
        _ => None,
    }
}

fn mark_unwind_source(text: &str) -> String {
    if super::panic::has_attribute(text) {
        return text.to_owned();
    }
    let (bom, body) = match text.strip_prefix('\u{FEFF}') {
        Some(rest) => ("\u{FEFF}", rest),
        None => ("", text),
    };
    if super::tokens::is_shebang(body) {
        if let Some((first, rest)) = body.split_once('\n') {
            return format!("{bom}{first}\n#![panic(unwind)] {rest}");
        }
        return format!("{bom}{body}\n#![panic(unwind)]\n");
    }
    format!("{bom}#![panic(unwind)] {body}")
}

fn build_here(
    request: &Request,
    host_cfg: &backend::BuildHost,
    work: &Path,
    verbose: bool,
    may_be_early: bool,
) -> Result<Outcome, String> {
    if !matches!(request.backend, Backend::Rattle | Backend::RattleO3)
        || request.verdict
    {
        return Ok(Outcome::Fallback);
    }
    let Some(tc) = host_cfg.local_toolchain() else {
        return Ok(Outcome::Fallback);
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
    let base_daemon_key = compute_key(
        &canonical_manifest,
        request.bin.as_deref(),
        request.lib,
        "rattle",
        request.target.name(),
        request.release,
        &request.selection.arguments(),
    );

    let plan_path = work.join(format!("fast-plan-{plan_key}.txt"));
    let mut checking = None;
    let cached_hit = load_plan(&plan_path).and_then(|mut plan| {
        let (stdlib_key, stdlib_specs) = daemon::ensure_stdlib_built(
            &tc,
            request.target,
            request.release,
            plan.panics,
        )
        .ok()?;
        refresh_plan(&mut plan, &plan_path, work, &tc.rattle, &stdlib_key)
            .then_some((plan, stdlib_key, stdlib_specs))
    });
    let (mut plan, stdlib_key, stdlib_specs) = match cached_hit {
        Some((cached, stdlib_key, stdlib_specs)) => {
            if verbose {
                eprintln!(
                    "danger: fast plan hit ({:.1} ms)",
                    started.elapsed().as_secs_f64() * 1000.0
                );
            }
            (Box::new(cached), stdlib_key, stdlib_specs)
        }
        None => {
            // A failed replan can leave a partially refreshed staging tree.
            // The previous descriptor must not point into it on a later run.
            if plan_path.exists() {
                fs::remove_file(&plan_path).map_err(|e| format!("cannot retire {}: {e}", plan_path.display()))?;
            }
            match build_plan(
                request,
                &tc,
                &plan_key,
                work,
                verbose,
                may_be_early.then_some(&mut checking),
            )? {
                PlanBuild::Ready(built, stdlib_key, stdlib_specs) => {
                    if built.reusable {
                        save_plan(&plan_path, &built)?;
                    }
                    (built, stdlib_key, stdlib_specs)
                }
                PlanBuild::NeedHostedImage(path) => return Ok(Outcome::NeedHostedImage(path)),
            }
        }
    };
    let daemon_key = match plan.panics {
        super::panic::Panics::Abort => base_daemon_key,
        super::panic::Panics::UnwindMarked => format!("{base_daemon_key}-uw"),
        super::panic::Panics::UnwindAll => format!("{base_daemon_key}-ua"),
    };

    let stage_units = plan.stage_dir.join("units");
    let origins = plan.origins.clone();
    let told = Cell::new(None);
    let (is_checking, held) = (checking.is_some(), RefCell::new(Vec::new()));
    let rewrite = |buf: &mut Vec<u8>| {
        if let Some(it) = Foreign::told_in(buf) {
            told.set(Some(it));
            buf.clear();
        }
        rewrite_staged_paths(buf, &stage_units, &origins);
        if is_checking {
            // Cargo's own words on a bad program are the better ones, so they get to come first.
            held.borrow_mut().append(buf);
        }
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
        proof_facts: daemon::resolve_proof_facts(None),
    };

    let hosted_image = plan
        .extra_options
        .windows(2)
        .find(|w| w[0] == "--image")
        .map(|w| PathBuf::from(&w[1]));
    let build_started = Instant::now();
    let run_result = if request.backend == Backend::Rattle && daemon::enabled() {
        let kind = if is_lib { "cargo-lib" } else { "cargo" };
        let label = format!("{kind}:{} ({})", plan.program, canonical_manifest.display());
        let run = || daemon::run_via_daemon(&daemon_key, &label, &stdlib_key, &spec, Some(&rewrite));
        let first = run();
        match on_demand(&plan.extra_options) {
            // The daemon has compiled everything by now, so it only has to link.
            Some(image) if first.is_err() && told.get() == Some(Foreign::Wanted) => {
                told.set(None);
                image::link(&image).and_then(|()| run())
            }
            _ => first,
        }
    } else {
        let made = Made::of(&spec, &stdlib_key, &plan.stage_dir);
        if made.is_current() {
            Ok(())
        } else {
            made.forget();
            let run = daemon::run_direct_once(&spec, Some(&rewrite));
            let run = match on_demand(&plan.extra_options) {
                Some(image) if run.is_err() && told.get() == Some(Foreign::Wanted) => {
                    told.set(None);
                    image::link(&image).and_then(|()| daemon::link_asked(&spec, &image))
                }
                _ => run,
            };
            if run.is_ok() {
                made.keep();
            }
            run
        }
    };
    let elapsed = build_started.elapsed().as_secs_f64();
    if let Some(checking) = checking {
        let (is_same, (_, said)) = checking.finish()?;
        if !is_same {
            return build_here(request, host_cfg, work, verbose, false);
        }
        plan.set_scripts(said);
        if plan.reusable {
            save_plan(&plan_path, &plan)?;
        }
        let _ = std::io::Write::write_all(&mut std::io::stderr(), &held.borrow());
    }
    // The compiler links only once every crate has compiled, and a library is not linked.
    let is_only_unlinked = is_lib && told.get() == Some(Foreign::Missing);
    if let Err(err) = run_result.or_else(|err| if is_only_unlinked { Ok(()) } else { Err(err) }) {
        let marker = foreign_marker(work, &plan_key);
        let is_marked = marker.is_file();
        match told.get() {
            Some(Foreign::Missing) if !is_marked && request.backend == Backend::Rattle && request.target == backend::Target::X86_64 => {
                fs::write(&marker, "").map_err(|e| format!("cannot write {}: {e}", marker.display()))?;
            }
            Some(Foreign::None) if is_marked => {
                fs::remove_file(&marker).map_err(|e| format!("cannot remove {}: {e}", marker.display()))?;
            }
            Some(Foreign::Missing) => return Err("the program calls foreign code, which with this compiler only `--backend rattle` on x86_64 and `--backend llvm` link".into()),
            Some(Foreign::None) => return Err("a build script links a library that the program calls nothing of, and `--backend rattle` cannot leave it out".into()),
            Some(Foreign::Wanted) => return Err(format!("the compiler asks again for the image of foreign code that it got. {err}")),
            Some(Foreign::Other) | None => {
                if let Some(image_path) = hosted_image.filter(|_| told.get().is_some()) {
                    let _ = fs::remove_file(&image_path);
                    let _ = fs::remove_file(&plan_path);
                    return Ok(Outcome::NeedHostedImage(image_path));
                }
                return Err(err);
            }
        }
        let _ = fs::remove_file(&plan_path);
        return build_here(request, host_cfg, work, verbose, may_be_early);
    }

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
        return Ok(Outcome::Built(super::Product::Library));
    }

    let final_output = match &request.output {
        Some(dest) => {
            daemon::copy_or_link_executable(&plan.daemon_output, dest)?;
            dest.clone()
        }
        None => plan.daemon_output.clone(),
    };

    Ok(Outcome::Built(super::Product::Executable(final_output)))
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
        return Err("--watch does not support --verdict (omit --verdict or pass --unproved)".into());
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

    let plan_path = work.join(format!("fast-plan-{plan_key}.txt"));
    let cached_hit = load_plan(&plan_path).and_then(|mut plan| {
        let (stdlib_key, stdlib_specs) = daemon::ensure_stdlib_built(
            &tc,
            request.target,
            request.release,
            plan.panics,
        )
        .ok()?;
        refresh_plan(&mut plan, &plan_path, work, &tc.rattle, &stdlib_key)
            .then_some((plan, stdlib_specs))
    });
    let (plan, stdlib_specs) = match cached_hit {
        Some((cached, stdlib_specs)) => (Box::new(cached), stdlib_specs),
        None => {
            if plan_path.exists() {
                fs::remove_file(&plan_path)
                    .map_err(|e| format!("cannot retire {}: {e}", plan_path.display()))?;
            }
            match build_plan(
                request,
                &tc,
                &plan_key,
                work,
                verbose,
                None,
            )? {
                PlanBuild::Ready(built, _stdlib_key, stdlib_specs) => {
                    if built.reusable {
                        save_plan(&plan_path, &built)?;
                    }
                    (built, stdlib_specs)
                }
                PlanBuild::NeedHostedImage(_) => {
                    return Err("`--watch` needs a hosted image first; run `danger fast` once to create it".into());
                }
            }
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
        if Foreign::told_in(buf) == Some(Foreign::Wanted) {
            *buf = b"error: the program calls foreign code that is not linked yet; run `danger fast` once, then `--watch` again\n".to_vec();
        }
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
        proof_facts: daemon::resolve_proof_facts(None),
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
    for key in ["RUSTUP_TOOLCHAIN", "RUSTC", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"] {
        s.push_str(&format!("{key}={:?}\n", std::env::var_os(key)));
    }
    for a in selection_args {
        s.push_str(a);
        s.push('\n');
    }
    sha256_bytes(s.as_bytes())[..24].to_string()
}

/// Puts Cargo's check of the root package in `checking` if it still runs. After an error it has ended, and
/// its own error comes first.
#[allow(clippy::too_many_arguments)]
fn build_plan(
    request: &Request,
    tc: &backend::LocalToolchain,
    plan_key: &str,
    work: &Path,
    verbose: bool,
    checking: Option<&mut Option<scripts::Checking>>,
) -> Result<PlanBuild, String> {
    let is_early = checking.is_some();
    let mut started = None;
    let built = make_plan(request, tc, plan_key, work, verbose, is_early, &mut started);
    match (&built, checking) {
        (Ok(PlanBuild::Ready(..)), Some(checking)) => *checking = started,
        _ => {
            if let Some(started) = started {
                let (is_same, _) = started.finish()?;
                if !is_same {
                    return make_plan(request, tc, plan_key, work, verbose, false, &mut None);
                }
            }
        }
    }
    built
}

#[allow(clippy::too_many_arguments)]
fn make_plan(
    request: &Request,
    tc: &backend::LocalToolchain,
    plan_key: &str,
    work: &Path,
    verbose: bool,
    is_early: bool,
    checking: &mut Option<scripts::Checking>,
) -> Result<PlanBuild, String> {
    let rattle_path = &tc.rattle;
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
    let panics = super::panic::resolve(&graph, &units_initial, request)?;
    let unwinds = panics != super::panic::Panics::Abort;
    let (stdlib_key, stdlib_specs) =
        daemon::ensure_stdlib_built(tc, request.target, request.release, panics)?;
    let stdlib_key = stdlib_key.as_str();
    let stdlib_specs = &stdlib_specs;
    let started = Instant::now();
    let bin_name = if request.lib {
        None
    } else {
        units_initial.last().map(|u| u.target.name.clone())
    };
    let (work_bin, selection) = (bin_name.as_deref(), &request.selection);
    let (report, scripts_said) = if is_early {
        let (remembered, still_runs) = scripts::begin(&graph, work, selection, work_bin, request.release, has_dg)?;
        *checking = still_runs;
        remembered
    } else {
        scripts::remembered(&graph, work, selection, work_bin, request.release, has_dg, None)?
    };
    graph.narrow_to_artifacts(&report.artifacts);
    let mut outputs = report.outputs;
    if foreign_marker(work, plan_key).is_file() {
        scripts::link_libc(&mut outputs, &graph.root);
    }
    let (units_list, macros) = units(&graph, request)?;
    let mut macro_sources = Inputs::default();
    for package in graph.reached_from(&macros) {
        let package = graph.package(&package)?;
        if !is_immutable_package(&package.id) {
            macro_sources.path(package.dir.clone());
        }
    }
    if verbose {
        eprintln!(
            "danger: build scripts {:.1} s, {} ran",
            started.elapsed().as_secs_f64(),
            outputs.len()
        );
    }
    let rattle_stamp = FileStamp::of(rattle_path)
        .ok_or_else(|| format!("cannot stat Rattle compiler {}", rattle_path.display()))?;
    let compiler_says = compiler_help(rattle_path);
    // Without a daemon, nothing would be left of a dev build that asks for an image.
    let asks_for_image = !unwinds
        && (request.backend == Backend::RattleO3 || request.backend == Backend::Rattle && daemon::enabled())
        && request.target == backend::Target::X86_64
        && !request.lib
        && !foreign_marker(work, plan_key).is_file()
        && compiler_says.contains(daemon::IMAGE_ON_DEMAND);
    let any_native_links = units_list.iter().any(|u| {
        outputs
            .get(&u.package)
            .is_some_and(|o| !o.linked_libs.is_empty())
    });
    if unwinds && any_native_links {
        return Err(
            "linking native C libraries with unwinding requires `--backend llvm` (Rattle's hosted `--image` linker does not yet support `--panic unwind`)"
                .into(),
        );
    }
    let has_native_links = (request.backend == Backend::Rattle || asks_for_image)
        && request.target == backend::Target::X86_64
        && any_native_links;
    // A library is checked beside an empty `main`, which calls nothing of what is linked.
    let hosted_image = if has_native_links && !request.lib && !asks_for_image {
        let mut key_buf = format!(
            "{plan_key}\n{}\n{}\n{}\n",
            rattle_stamp.size, rattle_stamp.mtime_sec, rattle_stamp.mtime_nsec
        );
        for u in &units_list {
            if let Some(o) = outputs.get(&u.package) {
                for lib in &o.linked_libs {
                    key_buf.push_str(lib);
                    key_buf.push('\n');
                }
                for dir in &o.linked_paths {
                    key_buf.push_str(dir);
                    key_buf.push('\n');
                }
            }
        }
        let native_key = sha256_bytes(key_buf.as_bytes())[..16].to_string();
        let image_path = work
            .join("hosted-images")
            .join(format!("{plan_key}-{native_key}.image"));
        if !image_path.is_file() {
            return Ok(PlanBuild::NeedHostedImage(image_path));
        }
        Some(image_path)
    } else {
        None
    };
    let started = Instant::now();
    let crates = host::build(&graph, &outputs, work, &macros)?;
    let prep = PrepareOptions {
        release: request.release,
        model_check: None,
        allow_native_links: has_native_links,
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

    // Load options written by prepare_units before deciding which immutable deps can be prebuilt.
    let options_text = fs::read_to_string(prepared.dir.join("options.txt"))
        .map_err(|e| format!("cannot read options.txt: {e}"))?;
    let stage_str = stage_dir.to_string_lossy();
    let raw_opts: Vec<String> = options_text
        .lines()
        .filter(|l| !l.is_empty())
        .map(|l| l.replace("@DIR@", &stage_str))
        .collect();
    let proc_macro_opts = extract_proc_macro_options(&raw_opts);
    let stdlib_dir = stdlib_specs
        .first()
        .and_then(|s| s.split_once('='))
        .and_then(|(_, p)| Path::new(p).parent().map(Path::to_path_buf));

    // Sync only non-direct, non-prebuilt crates into persistent `inc-stage/<plan_key>/units/<name>`
    // preserving mtimes of unchanged files so Rattle's incremental session stays warm!
    let mut active_staged_names = HashSet::new();
    let mut watch_set: BTreeMap<PathBuf, Option<FileStamp>> = BTreeMap::new();
    let mut add_watch = |path: PathBuf| {
        let stamp = FileStamp::of(&path);
        watch_set.insert(path, stamp);
    };
    let mut prebuilt_specs = Vec::new();
    let mut source_specs = Vec::with_capacity(units_list.len());
    let mut prebuilt: HashMap<String, daemon::deps::PrebuiltDep> = HashMap::new();
    let mut transitive_deps: HashMap<String, Vec<String>> = HashMap::new();
    let mut local_dirs = Vec::new();
    let mut direct_manifest_dirs: HashMap<String, PathBuf> = HashMap::new();
    let can_prebuild = daemon::deps::enabled() && stdlib_dir.is_some();

    for unit in &units_list {
        let pkg = graph.package(&unit.package)?;
        if !is_immutable_package(&pkg.id) {
            local_dirs.push(pkg.dir.clone());
        }
        let mut trans_order = Vec::new();
        let mut seen_trans = HashSet::new();
        for (_, dep) in &unit.deps {
            if let Some(sub) = transitive_deps.get(dep) {
                for s in sub {
                    if seen_trans.insert(s.clone()) {
                        trans_order.push(s.clone());
                    }
                }
            }
            if seen_trans.insert(dep.clone()) {
                trans_order.push(dep.clone());
            }
        }
        let deps_all_prebuilt = unit.deps.iter().all(|(_, dep)| prebuilt.contains_key(dep));
        let relative = unit
            .target
            .root
            .strip_prefix(&pkg.dir)
            .map_err(|_| format!("{}'s root is outside its folder", pkg.name))?;

        if can_prebuild
            && is_immutable_package(&pkg.id)
            && unit.name != prepared.program
            && deps_all_prebuilt
        {
            if let Some(std_dir) = &stdlib_dir {
                let src_unit = prepared.dir.join("units").join(&unit.name);
                let (prebuild_dir, prebuild_root) = if panics == super::panic::Panics::UnwindAll {
                    let dst_unit = stage_units_dir.join(&unit.name);
                    sync_dir_if_changed_skip(&src_unit, &dst_unit, Some(relative), &mut |dest| {
                        add_watch(dest.to_owned());
                    })?;
                    let src_root = src_unit.join(relative);
                    let text = fs::read_to_string(&src_root).map_err(|e| format!("cannot read {}: {e}", src_root.display()))?;
                    let marked = mark_unwind_source(&text);
                    let marked_root = dst_unit.join(relative);
                    if fs::read_to_string(&marked_root).ok().as_deref() != Some(marked.as_str()) {
                        if let Some(parent) = marked_root.parent() {
                            fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
                        }
                        fs::write(&marked_root, marked).map_err(|e| format!("cannot write {}: {e}", marked_root.display()))?;
                    }
                    active_staged_names.insert(unit.name.clone());
                    (dst_unit, marked_root)
                } else {
                    let root_file = src_unit.join(relative);
                    (src_unit.clone(), root_file)
                };
                let mut direct_deps = vec![
                    ("core".to_string(), std_dir.clone()),
                    ("std".to_string(), std_dir.clone()),
                ];
                let mut direct_dep_keys = Vec::with_capacity(unit.deps.len());
                for (_, dep) in &unit.deps {
                    if let Some(pb) = prebuilt.get(dep) {
                        direct_deps.push((dep.clone(), pb.dir.clone()));
                        direct_dep_keys.push(pb.key.clone());
                    }
                }
                let mut transitive_rtgs: Vec<PathBuf> = daemon::stdlib::STDLIB_CRATES
                    .iter()
                    .map(|(n, _)| std_dir.join(format!("{n}.rtg")))
                    .collect();
                for dep in &trans_order {
                    if let Some(pb) = prebuilt.get(dep) {
                        transitive_rtgs.push(pb.dir.join(format!("{dep}.rtg")));
                    }
                }
                let crate_options =
                    extract_crate_options(&raw_opts, &unit.name, &pkg.dir, &prebuild_dir);
                let dep_spec = daemon::deps::DepBuildSpec {
                    crate_name: &unit.name,
                    package_id: &pkg.id,
                    root_file: &prebuild_root,
                    unit_dir: &prebuild_dir,
                    direct_deps,
                    direct_dep_keys,
                    transitive_rtgs,
                    crate_options,
                    proc_macros: proc_macro_opts.clone(),
                    panics,
                };
                match daemon::deps::ensure_dep_built(
                    tc,
                    request.target,
                    request.release,
                    stdlib_key,
                    &dep_spec,
                ) {
                    Ok(built) => {
                        add_watch(built.dir.join(".complete"));
                        prebuilt_specs.push(format!(
                            "{}={}",
                            unit.name,
                            built.dir.join(format!("{}.rti", unit.name)).display()
                        ));
                        prebuilt.insert(unit.name.clone(), built);
                        transitive_deps.insert(unit.name.clone(), trans_order);
                        continue;
                    }
                    Err(err) => {
                        if verbose {
                            eprintln!("danger: dep prebuild fallback for {}: {err}", unit.name);
                        }
                    }
                }
            }
        }
        transitive_deps.insert(unit.name.clone(), trans_order);

        let needs_unwind_mark = panics == super::panic::Panics::UnwindAll
            && !fs::read_to_string(&unit.target.root)
                .is_ok_and(|text| super::panic::has_attribute(&text));
        let is_direct = prepared.direct_units.contains(&unit.name) && !needs_unwind_mark;
        let root_path = if is_direct {
            direct_manifest_dirs.insert(unit.name.clone(), pkg.dir.clone());
            unit.target.root.clone()
        } else {
            active_staged_names.insert(unit.name.clone());
            let src_unit = prepared.dir.join("units").join(&unit.name);
            let dst_unit = stage_units_dir.join(&unit.name);
            let skip_root = (panics == super::panic::Panics::UnwindAll).then_some(relative);
            sync_dir_if_changed_skip(&src_unit, &dst_unit, skip_root, &mut |dest| {
                if !is_immutable_package(&pkg.id) {
                    let relative = dest.strip_prefix(&dst_unit).expect("inside the staged unit");
                    add_watch(pkg.dir.join(relative));
                }
                add_watch(dest.to_owned());
            })?;
            let staged_root = dst_unit.join(relative);
            if panics == super::panic::Panics::UnwindAll {
                let src_root = src_unit.join(relative);
                let text = fs::read_to_string(&src_root).map_err(|e| format!("cannot read {}: {e}", src_root.display()))?;
                let marked = mark_unwind_source(&text);
                if fs::read_to_string(&staged_root).ok().as_deref() != Some(marked.as_str()) {
                    if let Some(parent) = staged_root.parent() {
                        fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
                    }
                    fs::write(&staged_root, marked).map_err(|e| format!("cannot write {}: {e}", staged_root.display()))?;
                }
                if !is_immutable_package(&pkg.id) {
                    add_watch(pkg.dir.join(relative));
                }
                add_watch(staged_root.clone());
            }
            staged_root
        };
        let mut deps = String::from("core,std");
        for (_, dep) in &unit.deps {
            deps.push(',');
            deps.push_str(dep);
        }
        source_specs.push(format!("{}={},{}", unit.name, root_path.display(), deps));
    }
    // Rattle requires all prebuilt `.rti` crates to precede source crates.
    let mut user_specs = prebuilt_specs;
    user_specs.extend(source_specs);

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

    // Filter out per-crate options for prebuilt crates and point direct crates'
    // `CARGO_MANIFEST_DIR` at their real package dir.
    let mut extra_options = Vec::with_capacity(raw_opts.len());
    let mut idx = 0;
    while idx < raw_opts.len() {
        let flag = raw_opts[idx].as_str();
        if matches!(flag, "--edition" | "--feature" | "--cfg" | "--env" | "--extern")
            && idx + 1 < raw_opts.len()
        {
            let val = &raw_opts[idx + 1];
            if let Some((crate_name, rest)) = val.split_once('/') {
                if prebuilt.contains_key(crate_name) {
                    idx += 2;
                    continue;
                }
                if flag == "--env" && rest.starts_with("CARGO_MANIFEST_DIR=") {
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
            extra_options.push(raw_opts[idx].clone());
            extra_options.push(raw_opts[idx + 1].clone());
            idx += 2;
            continue;
        }
        if flag == "--no-debug-assertions" && idx + 1 < raw_opts.len() {
            if prebuilt.contains_key(&raw_opts[idx + 1]) {
                idx += 2;
                continue;
            }
            extra_options.push(raw_opts[idx].clone());
            extra_options.push(raw_opts[idx + 1].clone());
            idx += 2;
            continue;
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

    if panics != super::panic::Panics::Abort {
        extra_options.push("--panic".to_string());
        extra_options.push("unwind".to_string());
        if panics == super::panic::Panics::UnwindAll {
            extra_options.push("--unwind-as-rust".to_string());
        }
    }
    if request.lib && compiler_says.contains(daemon::NO_LINK) {
        extra_options.push(daemon::NO_LINK.to_string());
    }

    local_dirs.sort();
    local_dirs.dedup();
    let local = Listing::of(&local_dirs, work, &Listing::default())?;
    let mut local_files_names = BTreeMap::new();
    for (path, _) in &local.files {
        if let Some(names) = fs::read_to_string(path).ok().and_then(|text| names_of(&text)) {
            local_files_names.insert(path.clone(), names);
        }
    }

    let mut resource_dirs: Vec<PathBuf> = prepared
        .alone
        .iter()
        .filter(|a| !a.linked.again.is_empty())
        .filter_map(|a| a.scope.source_dir.as_ref().map(|(_, pkg)| pkg.clone()))
        .collect();
    resource_dirs.sort();
    resource_dirs.dedup();
    let resources = Listing::of_resources(&resource_dirs, work, &Listing::default())?;

    for alone in &prepared.alone {
        for path in alone.linked.read.iter().filter(|path| path.is_absolute()) {
            add_watch(path.clone());
        }
    }

    if asks_for_image {
        let image_path = work.join("hosted-images").join(format!("{plan_key}.image"));
        image::expect(&image_path, &prepared.dir, has_native_links)?;
        extra_options.push(daemon::IMAGE_ON_DEMAND.to_string());
        extra_options.push(image_path.to_string_lossy().into_owned());
    }
    if let Some(image_path) = &hosted_image {
        extra_options.push("--image".to_string());
        extra_options.push(image_path.to_string_lossy().into_owned());
        add_watch(image_path.clone());
    }

    watch_set.retain(|path, _| local.files.binary_search_by(|(p, _)| p.cmp(path)).is_err());
    let mut root_unwinds = BTreeMap::new();
    for alone in &prepared.alone {
        if let Some((_, pkg_dir)) = &alone.scope.source_dir {
            let root_path = pkg_dir.join(&alone.root);
            let has_attr = fs::read_to_string(&root_path)
                .is_ok_and(|text| super::panic::has_attribute(&text));
            root_unwinds.insert(root_path, has_attr);
        }
    }
    let alone: Vec<LazyAlone> = prepared
        .alone
        .into_iter()
        .map(|mut a| {
            a.is_direct = direct_manifest_dirs.contains_key(&a.unit);
            a
        })
        .filter_map(LazyAlone::from_alone)
        .collect();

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

    let reusable = scripts_said.is_some();
    let (scripts, said) = scripts_said.unwrap_or_default();
    let stdlib_specs_owned = stdlib_specs.clone();
    let stdlib_key_owned = stdlib_key.to_string();
    Ok(PlanBuild::Ready(Box::new(FastPlan {
        reusable,
        scripts,
        said,
        program: prepared.program,
        daemon_output,
        stage_dir,
        rattle_path: rattle_path.to_path_buf(),
        rattle_stamp,
        stdlib_key: stdlib_key_owned.clone(),
        panics,
        root_unwinds,
        watched_files: watch_set.into_iter().collect(),
        local_dirs,
        local,
        resource_dirs,
        resources,
        origins: prepared.origins,
        names: local_files_names,
        alone,
        macro_sources,
        user_specs,
        extra_options,
    }), stdlib_key_owned, stdlib_specs_owned))
}

fn extract_proc_macro_options(raw_opts: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut idx = 0;
    while idx + 1 < raw_opts.len() {
        if raw_opts[idx] == "--proc-macro" {
            out.push(raw_opts[idx].clone());
            out.push(raw_opts[idx + 1].clone());
            idx += 2;
        } else {
            idx += 1;
        }
    }
    out
}

fn extract_crate_options(
    raw_opts: &[String],
    crate_name: &str,
    manifest_dir: &Path,
    src_unit: &Path,
) -> Vec<String> {
    let prefix = format!("{crate_name}/");
    let mut out = Vec::new();
    let mut idx = 0;
    while idx + 1 < raw_opts.len() {
        let flag = raw_opts[idx].as_str();
        let val = raw_opts[idx + 1].as_str();
        if matches!(flag, "--edition" | "--feature" | "--cfg" | "--env" | "--extern") {
            if let Some(rest) = val.strip_prefix(&prefix) {
                out.push(flag.to_string());
                if flag == "--env" && rest.starts_with("CARGO_MANIFEST_DIR=") {
                    out.push(format!("{crate_name}/CARGO_MANIFEST_DIR={}", manifest_dir.display()));
                } else if flag == "--env" {
                    if let Some(out_val) = rest.strip_prefix("OUT_DIR=") {
                        let unit_marker = format!("/units/{crate_name}/");
                        if let Some((_, rel)) = out_val.split_once(&unit_marker) {
                            out.push(format!("{crate_name}/OUT_DIR={}", src_unit.join(rel).display()));
                        } else {
                            out.push(val.to_string());
                        }
                    } else {
                        out.push(val.to_string());
                    }
                } else {
                    out.push(val.to_string());
                }
            }
            idx += 2;
            continue;
        }
        if flag == "--no-debug-assertions" {
            if val == crate_name {
                out.push(flag.to_string());
                out.push(val.to_string());
            }
            idx += 2;
            continue;
        }
        if flag == "--proc-macro" {
            idx += 2;
            continue;
        }
        idx += 1;
    }
    out
}

fn refresh_plan(plan: &mut FastPlan, plan_path: &Path, work: &Path, rattle_path: &Path, stdlib_key: &str) -> bool {
    if plan.rattle_path != rattle_path || plan.stdlib_key != stdlib_key || !plan.stage_dir.is_dir() {
        return false;
    }
    if FileStamp::of(rattle_path) != Some(plan.rattle_stamp) {
        return false;
    }
    let Some(said) = scripts::said_now(&plan.scripts, work) else { return false };
    if said.report != plan.said.report || !said.made.keys().eq(plan.said.made.keys()) {
        return false;
    }
    let remade: Vec<&PathBuf> = said.made.iter().filter(|(dir, made)| plan.said.made.get(*dir) != Some(made)).map(|(dir, _)| dir).collect();
    if !plan.macro_sources.hold() {
        return false;
    }
    let Ok(current_resources) = Listing::of_resources(&plan.resource_dirs, work, &plan.resources) else {
        return false;
    };
    if current_resources.files != plan.resources.files {
        return false;
    }
    if plan.watched_files.iter().any(|(path, expected)| FileStamp::of(path) != *expected) {
        return false;
    }
    let Ok(current) = Listing::of(&plan.local_dirs, work, &plan.local) else {
        return false;
    };
    let Difference { mut edited, added, gone } = Difference::between(&plan.local.files, &current.files);
    if edited.is_empty() && added.is_empty() && gone.is_empty() && remade.is_empty() {
        if current.folders != plan.local.folders || current_resources.folders != plan.resources.folders {
            plan.local = current;
            plan.resources = current_resources;
            let _ = save_plan(plan_path, plan);
        }
        return true;
    }
    if !(added.is_empty() && gone.is_empty()) && !keeps_targets(plan, &current, added.iter().chain(&gone)) {
        return false;
    }
    let mut staged = HashSet::new();
    if gone.iter().any(|path| unstage(plan, path, &mut staged).is_none())
        || edited.iter().any(|path| restage(plan, path, false, &mut staged).is_none())
        || added.iter().any(|path| restage(plan, path, true, &mut staged).is_none())
    {
        return false;
    }
    edited.extend(added);
    if restage_again(plan, &edited, &mut staged).is_none() || remade.iter().any(|dir| restage_made(plan, dir, &mut staged).is_none()) {
        return false;
    }
    plan.watched_files.retain(|(path, _)| !staged.contains(path));
    plan.watched_files.extend(staged.into_iter().filter_map(|path| FileStamp::of(&path).map(|stamp| (path, Some(stamp)))));
    plan.watched_files.sort_by(|a, b| a.0.cmp(&b.0));
    plan.local = current;
    plan.resources = current_resources;
    plan.said = said;
    let _ = save_plan(plan_path, plan);
    true
}

#[derive(Default)]
struct Difference {
    edited: HashSet<PathBuf>,
    added: Vec<PathBuf>,
    gone: Vec<PathBuf>,
}

impl Difference {
    /// Both are in order.
    fn between(old: &[(PathBuf, FileStamp)], new: &[(PathBuf, FileStamp)]) -> Self {
        let (mut found, mut old) = (Self::default(), old.iter().peekable());
        for (path, stamp) in new {
            while let Some((gone, _)) = old.next_if(|(it, _)| it < path) {
                found.gone.push(gone.clone());
            }
            match old.next_if(|(it, _)| it == path) {
                None => found.added.push(path.clone()),
                Some((_, before)) if before != stamp => {
                    found.edited.insert(path.clone());
                }
                Some(_) => {}
            }
        }
        found.gone.extend(old.map(|(path, _)| path.clone()));
        found
    }
}

/// Whether Cargo finds the same targets, and each package has models as before, when the files of `paths`
/// have come or gone.
fn keeps_targets<'a>(plan: &FastPlan, now: &Listing, mut paths: impl Iterator<Item = &'a PathBuf>) -> bool {
    let has_model = |files: &[(PathBuf, FileStamp)], dir: &Path| files.iter().any(|(path, _)| path.extension().is_some_and(|it| it == "dg") && path.starts_with(dir));
    plan.local_dirs.iter().all(|dir| has_model(&plan.local.files, dir) == has_model(&now.files, dir))
        && paths.all(|path| {
            plan.local_dirs.iter().filter_map(|dir| path.strip_prefix(dir).ok()).all(|place| {
                !place.starts_with("src/bin") && !["build.rs", "src/lib.rs", "src/main.rs"].iter().any(|it| place == Path::new(it))
            })
        })
}

/// What the compiler says of a program's calls of foreign code. It links them only with an image, which the
/// system's linker makes of libc, of the libraries and of the names that the program calls.
#[derive(Clone, Copy, PartialEq)]
enum Foreign {
    /// There are some, and the image that the daemon expects isn't there or was made for other calls.
    Wanted,
    /// There are some, and no image was given.
    Missing,
    /// There are none, and one was.
    None,
    /// The image was made for other calls.
    Other,
}

impl Foreign {
    fn told_in(errors: &[u8]) -> Option<Self> {
        let text = String::from_utf8_lossy(errors);
        [(Self::Wanted, ".image.imports.o"), (Self::Missing, "so it needs an `--image`"), (Self::None, "so it takes no `--image`"), (Self::Other, "/hosted-images/")]
            .into_iter()
            .find_map(|(it, words)| text.contains(words).then_some(it))
    }
}

fn on_demand(options: &[String]) -> Option<PathBuf> {
    options.windows(2).find(|w| w[0] == daemon::IMAGE_ON_DEMAND).map(|w| PathBuf::from(&w[1]))
}

fn compiler_help(rattle: &Path) -> String {
    let said = std::process::Command::new(rattle).arg("--help").output();
    said.map(|said| [said.stdout, said.stderr].map(|text| String::from_utf8_lossy(&text).into_owned()).concat()).unwrap_or_default()
}

/// It is there once the program was found to call foreign code that no build script told of.
fn foreign_marker(work: &Path, plan_key: &str) -> PathBuf {
    work.join(format!("foreign-{plan_key}"))
}

fn alone_has_file(alone: &Alone, path: &Path, units: &Path) -> bool {
    let Some(place) = alone.place(path) else { return false };
    if !alone.is_direct {
        return units.join(&alone.unit).join(place).is_file();
    }
    is_in_package(alone, path)
}

/// Whether `path` is below the crate's package and not in another one.
fn is_in_package(alone: &Alone, path: &Path) -> bool {
    let Some((_, pkg_dir)) = &alone.scope.source_dir else { return false };
    let root_abs = pkg_dir.join(&alone.root);
    let mut cur = path.parent();
    while let Some(dir) = cur {
        if dir == pkg_dir {
            return true;
        }
        if (dir.join("Cargo.toml").is_file() || dir.join("CACHEDIR.TAG").is_file())
            && !root_abs.starts_with(dir)
        {
            return false;
        }
        cur = dir.parent();
    }
    true
}

/// Whether staging the whole package would copy a new file at `place` because of its folder alone.
fn is_found(alone: &Alone, place: &Path, path: &Path) -> bool {
    let is_apart = ["tests", "examples", "benches", "fuzz"].iter().any(|it| place.starts_with(it) && !alone.root.starts_with(it));
    !is_apart && !place.iter().any(|it| it == "__pycache__") && is_in_package(alone, path)
}

/// Takes the copies of a file that is gone out of the crates that had it.
fn unstage(plan: &FastPlan, path: &Path, staged: &mut HashSet<PathBuf>) -> Option<()> {
    if plan.names.contains_key(path) {
        return None;
    }
    let units = plan.stage_dir.join("units");
    let mut known = 0;
    for entry in plan.alone.iter().filter(|entry| path.starts_with(&entry.package_dir)) {
        known += 1;
        let alone = entry.get()?;
        let Some(place) = alone.place(path) else { continue };
        // A procedural macro may have read it.
        if entry.has_again || place == alone.root || alone.linked.reads(place, path) {
            return None;
        }
        let copy = units.join(&alone.unit).join(place);
        if !alone.is_direct && copy.is_file() {
            fs::remove_file(&copy).ok()?;
            staged.insert(copy);
        }
    }
    (known == plan.origins.values().filter(|dir| path.starts_with(dir)).count()).then_some(())
}

fn restage(plan: &FastPlan, path: &Path, is_new: bool, staged: &mut HashSet<PathBuf>) -> Option<()> {
    let text = fs::read_to_string(path).ok()?;
    if names_of(&text).as_ref() != plan.names.get(path) {
        return None;
    }
    let units = plan.stage_dir.join("units");
    let mut known = 0;
    for entry in &plan.alone {
        if !path.starts_with(&entry.package_dir) {
            continue;
        }
        known += 1;
        let alone = entry.get()?;
        let Some(place) = alone.place(path) else { continue };
        if place == alone.root {
            let expected = plan.root_unwinds.get(path).copied()?;
            if super::panic::has_attribute(&text) != expected {
                return None;
            }
        }
        if is_new && !is_found(alone, place, path) {
            // Code may still name it.
            if plan.names.keys().any(|it| it.starts_with(&entry.package_dir)) {
                return None;
            }
            continue;
        }
        if !is_new && !alone_has_file(alone, path, &units) {
            continue;
        }
        let rewritten = alone.staged(place, path, &text)?;
        if alone.is_again(place) {
            continue;
        }
        let rewritten = if plan.panics == super::panic::Panics::UnwindAll && place == alone.root {
            mark_unwind_source(&rewritten)
        } else {
            rewritten
        };
        if alone.is_direct {
            if rewritten != text {
                return None;
            }
            continue;
        }
        let copy = units.join(&alone.unit).join(place);
        if is_new {
            fs::create_dir_all(copy.parent()?).ok()?;
            fs::write(&copy, rewritten).ok()?;
            staged.insert(copy);
            continue;
        }
        write_staged(copy, rewritten, staged)?;
    }
    (known == plan.origins.values().filter(|dir| path.starts_with(dir)).count()).then_some(())
}

fn restage_again(plan: &FastPlan, edited: &HashSet<PathBuf>, staged: &mut HashSet<PathBuf>) -> Option<()> {
    let units = plan.stage_dir.join("units");
    for entry in &plan.alone {
        if !entry.has_again || !edited.iter().any(|path| path.starts_with(&entry.package_dir)) {
            continue;
        }
        let alone = entry.get()?;
        if !edited.iter().any(|path| alone_has_file(alone, path, &units)) {
            continue;
        }
        for (place, rewritten) in alone.staged_again()? {
            let rewritten = if plan.panics == super::panic::Panics::UnwindAll && place == alone.root {
                mark_unwind_source(&rewritten)
            } else {
                rewritten
            };
            write_staged(units.join(&alone.unit).join(place), rewritten, staged)?;
        }
    }
    Some(())
}

fn restage_made(plan: &FastPlan, out_dir: &Path, staged: &mut HashSet<PathBuf>) -> Option<()> {
    let mut known = 0;
    let mut package = None;
    for entry in &plan.alone {
        if !entry.has_out_dir {
            continue;
        }
        let alone = entry.get()?;
        if !alone.scope.out_dir.as_ref().is_some_and(|(made, _)| made == out_dir) {
            continue;
        }
        known += 1;
        package = Some(&alone.scope.source_dir.as_ref()?.1);
        let unit = plan.stage_dir.join("units").join(&alone.unit);
        let copy = alone.scope.out_dir.as_ref()?.1.strip_prefix(&alone.scope.source_dir.as_ref()?.0).ok()?;
        let files = alone.staged_made()?;
        let mut before = Vec::new();
        collect_dir_files(&unit.join(copy), &unit.join(copy), true, &mut before).ok()?;
        if before.len() != files.iter().filter(|(place, _)| place.starts_with(copy)).count() {
            return None;
        }
        for (place, bytes) in files {
            write_staged(unit.join(place), bytes, staged)?;
        }
    }
    (known > 0 && known == plan.origins.values().filter(|dir| Some(*dir) == package).count()).then_some(())
}

fn write_staged(copy: PathBuf, text: impl AsRef<[u8]>, staged: &mut HashSet<PathBuf>) -> Option<()> {
    if fs::read(&copy).ok()? != text.as_ref() {
        fs::write(&copy, text).ok()?;
        staged.insert(copy);
    }
    Some(())
}

/// What the file's text names, or None if it names no file.
fn names_of(text: &str) -> Option<String> {
    let names = super::stage::names(text);
    (!names.is_empty()).then(|| sha256_bytes(format!("{names:?}").as_bytes()))
}

fn sync_dir_if_changed_skip(
    src: &Path,
    dst: &Path,
    skip: Option<&Path>,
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
        let child_skip = match skip {
            Some(s) if s == Path::new(&name) => continue,
            Some(s) => s.strip_prefix(&name).ok(),
            None => None,
        };
        let ft = entry.file_type().map_err(|e| e.to_string())?;
        if ft.is_dir() {
            sync_dir_if_changed_skip(&src_path, &dst_path, child_skip, watch)?;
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
    out.push_str(&format!("scripts={}\n", plan.scripts.display()));
    out.push_str(&format!("said={}\n", plan.said.report));
    for (dir, made) in &plan.said.made {
        out.push_str(&format!("made={}|{made}\n", dir.display()));
    }
    out.push_str(&format!("program={}\n", plan.program));
    out.push_str(&format!("daemon_output={}\n", plan.daemon_output.display()));
    out.push_str(&format!("stage_dir={}\n", plan.stage_dir.display()));
    out.push_str(&format!(
        "rattle={}|{}\n",
        plan.rattle_path.display(),
        plan.rattle_stamp.encode()
    ));
    out.push_str(&format!("stdlib={}\n", plan.stdlib_key));
    out.push_str(&format!("panics={}\n", panics_label(plan.panics)));
    for (root, has_attr) in &plan.root_unwinds {
        out.push_str(&format!("root_unwind={}|{}\n", root.display(), u8::from(*has_attr)));
    }
    for (p, st) in &plan.watched_files {
        let st_s = st.map(FileStamp::encode).unwrap_or_else(|| "absent".into());
        out.push_str(&format!("watch={}|{st_s}\n", p.display()));
    }
    for d in &plan.local_dirs {
        out.push_str(&format!("local_dir={}\n", d.display()));
    }
    for (folder, stamp) in &plan.local.folders {
        let stamp = stamp.map(FileStamp::encode).unwrap_or_else(|| "absent".into());
        out.push_str(&format!("folder={}|{stamp}\n", folder.display()));
    }
    for (p, st) in &plan.local.files {
        out.push_str(&format!("local_file={}|{}\n", p.display(), st.encode()));
    }
    for d in &plan.resource_dirs {
        out.push_str(&format!("resource_dir={}\n", d.display()));
    }
    for (folder, stamp) in &plan.resources.folders {
        let stamp = stamp.map(FileStamp::encode).unwrap_or_else(|| "absent".into());
        out.push_str(&format!("resource_folder={}|{stamp}\n", folder.display()));
    }
    for (p, st) in &plan.resources.files {
        out.push_str(&format!("resource_file={}|{}\n", p.display(), st.encode()));
    }
    for (k, v) in &plan.origins {
        out.push_str(&format!("origin={k}|{}\n", v.display()));
    }
    for alone in &plan.alone {
        out.push_str(&format!("alone={}\n", alone.encode()));
    }
    out.push_str(&format!("macro_sources={}\n", plan.macro_sources.json()));
    for (path, names) in &plan.names {
        out.push_str(&format!("names={}|{names}\n", path.display()));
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

fn stamp_if_any(text: &str) -> Option<Option<FileStamp>> {
    if text == "absent" { Some(None) } else { FileStamp::decode(text).map(Some) }
}

fn load_plan(path: &Path) -> Option<FastPlan> {
    let text = fs::read_to_string(path).ok()?;
    let (text, checksum) = text.strip_suffix('\n')?.rsplit_once("checksum=")?;
    if sha256_bytes(text.as_bytes()) != checksum {
        return None;
    }
    let mut version_ok = false;
    let mut program = None;
    let mut scripts = None;
    let mut said = Said::default();
    let mut daemon_output = None;
    let mut stage_dir = None;
    let mut rattle = None;
    let mut stdlib_key = None;
    let mut panics = None;
    let mut root_unwinds = BTreeMap::new();
    let mut watched_files = Vec::new();
    let mut local_dirs = Vec::new();
    let mut local = Listing::default();
    let mut resource_dirs = Vec::new();
    let mut resources = Listing::default();
    let mut origins = HashMap::new();
    let mut user_specs = Vec::new();
    let mut alone = Vec::new();
    let mut macro_sources = None;
    let mut names = BTreeMap::new();
    let mut extra_options = Vec::new();

    for line in text.lines() {
        let (key, val) = line.split_once('=')?;
        match key {
            "v" => version_ok = val == PLAN_VERSION,
            "scripts" => scripts = Some(PathBuf::from(val)),
            "said" => said.report = val.to_string(),
            "made" => {
                let (dir, made) = val.rsplit_once('|')?;
                said.made.insert(PathBuf::from(dir), made.to_string());
            }
            "program" => program = Some(val.to_string()),
            "daemon_output" => daemon_output = Some(PathBuf::from(val)),
            "stage_dir" => stage_dir = Some(PathBuf::from(val)),
            "rattle" => {
                let (p, st) = val.rsplit_once('|')?;
                rattle = Some((PathBuf::from(p), FileStamp::decode(st)?));
            }
            "stdlib" => stdlib_key = Some(val.to_string()),
            "panics" => panics = Some(parse_panics_label(val)?),
            "root_unwind" => {
                let (p, flag) = val.rsplit_once('|')?;
                let has_attr = match flag {
                    "0" => false,
                    "1" => true,
                    _ => return None,
                };
                root_unwinds.insert(PathBuf::from(p), has_attr);
            }
            "watch" => {
                let (p, st) = val.rsplit_once('|')?;
                watched_files.push((PathBuf::from(p), stamp_if_any(st)?));
            }
            "folder" => {
                let (folder, stamp) = val.rsplit_once('|')?;
                local.folders.insert(PathBuf::from(folder), stamp_if_any(stamp)?);
            }
            "local_dir" => local_dirs.push(PathBuf::from(val)),
            "local_file" => {
                let (p, st) = val.rsplit_once('|')?;
                local.files.push((PathBuf::from(p), FileStamp::decode(st)?));
            }
            "resource_dir" => resource_dirs.push(PathBuf::from(val)),
            "resource_folder" => {
                let (folder, stamp) = val.rsplit_once('|')?;
                resources.folders.insert(PathBuf::from(folder), stamp_if_any(stamp)?);
            }
            "resource_file" => {
                let (p, st) = val.rsplit_once('|')?;
                resources.files.push((PathBuf::from(p), FileStamp::decode(st)?));
            }
            "origin" => {
                let (k, v) = val.split_once('|')?;
                origins.insert(k.to_string(), PathBuf::from(v));
            }
            "macro_sources" => macro_sources = Some(Inputs::read(&Json::parse(val).ok()?)?),
            "alone" => alone.push(LazyAlone::from_line(val)?),
            "names" => {
                let (path, digest) = val.rsplit_once('|')?;
                names.insert(PathBuf::from(path), digest.to_string());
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
        scripts: scripts?,
        said,
        program: program?,
        daemon_output: daemon_output?,
        stage_dir: stage_dir?,
        rattle_path,
        rattle_stamp,
        stdlib_key: stdlib_key?,
        panics: panics?,
        root_unwinds,
        watched_files,
        local_dirs,
        local,
        resource_dirs,
        resources,
        origins,
        alone,
        macro_sources: macro_sources?,
        names,
        user_specs,
        extra_options,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cargo::cfg::Cfg;
    use crate::cargo::files::{Linked, Memo};
    use crate::cargo::rewrite::Scope;

    fn sample_alone(unit: &str, staged: PathBuf, package: PathBuf, is_direct: bool, linked: Linked) -> Alone {
        Alone {
            unit: unit.to_string(),
            root: PathBuf::from("src/lib.rs"),
            is_direct,
            scope: Scope {
                reach: HashMap::new(),
                definitions: HashMap::new(),
                macro_use: Vec::new(),
                cfg: Cfg {
                    features: Vec::new(),
                    options: Vec::new(),
                    valued: Vec::new(),
                    debug_assertions: true,
                    target_arch: "x86_64".to_string(),
                    target_os: "linux".to_string(),
                    target_vendor: "unknown".to_string(),
                },
                out_dir: None,
                source_dir: Some((staged, package)),
                env: HashMap::new(),
            },
            memo: Memo { dir: PathBuf::from("/tmp/memo"), seed: "seed".to_string() },
            linked,
            macros: HashMap::new(),
        }
    }

    #[test]
    fn lazy_alone_round_trips_and_defers_parsing() {
        let alone = sample_alone(
            "demo",
            PathBuf::from("/tmp/staged/demo"),
            PathBuf::from("/tmp/pkg/demo"),
            false,
            Linked { again: vec![PathBuf::from("src/lib.rs")], ..Linked::default() },
        );
        let lazy = LazyAlone::from_alone(alone).unwrap();
        let encoded = lazy.encode();
        let decoded = LazyAlone::from_line(&encoded).unwrap();
        assert_eq!(decoded.package_dir, PathBuf::from("/tmp/pkg/demo"));
        assert!(decoded.has_again);
        assert!(!decoded.has_out_dir);
        assert!(decoded.parsed.get().is_none());
        let parsed = decoded.get().unwrap();
        assert_eq!(parsed.unit, "demo");
        assert_eq!(parsed.linked.again, vec![PathBuf::from("src/lib.rs")]);
    }

    #[test]
    fn restage_ignores_files_belonging_to_nested_subpackage() {
        let root = std::env::temp_dir().join(format!("danger-fast-subpkg-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let sub = ws.join("crates/sub");
        let stage_dir = root.join("stage");
        let units = stage_dir.join("units");
        fs::create_dir_all(ws.join("src")).unwrap();
        fs::create_dir_all(sub.join("src")).unwrap();
        fs::create_dir_all(units.join("root_pkg/src")).unwrap();
        fs::create_dir_all(units.join("sub_pkg/src")).unwrap();
        fs::write(ws.join("Cargo.toml"), "[package]\nname = \"root_pkg\"\n").unwrap();
        fs::write(sub.join("Cargo.toml"), "[package]\nname = \"sub_pkg\"\n").unwrap();
        fs::write(ws.join("src/lib.rs"), "pub fn root() {}\n").unwrap();
        fs::write(units.join("root_pkg/src/lib.rs"), "pub fn root() {}\n").unwrap();
        let sub_file = sub.join("src/lib.rs");
        fs::write(&sub_file, "pub fn sub() -> i32 { 2 }\n").unwrap();
        fs::write(units.join("sub_pkg/src/lib.rs"), "pub fn sub() -> i32 { 1 }\n").unwrap();

        let root_alone = sample_alone(
            "root_pkg",
            units.join("root_pkg"),
            ws.clone(),
            false,
            Linked { is_tangled: true, ..Linked::default() },
        );
        let sub_alone = sample_alone(
            "sub_pkg",
            units.join("sub_pkg"),
            sub.clone(),
            false,
            Linked::default(),
        );
        let mut origins = HashMap::new();
        origins.insert("root_pkg".to_string(), ws.clone());
        origins.insert("sub_pkg".to_string(), sub.clone());

        let plan = FastPlan {
            reusable: true,
            scripts: root.join("scripts.json"),
            said: Said::default(),
            program: "root_pkg".to_string(),
            daemon_output: root.join("out.bin"),
            stage_dir: stage_dir.clone(),
            rattle_path: root.join("rattle"),
            rattle_stamp: FileStamp::of(&sub_file).unwrap(),
            stdlib_key: "std".to_string(),
            panics: crate::cargo::panic::Panics::Abort,
            root_unwinds: BTreeMap::from([(sub_file.clone(), false)]),
            watched_files: Vec::new(),
            local_dirs: vec![ws.clone(), sub.clone()],
            local: Listing::default(),
            resource_dirs: Vec::new(),
            resources: Listing::default(),
            origins,
            alone: vec![
                LazyAlone::from_alone(root_alone).unwrap(),
                LazyAlone::from_alone(sub_alone).unwrap(),
            ],
            macro_sources: Inputs::default(),
            names: BTreeMap::new(),
            user_specs: Vec::new(),
            extra_options: Vec::new(),
        };

        let mut staged = HashSet::new();
        assert!(restage(&plan, &sub_file, false, &mut staged).is_some());
        assert_eq!(
            fs::read_to_string(units.join("sub_pkg/src/lib.rs")).unwrap(),
            "pub fn sub() -> i32 { 2 }\n"
        );
        assert!(staged.contains(&units.join("sub_pkg/src/lib.rs")));

        let mut edited = HashSet::new();
        edited.insert(sub_file.clone());
        assert!(restage_again(&plan, &edited, &mut staged).is_some());

        fs::write(&sub_file, "#![panic(unwind)]\npub fn sub() -> i32 { 2 }\n").unwrap();
        assert!(restage(&plan, &sub_file, false, &mut staged).is_none());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn mark_unwind_source_preserves_bom_and_shebang() {
        let input = "\u{FEFF}#!/usr/bin/env run\nfn main() {}\n";
        let marked = mark_unwind_source(input);
        assert_eq!(marked, "\u{FEFF}#!/usr/bin/env run\n#![panic(unwind)] fn main() {}\n");
        assert_eq!(mark_unwind_source(&marked), marked);
        let spaced = "#! [panic(unwind)]\nfn main() {}\n";
        assert_eq!(mark_unwind_source(spaced), spaced);
    }

    #[test]
    fn restage_again_preserves_unwind_all_marker() {
        let root = std::env::temp_dir().join(format!("danger-fast-again-uw-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let stage_dir = root.join("stage");
        let units = stage_dir.join("units");
        fs::create_dir_all(ws.join("src")).unwrap();
        fs::create_dir_all(units.join("pkg/src")).unwrap();
        let src_file = ws.join("src/lib.rs");
        fs::write(&src_file, "pub fn answer() -> i32 { 42 }\n").unwrap();
        fs::write(units.join("pkg/src/lib.rs"), "#![panic(unwind)] pub fn answer() -> i32 { 1 }\n").unwrap();
        let alone = sample_alone(
            "pkg",
            units.join("pkg"),
            ws.clone(),
            false,
            Linked { again: vec![PathBuf::from("src/lib.rs")], ..Linked::default() },
        );
        let mut origins = HashMap::new();
        origins.insert("pkg".to_string(), ws.clone());
        let plan = FastPlan {
            reusable: true,
            scripts: root.join("scripts.json"),
            said: Said::default(),
            program: "pkg".to_string(),
            daemon_output: root.join("out.bin"),
            stage_dir: stage_dir.clone(),
            rattle_path: root.join("rattle"),
            rattle_stamp: FileStamp::of(&src_file).unwrap(),
            stdlib_key: "std".to_string(),
            panics: crate::cargo::panic::Panics::UnwindAll,
            root_unwinds: BTreeMap::from([(src_file.clone(), false)]),
            watched_files: Vec::new(),
            local_dirs: vec![ws.clone()],
            local: Listing::default(),
            resource_dirs: Vec::new(),
            resources: Listing::default(),
            origins,
            alone: vec![LazyAlone::from_alone(alone).unwrap()],
            macro_sources: Inputs::default(),
            names: BTreeMap::new(),
            user_specs: Vec::new(),
            extra_options: Vec::new(),
        };
        let mut staged = HashSet::new();
        let mut edited = HashSet::new();
        edited.insert(src_file);
        assert!(restage_again(&plan, &edited, &mut staged).is_some());
        let out = fs::read_to_string(units.join("pkg/src/lib.rs")).unwrap();
        let _ = fs::remove_dir_all(&root);
        assert!(out.starts_with("#![panic(unwind)] "), "lost unwind marker in restage_again: {out:?}");
    }

    #[test]
    fn unwind_all_direct_unit_restages_submodule_edits() {
        let root = std::env::temp_dir().join(format!("danger-fast-uw-sub-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let stage_dir = root.join("stage");
        let units = stage_dir.join("units");
        fs::create_dir_all(ws.join("src")).unwrap();
        fs::create_dir_all(units.join("pkg/src")).unwrap();
        let root_file = ws.join("src/main.rs");
        let helper_file = ws.join("src/helper.rs");
        fs::write(&root_file, "mod helper;\nfn main() { let _ = helper::v(); }\n").unwrap();
        fs::write(&helper_file, "pub fn v() -> i32 { 2 }\n").unwrap();
        fs::write(units.join("pkg/src/main.rs"), "#![panic(unwind)] mod helper;\nfn main() { let _ = helper::v(); }\n").unwrap();
        fs::write(units.join("pkg/src/helper.rs"), "pub fn v() -> i32 { 1 }\n").unwrap();

        let direct_manifest_dirs: HashMap<String, PathBuf> = HashMap::new();
        let mut raw_alone = sample_alone("pkg", units.join("pkg"), ws.clone(), true, Linked::default());
        raw_alone.root = PathBuf::from("src/main.rs");
        raw_alone.is_direct = direct_manifest_dirs.contains_key(&raw_alone.unit);
        assert!(!raw_alone.is_direct);

        let mut origins = HashMap::new();
        origins.insert("pkg".to_string(), ws.clone());
        let plan = FastPlan {
            reusable: true,
            scripts: root.join("scripts.json"),
            said: Said::default(),
            program: "pkg".to_string(),
            daemon_output: root.join("out.bin"),
            stage_dir: stage_dir.clone(),
            rattle_path: root.join("rattle"),
            rattle_stamp: FileStamp::of(&root_file).unwrap(),
            stdlib_key: "std".to_string(),
            panics: crate::cargo::panic::Panics::UnwindAll,
            root_unwinds: BTreeMap::from([(root_file.clone(), false)]),
            watched_files: Vec::new(),
            local_dirs: vec![ws.clone()],
            local: Listing::default(),
            resource_dirs: Vec::new(),
            resources: Listing::default(),
            origins,
            alone: vec![LazyAlone::from_alone(raw_alone).unwrap()],
            macro_sources: Inputs::default(),
            names: BTreeMap::new(),
            user_specs: Vec::new(),
            extra_options: Vec::new(),
        };
        let mut staged = HashSet::new();
        assert!(restage(&plan, &helper_file, false, &mut staged).is_some());
        assert_eq!(
            fs::read_to_string(units.join("pkg/src/helper.rs")).unwrap(),
            "pub fn v() -> i32 { 2 }\n"
        );
        let _ = fs::remove_dir_all(&root);
    }
}
