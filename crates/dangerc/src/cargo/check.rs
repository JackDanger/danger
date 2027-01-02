//! Prepare a Cargo module once. Expectations differ only in the features
//! passed to Rattle. Every run still has a new process and scratch directory.
use super::{
    host, model_modules, models, prepare, scripts, units, Backend, Graph, Request, Target,
    END_OF_TEXT, LIBRARY_SCRIPT,
};
use crate::cli::report::Case;
use crate::{backend, Explorer, Invocation};
use std::{path::Path, time::Instant};

const CHECK_SCRIPT: &str = include_str!("../../../../scripts/cargo-check.sh");

fn shell_quote(word: &str) -> String {
    format!("'{}'", word.replace('\'', "'\"'\"'"))
}

fn workspace_contract_claims(
    manifest: &Path,
    selection: &super::Selection,
) -> Result<Option<Vec<danger_rt::claims::Claim>>, String> {
    let Some(linked) = super::contracts::try_load(manifest, selection)? else {
        return Ok(None);
    };
    crate::formal::z3::prepare()?;
    let mut report =
        crate::formal::control::contracts::verify_at("workspace", manifest, &linked.program, &[]);
    for f in &mut report.findings {
        f.message = super::contracts::demangle(&linked.display_names, &f.message);
        if let Some(cert) = &mut f.certificate {
            cert.invariant = super::contracts::demangle(&linked.display_names, &cert.invariant);
        }
        if let Some(subj) = &mut f.subject {
            subj.id = super::contracts::demangle(&linked.display_names, &subj.id);
            subj.reason = super::contracts::demangle(&linked.display_names, &subj.reason);
            subj.next = super::contracts::demangle(&linked.display_names, &subj.next);
        }
    }
    Ok(Some(crate::formal::claims::answers(
        &report.findings,
        &linked.program,
        &[],
    )))
}

/// Default check asks whether the unmodified program passes, even when
/// the author expects a counterexample. Only `test` compares expectations.
pub(crate) fn check(
    request: &Invocation,
    manifest: &Path,
) -> Result<std::process::ExitCode, String> {
    let modules = model_modules(manifest.parent().unwrap_or(Path::new(".")))?;
    if modules.is_empty() {
        if request.prove && request.arch.is_none() && !request.optimize && !request.strict
            && request.module.is_none() && request.model.is_none() && request.spec.is_none()
            && request.variants.is_empty() && request.protect_specs.is_none()
            && request.bin.is_none() && !request.lib && request.explorer.is_none()
            && request.passthrough.is_empty()
            && request.receipt.is_none()
            && crate::ONLY.get().is_none_or(Vec::is_empty)
        {
            let linked = super::contracts::load(manifest, &request.selection)?;
            crate::formal::z3::prepare()?;
            return crate::prove_program_contracts(
                request,
                manifest,
                &linked.program,
                Some(&linked.files),
                Some(&linked.display_names),
                None,
            );
        }
        if request.prove || request.arch.is_some() || request.optimize || request.strict
            || request.module.is_some()
            || request.model.is_some()
            || request.spec.is_some()
            || !request.variants.is_empty()
        {
            return Err(format!("{} contains no .dg models under src/. Pass a .dg file or select a package with -p NAME.", manifest.display()));
        }
        if request.explorer != Some(Explorer::Mir) {
            return Err("No .dg models found under src/. Use `danger check` to type-check Rust, `danger demo` to try a model or `danger check --explorer mir` for a supported Rust binary on Linux.".into());
        }
        if request.lib {
            return Err(
                "the MIR explorer needs an entry point. Select an executable with --bin NAME."
                    .into(),
            );
        }
        let mut output = prepare_check(request, manifest, None, !request.json)?.run(&[], None, None)?;
        crate::relaxed::judge_sources(&mut output, request, &package_sources(manifest));
        crate::search::mir(&mut output, request, None);
        return Ok(crate::cli::report::check(request, "mir", output));
    }

    let modules = models::select(request, modules)?;
    if modules.len() > 1 && request.scripted_replay() && models::explorer(request) == Explorer::Mir {
        return Err("a replay script describes one schedule. Select its model with --module NAME.".into());
    }
    // Parse the selected modules once. A single malformed input must fail
    // the proof request before any explorer can report a passing model.
    let mut loaded = std::collections::BTreeMap::new();
    for (name, path) in &modules {
        let label = models::label(name);
        let source = match crate::Source::load(path) {
            Ok(source) => source,
            // Ordinary checks retain per-module parse and setup errors.
            // The MIR frontend can also accept syntax unavailable locally.
            Err(_) if !request.prove && request.arch.is_none() && !request.strict && !request.optimize => continue,
            Err(message) => return Err(message),
        };
        if loaded.insert(label, source).is_some() {
            return Err(format!("ambiguous model module `{label}`"));
        }
    }
    let chosen: Vec<Explorer> = modules.iter().map(|(_, path)| models::explorer_for(request, path)).collect();
    let single = modules.len() == 1 && request.prove && chosen == [Explorer::Prototype];
    // A single local model is searched for a bug first, and proved after that.
    let analysis = if single { None } else { crate::formal::Analysis::check(request, loaded.iter().map(|(&name, source)| (name, source)))? };
    if let Some(code) = crate::cli::report::start_analysis(request, analysis.as_ref(), modules.len() > 1) {
        return Ok(code);
    }
    let contract_claims = if request.prove
        && request.module.is_none()
        && request.model.is_none()
        && request.spec.is_none()
        && request.variants.is_empty()
        && request.bin.is_none()
        && !request.lib
        && request.explorer.is_none()
        && request.arch.is_none()
        && !request.optimize
        && !request.strict
        && request.passthrough.is_empty()
        && crate::ONLY.get().is_none_or(Vec::is_empty)
    {
        workspace_contract_claims(manifest, &request.selection)?
    } else {
        None
    };
    let mut load = |name: &str, path: &Path| match loaded.remove(models::label(name)) {
        Some(source) => Ok(source),
        None => crate::Source::load(path),
    };
    if let ([(name, path)], [explorer]) = (modules.as_slice(), chosen.as_slice()) {
        let local = *explorer == Explorer::Prototype;
        let mut selected = request.clone();
        selected.module = Some(models::label(name).into());
        selected.explorer = Some(*explorer);
        if local && models::explorer(request) == Explorer::Mir && !request.json {
            println!("{}", models::LOCAL_FIRST);
        }
        if local {
            let source = load(name, path)?;
            if let Some(reason) = models::reason(&source.program) {
                return Err(models::need_mir(name, &reason));
            }
            return crate::drive_loaded_model_with_claims(
                &selected,
                path,
                source,
                analysis.as_ref(),
                contract_claims.as_deref().unwrap_or(&[]),
            );
        }
        if !request.variants.is_empty() || request.model.is_some() || request.spec.is_some() {
            load(name, path)?.validate_case(
                &request.variants,
                request.model.as_deref(),
                request.spec.as_deref(),
            )?;
        }
        let mut output = prepare_check(&selected, manifest, Some(name), !request.json)?.run(
            &request.variants,
            request.model.as_deref(),
            request.spec.as_deref(),
        )?;
        let source = load(name, path)?;
        let case = Case::selected(&selected);
        crate::relaxed::judge(&mut output, &selected, &source, &case);
        crate::relaxed::judge_package(&mut output, &selected, &source, &package_sources(manifest));
        crate::search::mir(&mut output, &selected, Some((&source, &case)));
        crate::prove_into(&mut output, analysis.as_ref());
        if let Some(extra) = &contract_claims {
            output
                .report
                .get_or_insert_with(Box::default)
                .proved(extra);
        }
        return Ok(crate::cli::report::checked_model(&selected, "mir", output, analysis.as_ref()));
    }

    let (mut standalone, mut in_package) = (Vec::new(), Vec::new());
    for (module, explorer) in modules.iter().zip(&chosen) {
        if *explorer == Explorer::Prototype { standalone.push(module) } else { in_package.push(module.clone()) }
    }
    if !in_package.is_empty() {
        // Without a toolchain there is no value in repeating this setup
        // error once for every module in the package.
        backend::BuildHost::choose()?;
    }
    let engine = match (standalone.is_empty(), in_package.is_empty()) {
        (true, _) => "mir",
        (_, true) => "local",
        _ => "mixed",
    };
    let mut report = crate::cli::report::Report::start(request, engine);
    report.in_package(&in_package);
    report.begin_defaults(modules.len());
    let mut batch = super::checkers::Batch::new(manifest)?;
    let mut plans = std::collections::HashMap::new();
    for (name, path) in standalone {
        // A bad model must not suppress results for independent modules.
        let plan = (|| {
            let mut source = load(name, path)?;
            source.show_timings = request.verbose;
            if let Some(reason) = models::reason(&source.program) {
                return Err(models::need_mir(name, &reason));
            }
            let id = batch.add(&source, None, &[])?;
            Ok((source, id))
        })();
        plans.insert(name.as_str(), plan);
    }
    if !plans.is_empty() {
        batch.build(request)?;
    }
    let mut attached_contracts = false;
    Ok(report.defaults(&modules, analysis.as_ref(), |name, path| {
        let mut output = if let Some(plan) = plans.get(name) {
            let (source, id) = plan.as_ref().map_err(Clone::clone)?;
            let (checker, _) = batch.checker(id, source)?;
            let (case, show) = (Case::selected(request), crate::search::Show::Nothing);
            match analysis.as_ref().filter(|a| a.proves()) {
                Some(proof) => crate::search::with_proof(&checker, request, &case, show, true, || Ok(proof.answers(Some(models::label(name))))),
                None => checker.explore(request, &case, show, None),
            }?
        } else {
            let mut output = prepare_check(request, manifest, Some(name), false)?.run(&[], None, None)?;
            let (source, case) = (load(name, path)?, Case::selected(request));
            crate::relaxed::judge(&mut output, request, &source, &case);
            crate::relaxed::judge_package(&mut output, request, &source, &package_sources(manifest));
            crate::search::mir(&mut output, request, Some((&source, &case)));
            if let (Some(report), Some(proof)) = (&mut output.report, analysis.as_ref().filter(|a| a.proves())) {
                report.proved(&proof.answers(Some(models::label(name))));
            }
            output
        };
        if !attached_contracts {
            if let Some(extra) = &contract_claims {
                attached_contracts = true;
                output
                    .report
                    .get_or_insert_with(Box::default)
                    .proved(extra);
            }
        }
        Ok(output)
    }))
}

pub(crate) struct CheckProgram {
    host: backend::BuildHost,
    program: String,
    setup: String,
    execute: String,
    stream: bool,
}

/// Keep the project lock only while populating the archive. Once packed,
/// concurrent agents are free to prepare another check or build here.
pub(crate) fn prepare_check(
    request: &Invocation,
    manifest: &Path,
    module: Option<&str>,
    stream: bool,
) -> Result<CheckProgram, String> {
    let started = Instant::now();
    let rust = module.is_none();
    let chosen_module = module.unwrap_or_default();
    let host = backend::BuildHost::choose().map_err(|message| {
        if let Some(mod_name) = module {
            let pkg_dir = manifest.parent().unwrap_or(Path::new("."));
            let needs_mir = super::model_modules(pkg_dir)
                .ok()
                .and_then(|mods| mods.into_iter().find(|(n, _)| n == mod_name))
                .and_then(|(_, path)| crate::Source::load(&path).ok())
                .and_then(|src| src.program.requires_mir_explorer());
            if let Some(fn_name) = needs_mir {
                let label = if mod_name.is_empty() { "this crate's .dg root" } else { mod_name };
                format!(
                    "{message}\n  {label} uses Danger operations inside Rust function `{fn_name}`, so it requires the MIR explorer (a Linux Rattle toolchain). Use --cargo for Rust alone."
                )
            } else {
                format!(
                    "{message}\n  For self-contained .dg modules add --explorer local. Use --cargo for Rust alone."
                )
            }
        } else {
            message
        }
    })?;
    let (work, _lock) = crate::home::project_cache(manifest)?;
    let local = backend::BuildHost::is_local();
    let target = backend::default_target(Backend::Rattle);
    let platform = super::metadata::TargetPlatform::for_build(target, local);
    let mut graph = Graph::load(manifest, &work, &request.selection, platform)?;
    let root_pkg = graph.package(&graph.root)?;
    let root_name = root_pkg.name.clone();
    // Pick which target owns the module: explicit --lib/--bin, or prefer the target whose root
    // mentions the top-level module segment, falling back to lib if present else the sole bin.
    let top_segment = chosen_module.split("::").next().unwrap_or("");
    let target_mentions = |target: &Target| -> bool {
        if top_segment.is_empty() {
            return target.root.extension().is_some_and(|e| e == "dg");
        }
        std::fs::read_to_string(&target.root)
            .ok()
            .is_some_and(|text| {
                text.contains(&format!("mod {top_segment};"))
                    || text.contains(&format!("mod {top_segment} "))
            })
    };
    let (use_lib, use_bin) = if rust {
        (false, request.bin.clone())
    } else if request.lib {
        (true, None)
    } else if let Some(bin) = &request.bin {
        (false, Some(bin.clone()))
    } else if root_pkg.lib.as_ref().is_some_and(target_mentions) {
        (true, None)
    } else if let Some(bin) = root_pkg.bins.iter().find(|b| target_mentions(b)) {
        (false, Some(bin.name.clone()))
    } else if root_pkg.lib.is_some() {
        (true, None)
    } else if root_pkg.bins.len() == 1 {
        (false, Some(root_pkg.bins[0].name.clone()))
    } else {
        return Err(format!(
            "{} has multiple targets; pass --lib or --bin NAME to select where `{chosen_module}` lives",
            root_pkg.name
        ));
    };

    let dummy_build = Request {
        manifest: manifest.to_owned(),
        bin: use_bin.clone(),
        bench: None,
        lib: use_lib,
        backend: Backend::Rattle,
        target,
        release: false,
        verdict: false,
        machine: backend::Machine::AcquireRelease,
        trust_deps: false,
        target_cpu: None,
        output: None,
        selection: request.selection.clone(),
    };
    let (units_initial, _) = units(&graph, &dummy_build)?;
    let bin_name = if use_lib {
        None
    } else {
        units_initial.last().map(|unit| unit.target.name.clone())
    };
    let report = scripts::run(
        &graph,
        &work,
        &request.selection,
        bin_name.as_deref(),
        false,
        !rust,
        None,
    )?;
    graph.narrow_to_artifacts(&report.artifacts);
    let outputs = report.outputs;
    let (units, macros) = units(&graph, &dummy_build)?;
    let crates = host::build(&graph, &outputs, &work, &macros)?;
    let panics = super::panic::resolve_for_check(&graph, &units)?;
    let prepared = prepare(&graph, false, &work, &units, &outputs, &crates, module)?;
    if stream || request.verbose {
        let label = if chosen_module.is_empty() {
            root_name.as_str()
        } else {
            chosen_module
        };
        eprintln!(
            "danger: checking `{label}` ({} crates prepared in {:.1} s)",
            units.len(),
            started.elapsed().as_secs_f64()
        );
    }

    from_prepared(request, host, prepared, target, rust, stream, panics)
}

pub(super) fn from_prepared(
    request: &Invocation,
    host: backend::BuildHost,
    prepared: super::Prepared,
    target: backend::Target,
    rust: bool,
    stream: bool,
    panics: super::panic::Panics,
) -> Result<CheckProgram, String> {
    let rust_flag = if rust { " --rust" } else { "" };
    let fine_flag = if request.fine { " --fine" } else { "" };
    let panic_flag = panics.flag();
    let target_flag = format!(" --target {}", target.name());
    let extra_args: String = request
        .passthrough
        .iter()
        .map(|a| format!(" {}", shell_quote(a)))
        .collect();
    let program = &prepared.program;
    let setup = format!(
        "set -euo pipefail\nbuilds=${{DANGER_BUILD_DIR:-$HOME/.cache/danger/build}}\nmkdir -p \"$builds\"\ndir=$(mktemp -d \"$builds/cargo-check-{program}.XXXXXX\")\n\
         trap 'find \"$dir\" -type f -delete; find \"$dir\" -depth -type d -empty -delete' EXIT\n\
         base64 -d > \"$dir/crates.tar.gz\" <<'{END_OF_TEXT}'\n{}{END_OF_TEXT}\n\
         tar -C \"$dir\" -xzf \"$dir/crates.tar.gz\"\n\
         cat > \"$dir/rattle-library.sh\" <<'{END_OF_TEXT}'\n{LIBRARY_SCRIPT}{END_OF_TEXT}\n\
         cat > \"$dir/cargo-check.sh\" <<'{END_OF_TEXT}'\n{CHECK_SCRIPT}{END_OF_TEXT}\n",
        super::archive(&prepared)?
    );
    let execute = format!(
        "bash \"$dir/cargo-check.sh\"{rust_flag}{fine_flag}{panic_flag}{target_flag} \"$dir\" --{extra_args}\n"
    );
    Ok(CheckProgram {
        host: host.with_packages(
            &format!("cargo-check-{program}"),
            prepared.transformed.then_some(prepared.dir),
            prepared.origins,
        ),
        program: prepared.program,
        setup,
        execute,
        stream,
    })
}

impl CheckProgram {
    pub(crate) fn run_cases(
        mut self,
        cases: &[crate::cli::report::Case],
    ) -> Result<backend::CheckResults, String> {
        // The archive is immutable. Always start from the original feature
        // list, including after a failed compile or an expected violation.
        self.setup
            .push_str("cp \"$dir/options.txt\" \"$dir/base-options\"\n");
        let body = format!(
            r#"cp "$dir/base-options" "$dir/options.txt"
for word in "$@"; do printf '%s\n' "$word" >> "$dir/options.txt"; done
{}"#,
            self.execute
        );
        self.host
            .check_cases(self.setup, &body, &self.program, cases)
    }

    pub(crate) fn run(
        &self,
        variants: &[String],
        model: Option<&str>,
        spec: Option<&str>,
    ) -> Result<backend::ExploreOutput, String> {
        let mut script = self.setup.clone();
        // Names come from the parsed model. Quote the complete word and
        // keep the one-option-per-line protocol used by cargo-check.sh.
        let spec = spec.map(|s| format!("danger_spec_{s}"));
        for name in variants
            .iter()
            .map(String::as_str)
            .chain(model)
            .chain(spec.as_deref())
        {
            if name.contains(['\n', '\r']) {
                return Err("a model feature contains a line break".into());
            }
            let word = shell_quote(&format!("{}/{name}", self.program));
            script.push_str(&format!(
                "printf '%s\\n' --feature {word} >> \"$dir/options.txt\"\n"
            ));
        }
        script.push_str(&self.execute);
        let output = self.host.run(
            script,
            if self.stream {
                backend::Capture::Stdout
            } else {
                backend::Capture::Both
            },
        )?;
        Ok(output.into())
    }
}

fn package_sources(manifest: &Path) -> Vec<std::path::PathBuf> {
    crate::relaxed::sources(&manifest.parent().unwrap_or(Path::new(".")).join("src"))
}
