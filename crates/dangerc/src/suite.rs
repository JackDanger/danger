//! Build a test plan with one exact expected verdict per case and explorer.
use crate::backend::Explore;
use crate::cli::report::{Case, Report};
use crate::search::{self, Checker, Show};
use crate::{cargo, relaxed, Explorer, Invocation, Source, Verdict};
use danger_rt::claims::Claim;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

fn cases(source: &Source, report: &mut Report<'_>, inv: &Invocation, local: bool) -> Vec<Case> {
    let mut cases = Vec::new();
    for e in &source.program.expectations {
        if e.slow && inv.quick {
            report.skipped += 1;
            continue;
        }
        if local && source.program.unwinds {
            report.deferred += 1;
            continue;
        }
        let modes: &[&str] = if local {
            &["coarse", "fine"]
        } else if inv.fine {
            &["fine"]
        } else {
            &["coarse"]
        };
        // A proof takes the coarse steps, whatever step size a search runs at.
        let modes = if matches!(e.expected(local), Verdict::Proved { .. }) { &modes[..1] } else { modes };
        // `proved CLAIM` of a claim that only a spec states is a proof of that spec.
        let spec = match e.expected(local) {
            Verdict::Proved { claim, .. } if !source.program.invariants.iter().chain(&source.program.lemmas).any(|i| i.name == *claim) => {
                source.program.specs.iter().find(|s| s.invariants.iter().chain(&s.lemmas).any(|i| i.name == *claim)).map(|s| s.name.clone())
            }
            _ => None,
        };
        for mode in modes {
            cases.push(Case {
                mode,
                variants: e.variants.clone(),
                model: e.model.clone(),
                spec: spec.clone(),
                expected: e.expected(local).clone(),
            });
        }
    }
    let proven: Vec<&str> = cases.iter().filter_map(|c| c.spec.as_deref()).collect::<Vec<_>>();
    let proven: Vec<String> = proven.into_iter().map(str::to_owned).collect();
    for spec in &source.program.specs {
        if proven.contains(&spec.name) {
            continue;
        }
        if !spec.invariants.is_empty() || !spec.properties.is_empty() {
            if local && source.program.unwinds {
                report.deferred += 1;
                continue;
            }
            cases.push(Case {
                mode: "spec",
                variants: Vec::new(),
                model: None,
                spec: Some(spec.name.clone()),
                expected: Verdict::Pass,
            });
        }
    }
    cases
}

pub(crate) fn cargo(inv: &Invocation, manifest: PathBuf) -> Result<ExitCode, String> {
    let modules = cargo::model_modules(manifest.parent().unwrap_or(Path::new(".")))?;
    if modules.is_empty() {
        let action = if inv.list {
            "`danger test -- --list` to list Rust tests"
        } else {
            "`danger test --cargo` for Rust tests"
        };
        return Err(format!("{} has no .dg models under src/. Use {action} or `danger check --explorer mir` to explore a binary.", manifest.display()));
    }
    let modules = cargo::models::select(inv, modules)?;
    // A preview of a MIR-only project remains useful before setup. No
    // connection is made and the replay commands explicitly select MIR.
    let mir_plan = inv.list && inv.explorer.is_none();
    let (modules, in_package): (Vec<_>, Vec<_>) = modules.into_iter().partition(|(_, path)| {
        let planned = mir_plan && Source::load(path).is_ok_and(|s| cargo::models::reason(&s.program).is_some());
        !planned && cargo::models::explorer_for(inv, path) == Explorer::Prototype
    });
    if !modules.is_empty() && inv.fine {
        return Err(
            "local tests already run both atomicity modes. Omit --fine or use --explorer mir."
                .into(),
        );
    }
    let engine = match (modules.is_empty(), in_package.is_empty()) {
        (true, _) => "mir",
        (_, true) => "local",
        _ => "mixed",
    };
    let mut report = Report::start(inv, engine);
    report.in_package(&in_package);
    if !modules.is_empty() {
        local_package(inv, &manifest, modules, &mut report)?;
    }
    for (module, path) in in_package {
        let source = Source::load(&path)?;
        let label = cargo::models::label(&module);
        let mut cases = cases(&source, &mut report, inv, false);
        if cases.is_empty() && source.program.expectations.is_empty() {
            cases.push(Case {
                mode: if inv.fine { "fine" } else { "coarse" },
                variants: Vec::new(),
                model: None,
                spec: None,
                expected: Verdict::Pass,
            });
        }
        for case in &cases {
            source.validate_case(&case.variants, case.model.as_deref(), case.spec.as_deref())?;
        }
        if inv.list {
            for case in &cases {
                report.plan(Some(label), case);
            }
            continue;
        }
        if cases.is_empty() {
            continue;
        }
        let program = cargo::prepare_check(inv, &manifest, Some(&module), false)?;
        report.batch(Some(label), &cases, || judged(program.run_cases(&cases)?, inv, &source, &cases))?;
    }
    Ok(report.finish())
}

fn local_package(
    inv: &Invocation,
    manifest: &Path,
    modules: Vec<(String, PathBuf)>,
    report: &mut Report<'_>,
) -> Result<(), String> {
    // Planning is read-only, even on machines without Cargo.
    let mut batch = (!inv.list)
        .then(|| cargo::checkers::Batch::new(manifest))
        .transpose()?;
    let mut plans = Vec::new();
    for (module, path) in modules {
        let mut source = Source::load(&path)?;
        source.show_timings = inv.verbose;
        let label = cargo::models::label(&module);
        if let Err(e) = source.program.check_inlined() {
            return Err(cargo::models::need_mir(label, &format!("line {}: {}", e.line, e.message)));
        }
        let mut checks = Vec::new();
        for case in file_plan(inv, &source, report, Some(label))? {
            if let Some(batch) = &mut batch {
                let id = batch.add(&source, case.model.as_deref(), &case.variants)?;
                checks.push((case, id));
            }
        }
        plans.push((module, source, checks));
    }
    if let Some(mut batch) = batch {
        batch.build(inv)?;
        for (module, source, checks) in plans {
            let label = cargo::models::label(&module);
            let mut weak = false;
            for (case, id) in checks {
                let (checker, is_weak) = batch.checker(&id, &source)?;
                weak |= is_weak;
                let started = Instant::now();
                let progress = report.checking(&case);
                let output = local_check(&checker, inv, &case, progress.0)?;
                drop(progress);
                report.record(Some(label), &case, output, started.elapsed());
            }
            weak_note(weak, inv);
        }
    }
    Ok(())
}

pub(crate) fn file(inv: &Invocation, source: &Source) -> Result<ExitCode, String> {
    let local = inv.explorer != Some(Explorer::Mir);
    let mut report = Report::start(inv, if local { "local" } else { "mir" });
    file_cases(inv, source, &mut report, None)?;
    if local && report.matched() {
        report.audit(crate::audit::in_test(source));
    }
    Ok(report.finish())
}

fn file_plan(
    inv: &Invocation,
    source: &Source,
    report: &mut Report<'_>,
    module: Option<&str>,
) -> Result<Vec<Case>, String> {
    let local = inv.explorer != Some(Explorer::Mir);
    if source.program.expectations.is_empty() {
        return Err(format!("{} has no `expect` lines. Add one per variant, such as `expect [] => pass;`, or run `danger check`.",source.display));
    }
    let cases = cases(source, report, inv, local);
    for case in &cases {
        source.validate_case(&case.variants, case.model.as_deref(), case.spec.as_deref())?;
        if inv.list {
            report.plan(module, case);
        }
    }
    Ok(cases)
}

fn file_cases(
    inv: &Invocation,
    source: &Source,
    report: &mut Report<'_>,
    module: Option<&str>,
) -> Result<(), String> {
    let local = inv.explorer != Some(Explorer::Mir);
    let cases = file_plan(inv, source, report, module)?;
    if inv.list || cases.is_empty() {
        return Ok(());
    }
    if !local {
        let program = Explore {
            source: &inv.file,
            project_root: None,
            crate_name: &source.stem,
            danger_model: true,
            unwinds: source.program.unwinds,
            edition: "2021",
            variants: &[],
            model: None,
            spec: None,
            fine: inv.fine,
            passthrough: &inv.passthrough,
            stream: false,
        };
        return report.batch(module, &cases, || judged(program.run_cases(&cases)?, inv, source, &cases));
    }
    let mut weak = false;
    let mut previous: Option<&Case> = None;
    let mut checker = Checker::new(source, None, &[]);
    for case in &cases {
        let started = Instant::now();
        let progress = report.checking(case);
        let output = {
            // Atomicity is a runtime option. Coarse and fine tests of
            // the same generated model and features use one executable.
            if previous.is_none_or(|last| last.model != case.model) {
                weak |= source.lower(case.model.as_deref(), false)?.weak;
            }
            if previous
                .is_none_or(|last| last.model != case.model || last.variants != case.variants)
            {
                checker = Checker::new(source, case.model.as_deref(), &case.variants);
            }
            previous = Some(case);
            local_check(&checker, inv, case, progress.0)?
        };
        drop(progress);
        report.record(module, case, output, started.elapsed());
    }
    weak_note(weak, inv);
    Ok(())
}

fn judged(
    mut results: crate::backend::CheckResults,
    inv: &Invocation,
    source: &Source,
    cases: &[Case],

) -> Result<crate::backend::CheckResults, String> {
    for ((output, _), case) in results.iter_mut().zip(cases) {
        relaxed::judge(output, inv, source, case);
        search::mir(output, inv, Some((source, case)));
        if let (Some(report), Verdict::Proved { .. }) = (&mut output.report, &case.expected) {
            report.proved(&proofs(source, inv, case)?);
        }
    }
    Ok(results)
}

fn weak_note(weak: bool, inv: &Invocation) {
    if weak && !inv.json {
        println!("The local checker explores sequentially consistent schedules and checks for races involving weaker atomic orderings.");
    }
}

/// One case, with a proof if it expects one.
pub(crate) fn local_check(
    checker: &Checker<'_>,
    inv: &Invocation,
    case: &Case,
    progress: bool,
) -> Result<crate::backend::ExploreOutput, String> {
    let show = if progress { Show::Progress } else { Show::Nothing };
    if !matches!(case.expected, Verdict::Proved { .. }) {
        return checker.explore(inv, case, show, None);
    }
    search::with_proof(checker, inv, case, show, false, || proofs(checker.source, inv, case))
}

/// The prover's answers for a case that expects one.
fn proofs(source: &Source, inv: &Invocation, case: &Case) -> Result<Vec<Claim>, String> {
    let check = Invocation {
        command: "check".into(),
        variants: case.variants.clone(),
        model: case.model.clone(),
        fine: case.mode == "fine",
        prove: true,
        spec: case.spec.clone(),
        ..inv.clone()
    };
    let Some(analysis) = crate::formal::Analysis::check(&check, [(source.stem.as_str(), source)])? else { return Ok(Vec::new()) };
    match analysis.failure(inv.strict, None) {
        Some(fault) => Err(format!("a static analysis finds fault with {}: {fault}", source.display)),
        None => Ok(analysis.answers(None)),
    }
}
