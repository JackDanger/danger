//! Build a test plan with one exact expected verdict per case and explorer.
use crate::ast::{walk, Program, SharedKind, StmtKind};
use crate::backend::{Explore, ExploreOutput};
use crate::cli::report::{Case, Report};
use crate::search::{self, Checker, Show};
use crate::{cargo, relaxed, Explorer, Invocation, Source, Verdict};
use danger_rt::claims::Claim;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::RwLock;
use std::time::{Duration, Instant};

fn fine_matches_coarse(program: &Program, inv: &Invocation, case: &Case) -> bool {
    if inv.trace.is_some()
        || case.spec.is_some()
        || case.expected.proves()
        || program.unwinds
        || program.restarts.is_some()
        || program.shared.iter().any(|s| matches!(s.kind, SharedKind::Mutex { .. }))
        || program.procs.iter().any(|p| p.mailbox.is_some())
    {
        return false;
    }
    let mut uses_lock_or_send = false;
    for proc in &program.procs {
        walk(&proc.body, &mut |stmt| {
            if matches!(stmt.kind, StmtKind::Lock { .. } | StmtKind::Send { .. }) {
                uses_lock_or_send = true;
            }
        });
    }
    !uses_lock_or_send
}

fn paired_fine(program: &Program, inv: &Invocation, coarse: &Case, next: Option<&Case>) -> bool {
    let Some(fine) = next else { return false };
    coarse.mode == "coarse"
        && fine.mode == "fine"
        && coarse.variants == fine.variants
        && coarse.model == fine.model
        && coarse.spec == fine.spec
        && coarse.expected == fine.expected
        && fine_matches_coarse(program, inv, coarse)
}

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
        let modes = if e.expected(local).proves() { &modes[..1] } else { modes };
        // `proved CLAIM` of a claim that only a spec states is a proof of that spec.
        let spec = match e.expected(local) {
            _ if e.spec.is_some() => e.spec.clone(),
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
            let mut k = 0;
            while k < checks.len() {
                let (case, id) = &checks[k];
                let paired = paired_fine(&source.program, inv, case, checks.get(k + 1).map(|(c, _)| c));
                let (checker, is_weak) = batch.checker(id, &source)?;
                weak |= is_weak;
                let started = Instant::now();
                let progress = report.checking(case);
                let output = local_check(&checker, inv, case, progress.0)?;
                drop(progress);
                if paired {
                    report.record(Some(label), case, output.clone(), started.elapsed());
                    report.record(Some(label), &checks[k + 1].0, output, Duration::ZERO);
                    k += 2;
                } else {
                    report.record(Some(label), case, output, started.elapsed());
                    k += 1;
                }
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
    // Atomicity is a runtime option. Coarse and fine tests of the same generated model and features
    // use one executable.
    let mut weak = false;
    let mut checkers: Vec<Checker<'_>> = Vec::new();
    let mut uses = Vec::new();
    for (k, case) in cases.iter().enumerate() {
        let last = k.checked_sub(1).map(|k| &cases[k]);
        if last.is_none_or(|last| last.model != case.model || last.variants != case.variants) {
            checkers.push(Checker::new(source, case.model.as_deref(), &case.variants));
        }
        uses.push(checkers.len() - 1);
    }
    let mut groups: Vec<(usize, Option<usize>)> = Vec::new();
    let mut k = 0;
    while k < cases.len() {
        if paired_fine(&source.program, inv, &cases[k], cases.get(k + 1)) {
            groups.push((k, Some(k + 1)));
            k += 2;
        } else {
            groups.push((k, None));
            k += 1;
        }
    }
    let (watched, shown) = (report.watched(), AtomicUsize::new(0));
    let run = |g: usize| {
        let k = groups[g].0;
        let started = Instant::now();
        let progress = watched && shown.load(Ordering::Relaxed) == g;
        (local_check(&checkers[uses[k]], inv, &cases[k], progress), started.elapsed())
    };
    let (apart, beside) = (RwLock::new(()), width(&cases) > 1);
    let among = |g: usize| {
        let _beside = apart.read().unwrap_or_else(|e| e.into_inner());
        run(g)
    };
    let mut last_model: Option<&Option<String>> = None;
    side_by_side(groups.len(), width(&cases), among, |g, wait| {
        let (k, fine_idx) = groups[g];
        let case = &cases[k];
        shown.store(g, Ordering::Relaxed);
        let progress = report.checking(case);
        if last_model != Some(&case.model) {
            weak |= source.lower(case.model.as_deref(), false)?.weak;
            last_model = Some(&case.model);
        }
        let (mut output, mut took) = wait();
        if beside && output.as_ref().is_ok_and(short_of_memory) {
            let _alone = apart.write().unwrap_or_else(|e| e.into_inner());
            (output, took) = run(g);
        }
        drop(progress);
        let out = output?;
        if let Some(fk) = fine_idx {
            report.record(module, case, out.clone(), took);
            report.record(module, &cases[fk], out, Duration::ZERO);
        } else {
            report.record(module, case, out, took);
        }
        Ok(())
    })?;
    weak_note(weak, inv);
    Ok(())
}

/// How many cases run at the same time. One search leaves cores idle, as one thread of it decides
/// what the others found. A prover takes all of them.
fn width(cases: &[Case]) -> usize {
    let one = std::env::var("DANGER_CHECK_THREADS").is_ok_and(|n| n.trim() == "1");
    let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
    if one || cores < 4 || cases.iter().any(|case| case.expected.proves()) { 1 } else { 2 }
}

/// Whether a search came to no verdict because it had too little memory, which it may have had for
/// the search beside it.
fn short_of_memory(output: &ExploreOutput) -> bool {
    crate::cli::report::interrupted(output.exit_code).is_some() || output.stdout.contains("DANGER_STATE_MEMORY_MB") || output.stderr.contains("DANGER_STATE_MEMORY_MB")
}

/// Runs `run(k)` for each `k` below `count`, `width` of them at a time, and hands each to `take` in
/// order, with what waits for its answer. No more are started once `take` fails.
fn side_by_side<T: Send>(
    count: usize, width: usize, run: impl Fn(usize) -> T + Sync,
    mut take: impl FnMut(usize, &dyn Fn() -> T) -> Result<(), String>,
) -> Result<(), String> {
    if width < 2 || count < 2 {
        return (0..count).try_for_each(|k| take(k, &|| run(k)));
    }
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        let (answers, asked): (Vec<_>, Vec<_>) = (0..count).map(|_| std::sync::mpsc::channel()).unzip();
        for _ in 0..width.min(count) {
            let (next, run, answers) = (&next, &run, answers.clone());
            scope.spawn(move || {
                while let Some((k, answer)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|k| Some((k, answers.get(k)?))) {
                    let _ = answer.send(run(k));
                }
            });
        }
        drop(answers);
        let taken = asked.iter().enumerate().try_for_each(|(k, answer)| take(k, &|| answer.recv().expect("a case that was started ends")));
        next.store(count, Ordering::Relaxed);
        taken
    })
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
        if let (Some(report), true) = (&mut output.report, case.expected.proves()) {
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
) -> Result<ExploreOutput, String> {
    let show = if progress { Show::Progress } else { Show::Nothing };
    if !case.expected.proves() {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn answers_come_in_order_and_no_case_starts_after_a_failure() {
        for width in [1, 2, 3] {
            let slow_first = |k: usize| {
                std::thread::sleep(std::time::Duration::from_millis(if k == 0 { 30 } else { 1 }));
                k * 10
            };
            let mut seen = Vec::new();
            side_by_side(5, width, slow_first, |k, wait| {
                seen.push((k, wait()));
                Ok(())
            })
            .unwrap();
            assert_eq!(seen, [(0, 0), (1, 10), (2, 20), (3, 30), (4, 40)], "{width} at a time");

            let started = AtomicUsize::new(0);
            let count = |k: usize| {
                started.fetch_add(1, Ordering::Relaxed);
                std::thread::sleep(std::time::Duration::from_millis(20));
                k
            };
            let failed = side_by_side(100, width, count, |k, wait| if wait() == 1 { Err(format!("case {k}")) } else { Ok(()) });
            assert_eq!(failed, Err("case 1".into()));
            assert!(started.into_inner() < 50, "{width} at a time");
        }
    }

    #[test]
    fn a_search_that_ran_out_of_memory_is_told_from_one_with_a_verdict() {
        let output = |exit_code: i32, stdout: &str| ExploreOutput { exit_code, stdout: stdout.into(), stderr: String::new(), report: None };
        assert!(short_of_memory(&output(137, "")), "killed");
        assert!(short_of_memory(&output(2, "give the search more memory with DANGER_STATE_MEMORY_MB, or pass")));
        assert!(!short_of_memory(&output(1, "INVARIANT VIOLATED")));
        assert!(!short_of_memory(&output(2, "stopped at --max-states 100")));
    }

    #[test]
    fn fine_mode_is_paired_only_without_locks_or_mailboxes() {
        let parse = |src: &str| crate::parser::parse(crate::lexer::lex(src).unwrap()).unwrap();
        let inv = Invocation::default();
        let coarse = Case { mode: "coarse", variants: Vec::new(), model: None, spec: None, expected: Verdict::Pass };
        let fine = Case { mode: "fine", variants: Vec::new(), model: None, spec: None, expected: Verdict::Pass };
        let atomic = parse("shared x: u64 = 0; proc p { fetch x += 1; } invariant ok: x <= 1;");
        let mutex = parse("shared m: Mutex<u64> = 0; proc p { lock g = m { *g += 1; } }");
        let mail = parse("enum M { Go } proc p mailbox<M> { receive { M::Go => {} } } proc q { send to p: M::Go; }");
        assert!(paired_fine(&atomic, &inv, &coarse, Some(&fine)));
        assert!(!paired_fine(&mutex, &inv, &coarse, Some(&fine)));
        assert!(!paired_fine(&mail, &inv, &coarse, Some(&fine)));
        let traced = Invocation { trace: Some("t.json".into()), ..Invocation::default() };
        assert!(!paired_fine(&atomic, &traced, &coarse, Some(&fine)));
    }
}
