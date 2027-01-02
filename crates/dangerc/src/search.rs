//! Runs an explorer and turns what it found into an answer for every claim.

use std::io::{BufRead, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use danger_rt::claims::{Answers, Claim, Kind, Scope, Status, ANSWERS};

use crate::ast::{Invariant, ModelConfig, Only, Program, SharedKind, Tokens, Verdict};
use crate::backend::{code_of, ExploreOutput};
use crate::claims::Report;
use crate::cli::report::{Case, Outcome};
use crate::lexer::Token;
use crate::quick::started;
use crate::{Invocation, Source, Tier};

/// How many states to look at before a proof. Most bugs show within them, at a fraction of the
/// time a proof takes.
const FIRST: usize = 20_000;
/// The bound of the search that follows a proof, since a model that needs one is often endless.
const REST: usize = 1_000_000;

/// The bound of the search for a run that the prover named.
pub(crate) const AGAIN: usize = 100_000;
/// The name of a fact that is not a claim of the program.
pub(crate) const SUGGESTED: &str = "a_suggested_fact";
/// The largest value of a param to build a checker for, since params size its arrays and processes.
pub(crate) const LARGE: u64 = 64;

/// What the person or agent waiting for a search sees of it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Show {
    Nothing,
    /// A state count on the terminal's status line.
    Progress,
    /// The checker's own output as it comes.
    Everything,
}

/// A file that only this search writes, gone when the search is over.
struct Slip(PathBuf);

impl Slip {
    fn new(source: &Source) -> Result<Self, String> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = source.home.work.join("danger");
        std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
        let path = dir.join(format!("answers-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        let slip = Slip(path);
        slip.clear();
        Ok(slip)
    }

    fn clear(&self) {
        let _ = std::fs::remove_file(&self.0);
    }

    fn read(&self) -> Option<Answers> {
        Answers::decode(&std::fs::read_to_string(&self.0).ok()?)
    }
}

impl Drop for Slip {
    fn drop(&mut self) {
        self.clear();
    }
}

/// The checker's options, with its bound replaced by `limit` when there is one.
fn options(inv: &Invocation, limit: Option<usize>) -> Vec<String> {
    let mut out = Vec::new();
    let mut given = inv.passthrough.iter();
    while let Some(arg) = given.next() {
        match (limit, arg.as_str()) {
            (Some(_), "--max-states") => drop(given.next()),
            _ => out.push(arg.clone()),
        }
    }
    if let Some(limit) = limit {
        out.extend(["--max-states".into(), limit.to_string()]);
    }
    out
}

fn bound(inv: &Invocation) -> Option<usize> {
    let at = inv.passthrough.iter().position(|a| a == "--max-states")?;
    inv.passthrough.get(at + 1)?.replace('_', "").parse().ok()
}

/// Everything after `RESULT:` is said again, for all engines together, once they have answered.
fn relay(from: impl Read) -> String {
    let mut all = String::new();
    let mut over = false;
    let mut from = std::io::BufReader::new(from);
    let mut line = Vec::new();
    while from.read_until(b'\n', &mut line).is_ok_and(|n| n > 0) {
        let text = String::from_utf8_lossy(&line).into_owned();
        over |= text.starts_with("RESULT: ");
        if !over {
            print!("{text}");
        }
        all.push_str(&text);
        line.clear();
    }
    all
}

/// The claims of one case, before any engine has answered.
pub(crate) fn open(source: &Source, case: &Case) -> Report {
    let program = source.program.for_build(Only::Model);
    let default = case.variants.is_empty() && case.model.is_none();
    Report::of(&program, &source.display, case.spec.as_deref(), &case.variants, default)
}

pub(crate) fn refused_report(source: &Source, case: &Case, why: &str) -> Report {
    let mut report = open(source, case);
    let answers = Answers { refused: Some(why.to_owned()), ..unanswered(&report, why, "prove the spec with `danger prove`, or narrow the domain for `danger check`") };
    report.searched(&answers);
    report
}

/// The states that an unoptimized checker explores in about the time that an optimized one takes to
/// build.
const QUICK: usize = 250_000;
/// How long an unoptimized checker runs before an optimized one is built beside it. Most models never
/// need the optimizer.
const SOON: Duration = Duration::from_millis(1000);

/// How long the interpreter may take. A checker is built in about twice this.
const AT_ONCE: Duration = Duration::from_millis(100);
/// A case of fewer states is worth interpreting again.
const INTERPRETED: usize = 1000;

/// The checker of one generated model, built when it is first needed.
pub(crate) struct Checker<'s> {
    pub(crate) source: &'s Source,
    model: Option<String>,
    variants: Vec<String>,
    quick: OnceLock<PathBuf>,
    optimized: OnceLock<PathBuf>,
    /// Builds the optimized checker of a model that this source did not generate last.
    maker: Option<Maker<'s>>,
}

type Maker<'s> = Box<dyn Fn() -> Result<PathBuf, String> + Sync + 's>;

impl<'s> Checker<'s> {
    /// The checker of `source` with the values of one `model` block.
    pub(crate) fn new(source: &'s Source, model: Option<&str>, variants: &[String]) -> Self {
        Checker { source, model: model.map(str::to_owned), variants: variants.to_vec(), quick: OnceLock::new(), optimized: OnceLock::new(), maker: None }
    }

    /// One that is already built.
    pub(crate) fn ready(source: &'s Source, binary: &Path) -> Self {
        Checker { source, model: None, variants: Vec::new(), quick: OnceLock::new(), optimized: OnceLock::from(binary.to_owned()), maker: Some(Box::new(|| Err("the checker is gone. Check again.".into()))) }
    }

    /// One whose unoptimized checker is already built. `maker` builds the optimized one.
    pub(crate) fn drafted(source: &'s Source, variants: &[String], draft: &Path, maker: Maker<'s>) -> Self {
        Checker { source, model: None, variants: variants.to_vec(), quick: OnceLock::from(draft.to_owned()), optimized: OnceLock::new(), maker: Some(maker) }
    }

    /// Explores one case, with at most `limit` states if there is one. A recorded run is replayed
    /// long before an optimizer would be done.
    pub(crate) fn explore(&self, inv: &Invocation, case: &Case, show: Show, limit: Option<usize>) -> Result<ExploreOutput, String> {
        if inv.trace.is_some() && self.optimized.get().is_none() {
            let binary = self.built(Tier::Quick)?;
            let output = local(&binary, self.source, inv, case, show, limit)?;
            if output.exit_code == 101 || (output.exit_code >= 129 && output.exit_code != 124) {
                if let Some(again) = self.interpreted_unless(inv, case, show, limit, false, true)? {
                    return Ok(again);
                }
            }
            return Ok(output);
        }
        let forgotten = self.quick.get().is_some_and(|draft| !draft.is_file());
        if self.optimized.get().is_none() && !forgotten && !self.long(case).exists() {
            if let Some(output) = self.interpreted(inv, case, show, limit)? {
                return Ok(output);
            }
            if let Some(output) = self.quickly(inv, case, show, limit)? {
                return Ok(output);
            }
            // Only a hint, so a cache that cannot be written costs time and nothing else.
            let _ = std::fs::create_dir_all(&self.source.crate_dir);
            let _ = std::fs::write(self.long(case), "");
        }
        let binary = self.built(Tier::Optimized)?;
        let started = Instant::now();
        let output = local(&binary, self.source, inv, case, show, limit)?;
        if output.exit_code == 101 || (output.exit_code >= 129 && output.exit_code != 124) {
            // The checker died mid-search: a panic of the model that nothing caught. The
            // interpreter answers with the fault as the verdict it always was.
            if let Some(again) = self.interpreted_unless(inv, case, show, limit, false, true)? {
                return Ok(again);
            }
        }
        if started.elapsed() < SOON / 4 && output.report.as_ref().is_some_and(|r| !r.stopped_at_bound() && r.states().is_some_and(|n| n < QUICK)) {
            let _ = std::fs::remove_file(self.long(case));
        }
        Ok(output)
    }

    /// One build serves every case of the same model and variants. Another command may have cleared
    /// its file away during a long search, and then it is built again under the same name.
    fn built(&self, tier: Tier) -> Result<PathBuf, String> {
        let cell = if tier == Tier::Quick { &self.quick } else { &self.optimized };
        let ready = || cell.get().filter(|binary| binary.is_file()).cloned();
        if let Some(binary) = ready() {
            return Ok(binary);
        }
        crate::quick::in_turn(|| {
            // The case beside this one may have built it by now.
            if let Some(binary) = ready() {
                return Ok(binary);
            }
            let made = match &self.maker {
                Some(make) if tier == Tier::Optimized => make()?,
                _ => self.source.checker(self.model.as_deref(), &self.variants, tier)?,
            };
            let _ = cell.set(made.clone());
            Ok(made)
        })
    }

    /// What the interpreter finds, if it knows all of the checker, is done soon, and rustc finds
    /// nothing wrong with the program meanwhile.
    fn interpreted(&self, inv: &Invocation, case: &Case, show: Show, limit: Option<usize>) -> Result<Option<ExploreOutput>, String> {
        self.interpreted_unless(inv, case, show, limit, self.quick.get().is_some() || self.compiled(case).exists(), false)
    }

    /// What the interpreter finds, when `skip` does not rule it out: the first ask of a check, and
    /// (`last_resort`) the answer when a compiled checker dies without a verdict.
    fn interpreted_unless(&self, inv: &Invocation, case: &Case, show: Show, limit: Option<usize>, skip: bool, last_resort: bool) -> Result<Option<ExploreOutput>, String> {
        if cfg!(test) || skip || self.maker.is_some() || case.spec.is_some() || std::env::var_os("DANGER_CHECKER").is_some_and(|how| how == "compiled") {
            return Ok(None);
        }
        let (slip, started) = (Slip::new(self.source)?, Instant::now());
        let ran = self.source.drafted(self.model.as_deref(), &self.variants, |quick, text| {
            if !last_resort && quick.is_built(text) {
                return None;
            }
            let file = slip.0.with_extension("rs");
            std::fs::write(&file, text).ok()?;
            let mut asked = Command::new(std::env::current_exe().ok()?);
            asked.arg(crate::interpret::CHECK).arg(&file).arg(&self.source.stem).arg(self.variants.join(","));
            // The explorer starts threads of its own.
            asked.env("RUST_MIN_STACK", crate::interpret::STACK.to_string());
            let cmd = asked_of(asked, inv, case, limit, &slip);
            let over = Arc::new(AtomicBool::new(false));
            let ended = std::thread::scope(|scope| {
                let sound = scope.spawn(|| crate::quick::until(&over, || quick.is_sound(text)));
                let ended = within(cmd, AT_ONCE);
                let unsure = match &ended {
                    Ok(Some(output)) => output.exit_code == crate::interpret::UNSURE,
                    Ok(None) => {
                        // Only a hint: the next check of the model builds its checker at once.
                        let _ = std::fs::write(self.compiled(case), "");
                        true
                    }
                    Err(_) => true,
                };
                over.store(unsure, Ordering::Relaxed);
                (sound.join().unwrap_or(false) && !unsure).then_some(ended)
            });
            let _ = std::fs::remove_file(&file);
            ended?.ok()?
        })?;
        let Some(output) = ran.map(|output| reported(output, &slip, self.source, inv, case)) else { return Ok(None) };
        if self.source.show_timings {
            eprintln!("danger: checker interpreted, types checked (rustc) {:.2} s", started.elapsed().as_secs_f64());
        }
        Ok(self.told(output, show))
    }

    /// Shows the output of a search that came to its end.
    fn told(&self, output: ExploreOutput, show: Show) -> Option<ExploreOutput> {
        let ended = output.report.is_some() && crate::cli::report::interrupted(output.exit_code).is_none();
        if ended && show == Show::Everything {
            eprint!("{}", output.stderr);
            relay_text(&output.stdout);
        }
        ended.then_some(output)
    }

    /// What an unoptimized checker finds, if it finishes before `DRAFT_PROBE`. Otherwise it is
    /// stopped before building the optimized checker so `rustc -O` runs without contention.
    fn quickly(&self, inv: &Invocation, case: &Case, show: Show, limit: Option<usize>) -> Result<Option<ExploreOutput>, String> {
        if self.maker.is_none() && self.source.has_optimized(self.model.as_deref(), &self.variants) {
            return Ok(None);
        }
        let binary = self.built(Tier::Quick)?;
        let slip = Slip::new(self.source)?;
        let Some(output) = within(command(&binary, inv, case, limit, &slip), DRAFT_PROBE).map_err(|e| failed(self.source, &e))? else {
            return Ok(None);
        };
        let output = reported(output, &slip, self.source, inv, case);
        if output.report.as_ref().is_some_and(|r| r.states().is_some_and(|n| n < INTERPRETED)) {
            let _ = std::fs::remove_file(self.compiled(case));
        }
        Ok(self.told(output, show))
    }

    /// Present once the case took an optimized checker, which the next run then starts with.
    fn long(&self, case: &Case) -> PathBuf {
        self.hint("long", case)
    }

    /// Present once the interpreter took too long for the case.
    fn compiled(&self, case: &Case) -> PathBuf {
        self.hint("compiled", case)
    }

    fn hint(&self, what: &str, case: &Case) -> PathBuf {
        let names = [self.variants.join("+"), case.model.clone().unwrap_or_default(), case.spec.clone().unwrap_or_default(), case.mode.to_string()];
        self.source.crate_dir.join(format!("{what}-{}", names.join("-")))
    }
}

/// Runs `cmd` to its end, or gives up and stops it after `time`.
pub(crate) fn within(cmd: Command, time: Duration) -> std::io::Result<Option<ExploreOutput>> {
    let end = Instant::now() + time;
    unless(cmd, &|| Instant::now() > end)
}

/// Runs `cmd` to its end, or stops it once `over` says so.
fn unless(mut cmd: Command, over: &dyn Fn() -> bool) -> std::io::Result<Option<ExploreOutput>> {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = started(|| cmd.spawn())?;
    fn all(from: Option<Box<dyn Read + Send>>) -> std::thread::JoinHandle<String> {
        std::thread::spawn(move || {
            let mut text = Vec::new();
            let _ = from.expect("the output is piped").read_to_end(&mut text);
            String::from_utf8_lossy(&text).into_owned()
        })
    }
    let stdout = all(child.stdout.take().map(|s| Box::new(s) as _));
    let stderr = all(child.stderr.take().map(|s| Box::new(s) as _));
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if over() {
            child.kill()?;
            child.wait()?;
            return Ok(None);
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    let text = |t: std::thread::JoinHandle<String>| t.join().unwrap_or_default();
    Ok(Some(ExploreOutput { exit_code: code_of(status), stdout: text(stdout), stderr: text(stderr), report: None }))
}

/// How long the draft checker runs before stopping so the optimized build runs uncontended.
const DRAFT_PROBE: Duration = Duration::from_millis(1500);

/// What came first of a search and of a build that would make it faster.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) enum First {
    Ended(ExploreOutput),
    Built(Result<PathBuf, String>),
}

/// Runs `cmd`, and if it is not over `soon`, builds something faster beside it. The one that is done
/// first stops the other.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn race(cmd: Command, soon: Duration, build: impl FnOnce() -> Result<PathBuf, String>) -> std::io::Result<First> {
    let (ended, built) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicBool::new(false)));
    let (tell, told) = std::sync::mpsc::channel();
    let search = std::thread::spawn({
        let (ended, built) = (Arc::clone(&ended), Arc::clone(&built));
        move || {
            let _tell: std::sync::mpsc::Sender<()> = tell;
            let output = unless(cmd, &|| built.load(Ordering::Relaxed));
            ended.store(true, Ordering::Relaxed);
            output
        }
    });
    // The other thread never sends. It lets go of the channel when the search is over.
    let _ = told.recv_timeout(soon);
    let made = if ended.load(Ordering::Relaxed) { Err(String::new()) } else { crate::quick::until(&ended, build) };
    built.store(true, Ordering::Relaxed);
    match search.join().map_err(|_| std::io::Error::other("the search was lost"))?? {
        Some(output) => Ok(First::Ended(output)),
        None => Ok(First::Built(made)),
    }
}

fn failed(source: &Source, why: &std::io::Error) -> String {
    format!("cannot run the checker built for {}: {why}", source.display)
}

/// Explores one case with the checker built for it, which leaves its answers in `slip`.
fn command(binary: &Path, inv: &Invocation, case: &Case, limit: Option<usize>, slip: &Slip) -> Command {
    asked_of(Command::new(binary), inv, case, limit, slip)
}

/// Asks what explores one case the question of that case.
fn asked_of(mut cmd: Command, inv: &Invocation, case: &Case, limit: Option<usize>, slip: &Slip) -> Command {
    cmd.args(options(inv, limit)).env(ANSWERS, &slip.0).env_remove("DANGER_CHECK_PROGRESS").env_remove("DANGER_SPEC");
    if case.mode == "fine" || (case.spec.is_some() && inv.fine) {
        cmd.arg("--fine");
    }
    // There is nothing to find past the failures that a case expects.
    match &case.expected {
        _ if inv.trace.is_some() => {}
        Verdict::Pass | Verdict::Proved { .. } | Verdict::Unproved(_) => {}
        Verdict::Violates(names) => {
            cmd.args(["--until", &names.join(",")]);
        }
        _ => {
            cmd.arg("--first-failure");
        }
    }
    if let Some(spec) = &case.spec {
        cmd.env("DANGER_SPEC", spec);
    }
    if let Some(trace) = &inv.trace {
        cmd.arg("--trace").arg(trace);
    }
    cmd
}

/// Explores one case with the checker built for it.
fn local(binary: &Path, source: &Source, inv: &Invocation, case: &Case, show: Show, limit: Option<usize>) -> Result<ExploreOutput, String> {
    let mut shards_n: Option<usize> = None;
    let mut shard_dir: Option<PathBuf> = None;
    let mut saw_shard = false;
    let mut stripped = Vec::new();
    let mut iter = inv.passthrough.iter();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--shards" => {
                let raw = iter.next().ok_or("--shards needs an integer >= 2")?;
                let n = raw.parse::<usize>().ok().filter(|&n| n >= 2).ok_or_else(|| format!("--shards needs an integer >= 2, got `{raw}`"))?;
                shards_n = Some(n);
            }
            "--shard-dir" => {
                let raw = iter.next().ok_or("--shard-dir needs a directory path")?;
                if raw.is_empty() {
                    return Err("--shard-dir needs a directory path".into());
                }
                shard_dir = Some(PathBuf::from(raw));
            }
            "--shard" => {
                saw_shard = true;
                stripped.push(arg.clone());
                if let Some(val) = iter.next() {
                    stripped.push(val.clone());
                }
            }
            _ => stripped.push(arg.clone()),
        }
    }
    if let Some(total) = shards_n {
        if saw_shard {
            return Err("choose either --shards N or --shard K/M".into());
        }
        return local_sharded(binary, source, inv, case, show, limit, total, shard_dir, stripped);
    }
    let slip = Slip::new(source)?;
    let mut cmd = command(binary, inv, case, limit, &slip);
    let failed = |e| failed(source, &e);
    let output: ExploreOutput = match show {
        Show::Nothing => started(|| cmd.output()).map_err(failed)?.into(),
        Show::Progress => {
            cmd.env("DANGER_CHECK_PROGRESS", "1").stderr(Stdio::inherit());
            started(|| cmd.output()).map_err(failed)?.into()
        }
        Show::Everything => {
            cmd.stdout(Stdio::piped()).stderr(Stdio::inherit());
            let mut child = started(|| cmd.spawn()).map_err(failed)?;
            let stdout = relay(child.stdout.take().expect("the output is piped"));
            let status = child.wait().map_err(failed)?;
            ExploreOutput { exit_code: code_of(status), stdout, stderr: String::new(), report: None }
        }
    };
    Ok(reported(output, &slip, source, inv, case))
}

/// Tells each of the local shards of one search how many share its spill cap: they spill to one disk,
/// so each takes that part of `DANGER_STATE_DISK_MB`, or of its default (danger-rt's `check/history.rs`).
const SPILL_SHARDS: &str = "DANGER_STATE_DISK_SHARDS";

struct ShardDirGuard(Option<PathBuf>);
impl Drop for ShardDirGuard {
    fn drop(&mut self) {
        if let Some(dir) = self.0.take() {
            let _ = std::fs::remove_dir_all(dir);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn local_sharded(
    binary: &Path,
    source: &Source,
    inv: &Invocation,
    case: &Case,
    show: Show,
    limit: Option<usize>,
    total: usize,
    explicit_dir: Option<PathBuf>,
    stripped: Vec<String>,
) -> Result<ExploreOutput, String> {
    static SHARD_SEQ: AtomicUsize = AtomicUsize::new(0);
    let (dir, cleanup) = match explicit_dir {
        Some(dir) => (dir, ShardDirGuard(None)),
        None => {
            let base = source.home.work.join("danger");
            std::fs::create_dir_all(&base).map_err(|e| format!("cannot create {}: {e}", base.display()))?;
            let dir = base.join(format!("shards-{}-{}", std::process::id(), SHARD_SEQ.fetch_add(1, Ordering::Relaxed)));
            let _ = std::fs::remove_dir_all(&dir);
            (dir.clone(), ShardDirGuard(Some(dir)))
        }
    };
    std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
    let slip = Slip::new(source)?;
    let mut base_inv = inv.clone();
    base_inv.passthrough = stripped;
    let failed = |e| failed(source, &e);
    let mut helpers = Vec::with_capacity(total - 1);
    for k in 1..total {
        let mut cmd = Command::new(binary);
        cmd = asked_of(cmd, &base_inv, case, limit, &slip);
        cmd.env_remove(ANSWERS)
            .env(SPILL_SHARDS, total.to_string())
            .args(["--shard", &format!("{k}/{total}"), "--shard-dir"])
            .arg(&dir)
            .stdout(Stdio::null())
            .stderr(Stdio::inherit());
        helpers.push((k, started(|| cmd.spawn()).map_err(failed)?));
    }
    let mut cmd0 = command(binary, &base_inv, case, limit, &slip);
    cmd0.env(SPILL_SHARDS, total.to_string()).args(["--shard", &format!("0/{total}"), "--shard-dir"]).arg(&dir);
    let output: ExploreOutput = match show {
        Show::Nothing => started(|| cmd0.output()).map_err(failed)?.into(),
        Show::Progress => {
            cmd0.env("DANGER_CHECK_PROGRESS", "1").stderr(Stdio::inherit());
            started(|| cmd0.output()).map_err(failed)?.into()
        }
        Show::Everything => {
            cmd0.stdout(Stdio::piped()).stderr(Stdio::inherit());
            let mut child = started(|| cmd0.spawn()).map_err(failed)?;
            let stdout = relay(child.stdout.take().expect("the output is piped"));
            let status = child.wait().map_err(failed)?;
            ExploreOutput { exit_code: code_of(status), stdout, stderr: String::new(), report: None }
        }
    };
    let mut helper_err = None;
    for (k, mut child) in helpers {
        match child.wait() {
            Ok(status) => {
                if !status.success() && output.exit_code == 0 && helper_err.is_none() {
                    helper_err = Some(format!("shard {k}/{total} exited with code {}", code_of(status)));
                }
            }
            Err(e) => {
                if helper_err.is_none() {
                    helper_err = Some(format!("failed waiting for shard {k}/{total}: {e}"));
                }
            }
        }
    }
    drop(cleanup);
    if let Some(err) = helper_err {
        return Err(err);
    }
    Ok(reported(output, &slip, source, inv, case))
}

/// The output of a search with what its answers say of each claim.
fn reported(mut output: ExploreOutput, slip: &Slip, source: &Source, inv: &Invocation, case: &Case) -> ExploreOutput {
    if inv.trace.is_some() {
        return output;
    }
    let mut report = open(source, case);
    if let Some(answers) = slip.read() {
        report.searched(&answers);
        output.report = Some(Box::new(report));
    } else if let Some(why) = crate::cli::report::interrupted(output.exit_code) {
        report.searched(&unanswered(&report, why, "give the params smaller values in the `model { .. }` block, and check again"));
        output.report = Some(Box::new(report));
    }
    output
}

/// The claims that a run breaks with `values` for the params, or why nothing could be run. A `fact`
/// is one more claim, [`SUGGESTED`]. The checker of the model's own values is used again.
/// Values too large for the program run beside the claim `about` alone, if nothing else reads them.
pub(crate) fn broken_at(source: &Source, inv: &Invocation, values: &[(String, u64)], fact: Option<&Tokens>, about: Option<&str>) -> Result<Vec<String>, String> {
    let large = |(_, v): &&(String, u64)| *v > LARGE;
    let alone = about.filter(|_| values.iter().any(|v| large(&v)) && fact.is_none()).and_then(|id| source.program.invariants.iter().find(|i| i.name == *id));
    if let Some((name, v)) = values.iter().filter(large).find(|(name, _)| alone.is_none_or(|claim| shapes(&source.program, claim, name))) {
        return Err(format!("{name} = {v} is too large to run. To claim nothing of such values, write `constraint {name} < 100;` in the `model {{ .. }}` block"));
    }
    let failed = |why: String| format!("the program does not run there: {}", why.lines().next().unwrap_or_default());
    let explore = |there: &Source, model: Option<String>| -> Result<Vec<String>, String> {
        let case = Case { mode: if inv.fine { "fine" } else { "coarse" }, variants: inv.variants.clone(), model, spec: None, expected: Verdict::Pass };
        let output = Checker::new(there, case.model.as_deref(), &inv.variants).explore(inv, &case, Show::Nothing, Some(AGAIN)).map_err(failed)?;
        Ok(output.report.map_or_else(Vec::new, |report| report.broken()))
    };
    let mut own = source.program.clone();
    own.apply_model(inv.model.as_deref()).map_err(|e| failed(e.message))?;
    let same = |(name, v): &(String, u64)| own.params.iter().any(|p| p.name == *name && crate::lexer::render(&p.value) == v.to_string());
    if fact.is_none() && values.iter().all(same) {
        return explore(source, inv.model.clone());
    }
    let there = with_values(source, inv, values, fact, alone);
    explore(&there, Some(RUN.to_owned()))
}

/// Whether the program breaks the claim when these processes take the steps, at these values of the
/// params. It takes those steps and no others, and compiles nothing. False says only that this did
/// not show it.
pub(crate) fn replays(source: &Source, inv: &Invocation, values: &[(String, u64)], movers: &[String], claim: &str) -> bool {
    if values.iter().any(|(_, v)| *v > LARGE) || source.shows_its_state().is_err() {
        return false;
    }
    let there = with_values(source, inv, values, None, None);
    let checker = there.generated(Some(RUN), false, false).map(|generated| generated.checker);
    checker.and_then(|checker| crate::interpret::replayed(&checker, &inv.variants, movers, claim)).unwrap_or(false)
}

/// The name of the model that holds the values of a run which the prover named.
const RUN: &str = "the prover's run";

/// The program with these values of the params in a model called [`RUN`].
fn with_values(source: &Source, inv: &Invocation, values: &[(String, u64)], fact: Option<&Tokens>, alone: Option<&Invariant>) -> Source {
    let mut program = source.program.clone();
    if let Some(claim) = alone {
        program.invariants = vec![claim.clone()];
        program.transitions.clear();
    }
    program.invariants.extend(fact.map(|fact| Invariant { name: SUGGESTED.into(), expr: fact.clone(), when: Vec::new(), by: None, pre: crate::ast::PreScope::Declared }));
    let chosen = program.models.iter().find(|m| m.name == inv.model).cloned();
    let mut chosen = chosen.unwrap_or(ModelConfig { name: None, values: Vec::new(), constraints: Vec::new(), line: 0 });
    for (name, v) in values {
        chosen.values.retain(|(n, _)| n != name);
        chosen.values.push((name.clone(), crate::sugar::toks(&v.to_string(), chosen.line)));
    }
    chosen.name = Some(RUN.to_owned());
    program.models.push(chosen);
    beside(source, program, "run")
}

/// The source of a `program` that this command made from `source`.
fn beside(source: &Source, program: Program, what: &str) -> Source {
    let key = format!("{}-{what}", source.key);
    Source {
        file: source.file.clone(),
        display: source.display.clone(),
        text: source.text.clone(),
        stem: source.stem.clone(),
        program,
        variants: source.variants.clone(),
        crate_dir: source.home.work.join("danger").join(format!("{}-{key}", source.stem)),
        key,
        home: source.home.clone(),
        show_timings: false,
        facts: crate::facts::Facts::default(),
        lib: false,
        quiet_stderr: source.quiet_stderr,
    }
}

/// Whether the size of a run, or of what `claim` goes through in one state, may grow with the param
/// `name`.
fn shapes(program: &Program, claim: &Invariant, name: &str) -> bool {
    let reads = |tokens: &[Token]| tokens.iter().any(|t| t.is(name));
    let ranges = |tokens: &[Token]| tokens.windows(2).any(|w| (w[0].is("..") || w[0].is("..=")) && !w[1].text.starts_with(|c: char| c.is_ascii_digit()));
    let shared = |s: &crate::ast::Shared| {
        let (SharedKind::AtomicArray { len: more, .. } | SharedKind::Mutex { inner: more, .. }) = &s.kind else { return reads(&s.init) };
        reads(&s.init) || reads(more) || matches!(&s.kind, SharedKind::Mutex { len: Some(len), .. } if reads(len))
    };
    let mut stepped = false;
    for p in &program.procs {
        crate::ast::walk(&p.body, &mut |s| stepped |= crate::lexer::lex(&s.source).map_or(true, |tokens| reads(&tokens)));
        stepped |= p.mailbox.is_some() || p.index.as_ref().is_some_and(|(_, lo, hi)| reads(lo) || reads(hi));
    }
    let explored = [program.properties.len(), program.specs.len(), program.refinements.len(), program.monitors.len(), program.recoveries.len(), program.contracts.len()];
    stepped
        || explored != [0; 6]
        || ranges(&claim.expr)
        || program.shared.iter().any(shared)
        || program.auxes.iter().any(|a| reads(&a.init) || reads(&a.ty))
        || program.rust_items.iter().any(|i| reads(&i.body) || ranges(&i.body))
}

fn unanswered(report: &Report, reason: &str, next: &str) -> Answers {
    let claims = report.ids().map(|(kind, id)| answer(kind, id, Status::Unchecked, reason, next)).collect();
    Answers { claims, ..Answers::default() }
}

fn answer(kind: Kind, id: &str, status: Status, reason: &str, next: &str) -> Claim {
    Claim { kind, id: id.to_owned(), line: None, status, reason: reason.to_owned(), cause: None, next: next.to_owned(), accepted: None }
}

/// A short search, then the proof, then with `on` the rest of the search if it could still settle
/// something.
pub(crate) fn with_proof(
    checker: &Checker<'_>, inv: &Invocation, case: &Case, show: Show, on: bool,
    prove: impl FnOnce() -> Result<Vec<Claim>, String>,
) -> Result<ExploreOutput, String> {
    let quiet = if show == Show::Everything { Show::Nothing } else { show };
    let most = bound(inv);
    let first = most.map_or(FIRST, |most| most.min(FIRST));
    let mut early = checker.explore(inv, case, quiet, Some(first))?;
    let say = |output: &ExploreOutput| {
        if show == Show::Everything {
            eprint!("{}", output.stderr);
            relay_text(&output.stdout);
        }
    };
    let searched = early.report.as_ref().map(|r| (r.overall(), r.stopped_at_bound()));
    let Some((overall, cut)) = searched else {
        say(&early);
        return Ok(early);
    };
    if overall == crate::claims::Overall::Broken {
        say(&early);
        return Ok(early);
    }
    let look = || beyond(checker.source, inv, case).map(|reached| reached.claims).unwrap_or_default();
    let saved = on && crate::formal::control::searched(&inv.file, &inv.variants);
    let report = early.report.as_mut().expect("the search answered");
    let mut further = if saved { look() } else { Vec::new() };
    report.proved(&further);
    let proofs = if further.is_empty() || report.could_reach_further() { prove()? } else { Vec::new() };
    report.proved(&proofs);
    if on && !saved && report.could_reach_further() {
        further = look();
        report.proved(&further);
    }
    let enough = !on || !cut || most.is_some_and(|most| most <= first) || report.needs_no_search();
    if enough {
        say(&early);
        return Ok(early);
    }
    let mut rest = checker.explore(inv, case, show, Some(most.unwrap_or(REST)))?;
    if let Some(report) = &mut rest.report {
        report.proved(&proofs);
        report.proved(&further);
    }
    Ok(rest)
}

/// The bound of the search that covers every number of turns of a loop.
const TURNS: usize = 4_000_000;

/// Whether what holds of a copy whose loops may go round for ever holds of the program too.
pub(crate) fn lasting(kind: Kind) -> bool {
    matches!(kind, Kind::Invariant | Kind::Transition | Kind::Panic | Kind::Deadlock | Kind::Leak)
}

/// What a search of a copy whose loops may stop at any turn found out.
pub(crate) struct Reached {
    /// Each claim that holds, with the reason.
    pub(crate) claims: Vec<Claim>,
    /// The params that it covers every value of.
    pub(crate) free: Vec<String>,
}

/// The claims that hold for every value of the params that only say how often a loop turns, from one
/// search of a copy whose loops may stop at any turn. Nothing if the search does not end, or if no param
/// is one of those.
pub(crate) fn beyond(source: &Source, inv: &Invocation, case: &Case) -> Option<Reached> {
    if inv.trace.is_some() || case.spec.is_some() {
        return None;
    }
    let copy = crate::endless::endless(&source.program)?;
    if crate::formal::reads_weakly(&source.program) {
        return None;
    }
    let there = beside(source, copy.program, "endless");
    let limit = bound(inv).map_or(TURNS, |most| most.min(TURNS));
    let output = Checker::new(&there, case.model.as_deref(), &inv.variants).explore(inv, case, Show::Nothing, Some(limit)).ok()?;
    let report = output.report.filter(|report| !report.stopped_at_bound())?;
    let every = source.program.params.iter().all(|p| copy.free.contains(&p.name));
    let scope = if every { Scope::Every } else { Scope::Limited };
    let states = report.states().unwrap_or_default();
    let reason = format!("it holds in each of the {states} states of a copy whose loops may stop at any turn{}{}", crate::formal::claims::FOR, copy.free.join(", "));
    let held = report.exhausted().filter(|(kind, _)| lasting(*kind));
    let claims = held.map(|(kind, id)| answer(kind, id, Status::Checked { scope }, &reason, "")).collect();
    Some(Reached { claims, free: copy.free })
}

fn relay_text(text: &str) {
    relay(text.as_bytes());
}

/// What separates two failures in what the MIR explorer prints.
const NEXT_FAILURE: &str = "\nANOTHER FAILURE\n";

/// Reads an answer for every claim from what the MIR explorer prints.
///
/// It gives each failure it finds a report of its own, and otherwise speaks of all claims at once.
/// `source` is absent for a Rust or Rattle program, which makes only the built-in claims.
pub(crate) fn mir(output: &mut ExploreOutput, inv: &Invocation, source: Option<(&Source, &Case)>) {
    let read = Outcome::read(output);
    if read.only_replayed(inv, output) {
        return;
    }
    if read.status == "error" && crate::cli::report::interrupted(output.exit_code).is_none() {
        return;
    }
    let file = inv.file.display().to_string();
    let mut report = source.map_or_else(|| Report::built_in(&file), |(source, case)| open(source, case));
    let constrained = source.is_some_and(|(source, case)| {
        source.program.models.iter().any(|m| m.name == case.model && !m.constraints.is_empty())
    });
    let scope = if constrained { Scope::Constrained } else { Scope::Model };
    let safety_only = inv.passthrough.iter().any(|a| a == "--no-liveness");
    let mut answers = match read.status {
        "pass" => {
            let claims = report.ids().map(|(kind, id)| match kind {
                Kind::LeadsTo if safety_only => {
                    answer(kind, id, Status::Unchecked, "--no-liveness left it out", "check again without --no-liveness")
                }
                Kind::LeadsTo => answer(kind, id, Status::Checked { scope }, "no fair run the MIR explorer found breaks it, and it does not say whether the left side was ever reached", ""),
                _ => answer(kind, id, Status::Checked { scope }, "it holds in every state the MIR explorer reached", ""),
            });
            Answers { claims: claims.collect(), ..Answers::default() }
        }
        "fail" => {
            let kind = |part: &str| match &crate::verdict_of(part) {
                Some(Verdict::Violates(names)) => report.ids().find(|(_, id)| names.iter().any(|n| n == id)).map(|(kind, id)| (kind, id.to_owned())),
                Some(Verdict::Assertion) => Some((Kind::Panic, Kind::Panic.slug().to_owned())),
                Some(Verdict::Overflow) => Some((Kind::Overflow, Kind::Overflow.slug().to_owned())),
                Some(Verdict::Deadlock) => Some((Kind::Deadlock, Kind::Deadlock.slug().to_owned())),
                Some(Verdict::Leak | Verdict::Barrier) => Some((Kind::Leak, Kind::Leak.slug().to_owned())),
                _ => None,
            };
            let mut broken: Vec<(Kind, String, &str)> = Vec::new();
            let mut unnamed = false;
            for part in output.stdout.split(NEXT_FAILURE) {
                match kind(part) {
                    Some((_, id)) if broken.iter().any(|(_, known, _)| *known == id) => {}
                    Some((kind, id)) => broken.push((kind, id, part)),
                    None => unnamed = true,
                }
            }
            let names = broken.iter().map(|(_, id, _)| format!("`{id}`")).collect::<Vec<_>>().join(" and ");
            let names = if names.is_empty() { "a claim it does not name".to_owned() } else { names };
            let why = format!("no run that the search made breaks it, but a program that breaks {names} does not pass");
            let mut answers = unanswered(&report, &why, &format!("fix {names}, then check again"));
            for (kind, id, part) in broken {
                answers.claims.retain(|c| c.id != id);
                answers.claims.push(answer(kind, &id, Status::Broken { trace: Some(part.to_owned()) }, "a run breaks it", ""));
            }
            if unnamed {
                report.failed_without_a_name("the MIR explorer found a failing run, and its output does not name the claim it breaks");
            }
            answers
        }
        "refused" => {
            let why = output.stdout.lines().skip_while(|l| !l.starts_with("RESULT: ")).nth(1).map_or("", str::trim).to_owned();
            let next = output.stdout.lines().rev().find_map(|l| l.trim().strip_prefix(crate::relaxed::NEXT)).unwrap_or_default();
            Answers { refused: Some(why.clone()), ..unanswered(&report, &why, next.trim_end_matches('.')) }
        }
        _ => {
            let why = crate::cli::report::interrupted(output.exit_code).unwrap_or("the MIR explorer stopped before it saw every state");
            let next = match read.retry_limit {
                Some(limit) => format!("check again with --max-states {limit}"),
                None => "check again without the option that bounds the search".to_owned(),
            };
            unanswered(&report, why, &next)
        }
    };
    answers.states = read.states.map(|n| n as u64);
    report.searched(&answers);
    output.report = Some(Box::new(report));
}

#[cfg(test)]
#[cfg(unix)]
mod race {
    use super::*;

    fn shell(text: &str) -> Command {
        let mut command = Command::new("sh");
        command.args(["-c", text]);
        command
    }

    fn built(seconds: u32) -> Result<PathBuf, String> {
        let status = crate::quick::output(&mut shell(&format!("exec sleep {seconds}"))).map_err(|e| e.to_string())?.status;
        status.success().then(|| PathBuf::from("faster")).ok_or("it failed".to_string())
    }

    #[test]
    fn a_search_that_is_soon_over_builds_nothing() {
        let first = super::race(shell("echo done; exit 3"), Duration::from_secs(60), || unreachable!()).unwrap();
        assert!(matches!(first, First::Ended(output) if output.exit_code == 3 && output.stdout == "done\n"));
    }

    #[test]
    fn a_search_that_is_over_first_stops_the_build() {
        let started = Instant::now();
        let first = super::race(shell("sleep 0.3; echo done"), Duration::from_millis(20), || built(60)).unwrap();
        assert!(matches!(first, First::Ended(output) if output.stdout == "done\n"));
        assert!(started.elapsed() < Duration::from_secs(30));
    }

    #[test]
    fn a_build_that_is_done_first_stops_the_search() {
        let started = Instant::now();
        let first = super::race(shell("exec sleep 60"), Duration::from_millis(20), || built(0)).unwrap();
        assert!(matches!(first, First::Built(Ok(faster)) if faster == Path::new("faster")));
        assert!(started.elapsed() < Duration::from_secs(30));
    }

    #[test]
    fn a_build_that_fails_says_why() {
        let first = super::race(shell("exec sleep 60"), Duration::from_millis(20), || Err("no compiler".to_string())).unwrap();
        assert!(matches!(first, First::Built(Err(why)) if why == "no compiler"));
    }
}
