//! Closed-world plan modules. Check all gates and their negative controls
//! before accepting additional concrete bindings or external schedules.
pub(crate) mod arithmetic;
mod dag;
mod emit;
mod parse;
mod prove;
mod replay;
mod runtime;
mod symbolic;

use crate::cli::quoted as q;
use arithmetic::Env;
use dag::{Dag, Dispatch};
use parse::{Module, Parser};
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::ExitCode;

pub(crate) const HELP: &str = "Check a closed executor and print its concrete effect DAGs as JSON.

Usage: danger plan FILE.dg [--json] [--prove] [--all-n] [--bind VALUE ARGS] [--trace VALUE FILE [--statement ID]] [--shared FILE]
       danger plan FILE.dg --emit-runtime
       danger plan FILE.dg --emit-runtime --emit obj|staticlib -o OUT [--target ARCH]
       danger plan FILE.dg --emit-tests cpp|rust

Each gate checks exact work by resource, critical depth and utilization.
--prove proves work, critical depth, edge validity, paired dependencies, and
width equality symbolically for all parameter values via Z3 without
materializing any DAG.
--bind adds a run of a gated value with comma-separated decimal arguments.
--trace checks rounds for static plans or asynchronous listing statements.
--statement ID requires exactly this listing statement with --trace.
--shared replays the interleaved statements of FILE together against the
executor's `share lane`: each against its plan, all within the shared lanes.
--all-n requires structural proofs (automatic for listing plans).
--emit-runtime prints standalone Rust with a C ABI for listing executors.
--emit obj|staticlib with -o OUT compiles that runtime into a freestanding
object or archive for Linux (--target x86_64 or aarch64, which carries BTI
and PAC), with OUT.h; the host gives it danger_plan_alloc and danger_plan_free.
--emit-tests cpp|rust prints a test of each `policy` the runtime exports: its
value from the model at every input (a covering set past 12 flags), for C++ or
for `rustc --test` with the runtime's source.
See docs/plans.md for event and runtime formats.";

fn inventory(root: &Path) -> Result<BTreeSet<String>, String> {
    let mut paths = BTreeSet::new();
    let mut dirs = vec![root.to_owned()];
    while let Some(dir) = dirs.pop() {
        for entry in fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let entry = entry.map_err(|e| e.to_string())?;
            let kind = entry.file_type().map_err(|e| e.to_string())?;
            let path = entry.path();
            if kind.is_dir() {
                dirs.push(path);
            } else if !kind.is_file() {
                return Err(format!("not a regular file: {}", path.display()));
            } else if path.extension().is_some_and(|s| s == "dg") {
                let name = path
                    .strip_prefix(root)
                    .unwrap()
                    .to_str()
                    .ok_or("non UTF-8 path")?;
                paths.insert(name.replace(std::path::MAIN_SEPARATOR, "/"));
            }
        }
    }
    Ok(paths)
}

/// What an executor's `share lane` says of the lanes it shares with a model's semaphore.
pub(crate) struct Lanes {
    pub executor: String,
    pub semaphore: Option<String>,
    pub capacity: u64,
    pub pool: u64,
    /// Each held plan value: its name, its lane limit and its blocked threads.
    pub held: Vec<(String, u64, u64)>,
    /// Each `user`: its name, its lanes and its blocked threads.
    pub users: Vec<(String, u64, u64)>,
}

/// The shared lanes of the executor `file`, which must have a `share lane`.
pub(crate) fn lanes(file: &Path) -> Result<Lanes, String> {
    let m = Module::load(file)?;
    let share = m.share.ok_or_else(|| format!("{}: the executor has no `share lane`", file.display()))?;
    let held = m
        .values
        .iter()
        .filter_map(|(key, (plan, _))| m.plans[plan].listing.as_ref().and_then(|l| l.hold).map(|h| (key.clone(), h.limit, h.blocked)))
        .collect();
    let users = m.users.iter().map(|(n, u)| (n.clone(), u.lanes, u.blocked)).collect();
    Ok(Lanes { executor: m.executor.clone(), semaphore: m.semaphore.clone(), capacity: share.capacity, pool: share.pool, held, users })
}

fn read(path: &Path) -> Result<String, String> {
    fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

impl Module {
    fn load(file: &Path) -> Result<Self, String> {
        let root = file
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let name = file
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("expected executor.dg")?;
        let mut files = inventory(root)?;
        if !files.remove(name) {
            return Err("expected a regular .dg executor file".into());
        }
        let mut m = Self::default();
        let parse = |m: &mut Self, path: &Path, root| {
            let source = read(path)?;
            crate::lexer::lex(&source)
                .and_then(|tokens| Parser::new(&tokens).module(m, root))
                .map_err(|e| format!("{}: {e}", path.display()))
        };
        parse(&mut m, file, true)?;
        if let Some(p) = files.difference(&m.files).next() {
            return Err(format!("unreferenced .dg file `{p}`"));
        }
        if let Some(p) = m.files.difference(&files).next() {
            return Err(format!("missing or non-local include `{p}`"));
        }
        for path in files {
            parse(&mut m, &root.join(path), false)?;
        }
        m.validate()?;
        Ok(m)
    }

    fn validate(&self) -> Result<(), String> {
        if self.executor.is_empty() || self.values.is_empty() {
            return Err("expected executor with plan values".into());
        }
        if !self.values.keys().eq(self.gates.keys()) {
            return Err("every plan value needs exactly one gate; no unknown gates".into());
        }
        let mut covered = BTreeSet::new();
        let mut planted = BTreeSet::new();
        for (key, (plan, _)) in &self.values {
            if !self.plans.contains_key(plan) {
                return Err(format!("unknown plan `{plan}`"));
            }
            let gate = &self.gates[key];
            let claim = self
                .claims
                .get(gate)
                .ok_or_else(|| format!("unknown claim `{gate}`"))?;
            if &claim.plan != plan {
                return Err(format!("{gate} is not over {plan}"));
            }
            covered.insert(plan);
        }
        for (key, claim) in &self.serial {
            if self.gates.get(key) != Some(claim) {
                return Err(format!("serial plant must target the gate for `{key}`"));
            }
            if self.claims[claim].accept.is_some() {
                return Err(format!(
                    "claim `{claim}` accepted its uniform gap: the constant width 1 clause is violated by no serial run, so drop the `expect [serial]` row for `{key}`"
                ));
            }
            planted.insert(claim);
        }
        for plan in self.plans.keys() {
            if !covered.contains(plan) {
                return Err(format!("ungated plan `{plan}`"));
            }
        }
        for claim in self.claims.keys() {
            if !planted.contains(claim) {
                if self.claims[claim].accept.is_some() {
                    continue;
                }
                if self.claims[claim].width.eval(&Env::new()).is_ok_and(|w| w == 1) {
                    return Err(format!(
                        "claim `{claim}` needs a gate and serial plant; a constant width 1 clause is violated by no serial run, so write `accept uniform: \"REASON\";` instead"
                    ));
                }
                return Err(format!("claim `{claim}` needs a gate and serial plant"));
            }
        }
        for (name, claim) in &self.claims {
            if claim.accept.is_none() {
                continue;
            }
            if self.plans[&claim.plan].listing.is_some() {
                return Err(format!(
                    "claim `{name}` is over a listing: `accept uniform` is for static serial routes, and its gate keeps the firing plant"
                ));
            }
            match claim.width.eval(&Env::new()) {
                Ok(0) => return Err(format!("claim `{name}`: accept width must be positive")),
                Ok(1) => {}
                Ok(w) => return Err(format!(
                    "claim `{name}`: a width {w} clause carries a firing serial plant (`expect [serial]`), so it cannot accept a uniform gap"
                )),
                _ => return Err(format!(
                    "claim `{name}`: `accept uniform` needs the constant width 1; the clause's width `{}` comes from the plan's parameters, so it keeps the firing plant",
                    claim.width.text()
                )),
            }
        }
        let Some(share) = self.share else {
            if let Some(user) = self.users.keys().next() {
                return Err(format!("user `{user}` holds lanes, but the executor has no `share lane`"));
            }
            return Ok(());
        };
        for (key, (plan, _)) in &self.values {
            if let Some(h) = self.plans[plan].listing.as_ref().and_then(|l| l.hold) {
                if h.capacity != share.capacity || h.pool != share.pool {
                    return Err(format!(
                        "`{key}` holds lanes with capacity({}) pool({}), but the executor shares capacity({}) pool({})",
                        h.capacity, h.pool, share.capacity, share.pool
                    ));
                }
            }
        }
        for (name, user) in &self.users {
            if self.values.contains_key(name) {
                return Err(format!("user `{name}` has the name of a plan value"));
            }
            if user.lanes == 0 || user.lanes > share.capacity {
                return Err(format!("user `{name}` needs 0 < lane <= capacity({})", share.capacity));
            }
        }
        Ok(())
    }

    /// Every statement and user takes its lanes from the one shared set, so at most `capacity`
    /// are held at once however many statements run, and each blocks at most the largest
    /// `blocked` of the pool's threads.
    fn share(&self, trace: Option<String>, broken: Vec<String>) -> Option<(String, bool)> {
        let share = self.share?;
        let mut holders = Vec::new();
        let mut blocked = 0u64;
        for (key, (plan, _)) in &self.values {
            if let Some(h) = self.plans[plan].listing.as_ref().and_then(|l| l.hold) {
                holders.push(format!(r#"{{"name":{},"kind":"plan","lanes":{},"blocked":{}}}"#, q(key), h.limit, h.blocked));
                blocked = blocked.max(h.blocked);
            }
        }
        for (name, user) in &self.users {
            holders.push(format!(r#"{{"name":{},"kind":"user","lanes":{},"blocked":{}}}"#, q(name), user.lanes, user.blocked));
            blocked = blocked.max(user.blocked);
        }
        let demand = u128::from(share.capacity) * u128::from(blocked);
        let mut failures = Vec::new();
        if demand > u128::from(share.pool) {
            failures.push(format!(
                "share.lane.pool: {} shared lanes * {blocked} blocked = {demand} exceeds pool {}",
                share.capacity, share.pool
            ));
        }
        failures.extend(broken);
        let ok = failures.is_empty();
        Some((
            format!(
                r#","share":{{"resource":"lane","capacity":{},"pool":{},"semaphore":{},"holders":[{}],"demand":{demand},"trace":{},"failures":[{}]}}"#,
                share.capacity,
                share.pool,
                self.semaphore.as_deref().map_or("null".into(), q),
                holders.join(","),
                trace.unwrap_or_else(|| "null".into()),
                strings(failures.iter())
            ),
            ok,
        ))
    }

    /// Each value's plan arguments by the names of its plan's parameters.
    fn arguments(&self) -> std::collections::BTreeMap<String, arithmetic::Env> {
        let mut out = std::collections::BTreeMap::new();
        for (value, (plan, given)) in &self.values {
            let names = &self.plans[plan].params;
            out.insert(value.clone(), names.iter().zip(given).map(|((n, _), v)| (n.clone(), *v)).collect());
        }
        out
    }

    fn holders(&self) -> Result<std::collections::BTreeMap<String, replay::Holder>, String> {
        let mut out = std::collections::BTreeMap::new();
        for (key, (plan, args)) in &self.values {
            let definition = &self.plans[plan];
            if let Some(l) = definition.listing.as_ref().filter(|l| l.hold.is_some()) {
                let width = definition.bind(args)?.width;
                let blocked = l.hold.map_or(0, |h| h.blocked);
                out.insert(key.clone(), replay::Holder::Plan(l.clone(), width, blocked));
            }
        }
        for (name, user) in &self.users {
            out.insert(name.clone(), replay::Holder::User(user.lanes, user.blocked));
        }
        Ok(out)
    }

    fn check(
        &self,
        key: &str,
        args: &[u64],
        plant: bool,
        trace: Option<&replay::TraceBlock<'_>>,
        all_n: bool,
    ) -> Result<(String, bool), String> {
        let plan = &self.values[key].0;
        let gate = &self.gates[key];
        let claim = &self.claims[gate];
        let definition = &self.plans[plan];
        let machine;
        let mut dag = definition.bind(args)?;
        let mut extra = String::new();
        let mut witness = None;
        if all_n || definition.listing.is_some() {
            symbolic::prove(definition, claim).map_err(|e| format!("{gate}.all_n: {e}"))?;
        }
        let node_json = if let Some(spec) = &definition.listing {
            (machine, extra, witness) = replay::expand(spec, &mut dag, trace, plant)?;
            replay::graph(&machine, &mut dag)
        } else {
            nodes(&dag)
        };
        if all_n || definition.listing.is_some() {
            extra.push_str("\"all_n\":true,");
        }
        if !dag.work.keys().eq(claim.work.keys()) {
            return Err(format!(
                "{gate}: exact work required for precisely {:?}",
                dag.work.keys()
            ));
        }
        let mut failures = Vec::new();
        for (child, parent) in &claim.paired {
            let effects = &self.plans[plan].effects;
            let Some(family) = effects.iter().find(|f| &f.name == child) else {
                return Err(format!("unknown family `{child}`"));
            };
            if child == parent || !effects.iter().any(|f| &f.name == parent) {
                return Err(format!("invalid parent `{parent}` for `{child}`"));
            }
            // Compare the dependency relation, not just this sample's edge count:
            // a barrier and a zip look identical when there is only one item.
            if !matches!(&family.after[..], [(name, parse::Selection::Same)] if name == parent) {
                failures.push(format!("{gate}.paired: expected {child} after {parent}[i]"));
            }
        }
        let mut expected = Env::new();
        for (r, e) in &claim.work {
            let n = e.eval(&dag.env)?;
            expected.insert(r.clone(), n);
            if dag.work[r] != n {
                failures.push(format!("{gate}.work[{r}]: {} != {n}", dag.work[r]));
            }
        }
        let depth = dag.depth(None);
        let bound = claim.depth.eval(&dag.env)?;
        if depth > bound {
            failures.push(format!("{gate}.depth: {depth} > {bound}"));
        }
        let mut resource_depth = Env::new();
        let mut bounds = Env::new();
        for (r, e) in &claim.resource_depth {
            if !dag.work.contains_key(r) {
                return Err(format!("unknown depth resource `{r}`"));
            }
            let d = dag.depth(Some(r));
            let max = e.eval(&dag.env)?;
            if d > max {
                failures.push(format!("{gate}.depth[{r}]: {d} > {max}"));
            }
            resource_depth.insert(r.clone(), d);
            bounds.insert(r.clone(), max);
        }
        let required = claim.width.eval(&dag.env)?;
        if required == 0 {
            return Err("claim width must be positive".into());
        }
        if dag.width != required {
            failures.push(format!("{gate}.width: {} != {required}", dag.width));
        }
        let mut rounds = vec![];
        if definition.listing.is_none() {
            let run = dag.dispatch(
                trace.map_or(Dispatch::Greedy, |b| Dispatch::Trace(b.body)),
                required,
            )?;
            if let Some(reason) = run.violation {
                failures.push(format!("{gate}.active: {reason}"));
            }
            rounds = run.rounds;
            if plant {
                witness = dag.dispatch(Dispatch::Serial, required)?.violation;
            }
        }
        if plant && witness.is_none() {
            failures.push(format!("serial plant survived {gate}.active"));
        }
        let serial = witness.map_or("null".into(), |s| q(&format!("{gate}.active: {s}")));
        let ok = failures.is_empty();
        let report = format!(
            r#"{{{extra}"value":{},"plan":{},"claim":{},"parameters":{},"width":{},"required_width":{required},"work":{},"expected_work":{},"depth":{depth},"depth_limit":{bound},"resource_depth":{},"resource_limits":{},"nodes":[{node_json}],"trace":{},"rounds":{rounds:?},"serial_violation":{serial},"failures":[{}]}}"#,
            q(key),
            q(plan),
            q(gate),
            object(&dag.env),
            dag.width,
            object(&dag.work),
            object(&expected),
            object(&resource_depth),
            object(&bounds),
            trace.is_some(),
            strings(failures.iter())
        );
        Ok((report, ok))
    }
}

fn strings<'a>(items: impl Iterator<Item = &'a String>) -> String {
    items.map(|s| q(s)).collect::<Vec<_>>().join(",")
}
fn object(map: &Env) -> String {
    format!(
        "{{{}}}",
        map.iter()
            .map(|(k, v)| format!("{}:{v}", q(k)))
            .collect::<Vec<_>>()
            .join(",")
    )
}
fn nodes(dag: &Dag) -> String {
    let mut out = String::new();
    for (id, n) in dag.nodes.iter().enumerate() {
        if id != 0 {
            out.push(',');
        }
        write!(
            out,
            r#"{{"id":{id},"family":{},"index":{},"resource":{},"after":{:?}}}"#,
            q(n.family),
            n.index,
            q(n.resource),
            n.after
        )
        .unwrap();
    }
    out
}

/// `--emit-runtime --emit obj|staticlib`: the runtime as a freestanding object ([`crate::cabi`]).
fn native_runtime(m: &Module, file: &str, kind: crate::cabi::Emit, output: &Path, target: Option<crate::backend::Target>, verbose: bool) -> Result<ExitCode, String> {
    use crate::backend::Target;
    let source = emit::runtime_source(m)?;
    let home = crate::home::Home::find()?;
    let target = target.unwrap_or(match std::env::consts::ARCH {
        "x86_64" => Target::X86_64,
        "riscv64" => Target::Riscv64,
        _ => Target::Aarch64,
    });
    let digest = crate::cli::toolchain::sha256_bytes(source.as_bytes());
    let native = crate::cabi::Native {
        display: file,
        target,
        variants: &[],
        release: false,
        refuse_panics: false,
        target_cpu: None,
        work: home.work.join("danger-build/plan-runtime").join(format!("{}-{}-{}", &digest[..16], target.name(), std::process::id())),
        shared: home.shared(),
        verbose,
    };
    let stamp = format!("Danger {} ; runtime source sha256 {digest}", env!("CARGO_PKG_VERSION"));
    crate::cabi::plan_runtime(&native, &source, kind, output, &stamp)?;
    println!("{}", output.display());
    Ok(ExitCode::SUCCESS)
}

pub(crate) fn run(options: &[OsString]) -> Result<ExitCode, String> {
    let mut args = options
        .iter()
        .map(|s| s.to_str().ok_or("expected UTF-8"))
        .collect::<Result<Vec<_>, _>>()?
        .into_iter();
    let file = args.next().ok_or(HELP)?;
    let mut bind = None;
    let mut trace = None;
    let mut statement = None;
    let mut emit = false;
    let mut native: Option<crate::cabi::Emit> = None;
    let mut output: Option<std::path::PathBuf> = None;
    let mut target: Option<crate::backend::Target> = None;
    let mut verbose = false;
    let mut emit_tests: Option<&str> = None;
    let mut all_n = false;
    let mut prove = false;
    let mut shared = None;
    while let Some(flag) = args.next() {
        match flag {
            "--json" => (),
            "--prove" if !prove => prove = true,
            "--all-n" if !all_n => all_n = true,
            "--statement" if statement.is_none() => statement = Some(args.next().ok_or(HELP)?),
            "--emit-runtime" if !emit => emit = true,
            "--emit-tests" if emit_tests.is_none() => emit_tests = Some(args.next().ok_or(HELP)?),
            "--emit" if native.is_none() => native = Some(crate::cabi::Emit::parse(args.next().ok_or(HELP)?)?),
            "-o" | "--output" if output.is_none() => output = Some(args.next().ok_or(HELP)?.into()),
            "--target" if target.is_none() => target = Some(crate::backend::Target::parse(args.next().ok_or(HELP)?)?),
            "--verbose" | "-v" => verbose = true,
            "--shared" if shared.is_none() => {
                let path = args.next().ok_or(HELP)?;
                shared = Some((path, read(Path::new(path))?));
            }
            "--bind" if bind.is_none() => {
                let key = args.next().ok_or(HELP)?;
                let values = args
                    .next()
                    .ok_or(HELP)?
                    .split(',')
                    .map(str::parse::<u64>)
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(|_| "expected comma-separated u64 arguments")?;
                bind = Some((key, values));
            }
            "--trace" if trace.is_none() => {
                let value = args.next().ok_or(HELP)?;
                let trace_path = args.next().ok_or(HELP)?;
                trace = Some((value, trace_path, read(Path::new(trace_path))?));
            }
            _ => return Err(HELP.into()),
        }
    }
    if (native.is_some() || output.is_some() || target.is_some()) && !(emit && native.is_some() && output.is_some()) {
        return Err("--emit, -o and --target go together with --emit-runtime: danger plan FILE.dg --emit-runtime --emit obj|staticlib -o OUT".into());
    }
    let m = Module::load(Path::new(file))?;
    if let Some(lang) = emit_tests {
        if emit || prove || bind.is_some() || trace.is_some() || shared.is_some() {
            return Err("--emit-tests goes alone: danger plan FILE.dg --emit-tests cpp|rust".into());
        }
        return emit::tests(&m, lang);
    }
    let proof_state = if prove {
        Some(prove::prove_module(&m)?)
    } else {
        None
    };
    let proof_broken = proof_state.as_ref().is_some_and(|(_, _, b)| *b);
    let mut reports = Vec::new();
    let mut pass = true;
    if statement.is_some() && trace.is_none() || emit && (trace.is_some() || bind.is_some() || shared.is_some()) {
        return Err(HELP.into());
    }
    let mut check = |key: &str, args: &[u64], plant, trace: Option<&replay::TraceBlock<'_>>| {
        if !m.values.contains_key(key) {
            return Err(format!("unknown plan value `{key}`"));
        }
        match m.check(key, args, plant, trace, all_n) {
            Ok((report, ok)) => {
                reports.push(report);
                pass &= ok;
            }
            Err(_) if proof_broken && trace.is_none() => pass = false,
            Err(e) => return Err(format!("{key}: {e}")),
        }
        Ok::<_, String>(())
    };
    for (key, (_, args)) in &m.values {
        check(key, args, m.serial.contains_key(key), None)?;
    }
    if let Some((key, trace_path, text)) = trace {
        let (plan, defaults) = m.values.get(key).ok_or("unknown trace value")?;
        let values = match &bind {
            Some((name, _)) if *name != key => {
                return Err("bind and trace must name the same value".into())
            }
            Some((_, v)) => v,
            None => defaults,
        };
        if m.plans[plan].listing.is_some() {
            for block in replay::statements(key, trace_path, &text, statement)? {
                check(key, values, false, Some(&block))?;
            }
        } else {
            if statement.is_some() {
                return Err("expected listing plan".into());
            }
            let block = replay::TraceBlock {
                file: trace_path,
                sid: "",
                body: &text,
                start_line: 1,
            };
            check(key, values, false, Some(&block))?;
        }
    } else if let Some((key, values)) = bind {
        check(key, &values, false, None)?;
    }
    let shared_trace = match &shared {
        Some((path, text)) => {
            let share = m.share.ok_or("--shared needs a `share lane` in the executor")?;
            Some(replay::shared(&m.holders()?, share.capacity, &m.ensures, &m.arguments(), path, text)?)
        }
        None => None,
    };
    let (shared_trace, broken) = shared_trace.map_or((None, Vec::new()), |(t, b)| (Some(t), b));
    let (share_json, share_ok) = m.share(shared_trace, broken).unwrap_or_default();
    let share_ok = share_ok || share_json.is_empty();
    pass &= share_ok;
    if emit {
        if !pass {
            return Err("cannot emit failing executor".into());
        }
        if let (Some(kind), Some(output)) = (native, output) {
            return native_runtime(&m, file, kind, &output, target, verbose);
        }
        return emit::runtime(&m);
    }
    let (proofs_json, exit_code) = if let Some((entries, all_proved, any_broken)) = proof_state {
        let field = format!(r#","proofs":[{}]"#, entries.join(","));
        pass &= all_proved;
        let code = if !share_ok || !runs_ok(&reports, &pass) || any_broken {
            1
        } else if !all_proved {
            2
        } else {
            0
        };
        (field, code)
    } else {
        (String::new(), u8::from(!pass))
    };
    println!(
        r#"{{"schema":"danger.plan.v1","executor":{},"root":{},"includes":[{}],"runs":[{}]{share_json}{proofs_json},"pass":{pass}}}"#,
        q(&m.executor),
        q(file),
        strings(m.files.iter()),
        reports.join(",")
    );
    Ok(ExitCode::from(exit_code))
}

fn runs_ok(reports: &[String], pass: &bool) -> bool {
    *pass || reports.iter().all(|r| r.contains(r#""failures":[]"#))
}
