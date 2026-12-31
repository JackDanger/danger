//! `danger digest FILE.dg`: a digest of what a program says, not of how it is written.
//!
//! The semantic digest is the SHA-256 of the file's tokens, one per line with its kind, after the
//! items its `use` lines take from other files are put in. Comments, blank lines, indentation and
//! line breaks change no token, so they change no digest: a pin can record both digests, key its
//! gate results by the semantic one, and keep them when only the comments of the pinned file move.

use std::path::Path;
use std::process::ExitCode;

use crate::lexer::{Kind, Token};

/// The canonical text of `tokens` that the semantic digest hashes.
fn canonical(tokens: &[Token]) -> String {
    let mut out = String::with_capacity(tokens.len() * 6);
    for t in tokens {
        out.push(match t.kind {
            Kind::Ident => 'i',
            Kind::Literal => 'l',
            Kind::Lifetime => 't',
            Kind::Punct => 'p',
        });
        out.push_str(&t.text);
        out.push('\n');
    }
    out
}

/// The semantic digest of `text`, read as the file `file`.
pub fn semantic(text: &str, file: &Path) -> Result<String, String> {
    let tokens = crate::lexer::lex(text).map_err(|e| format!("{}:{}: {}", file.display(), e.line, e.message))?;
    let tokens = crate::imports::resolve(tokens, file).map_err(|e| format!("{}:{}: {}", file.display(), e.line, e.message))?;
    Ok(crate::cli::toolchain::sha256_bytes(canonical(&tokens).as_bytes()))
}

pub(crate) fn semantic_file(path: &Path) -> Option<String> {
    if path.extension().and_then(|e| e.to_str()) != Some("dg") {
        return None;
    }
    let text = std::fs::read_to_string(path).ok()?;
    semantic(&text, path).ok()
}

/// What a run is, besides its file: the options that pick what it judges, and the rest of its options.
#[derive(Clone)]
pub(crate) struct Request {
    pub spec: Option<String>,
    pub model: Option<String>,
    /// Sorted, without repeats.
    pub variants: Vec<String>,
    pub prove: bool,
    pub run: Vec<String>,
    /// The functions a search called, from `danger check --record-calls`.
    pub called: Option<std::collections::BTreeSet<String>>,
    /// Fold what the model fixes before slicing a check (see the fold in `slice.rs`).
    pub fold: bool,
    /// The SHA-256 of the binary whose answer the digest keys, when it is not this one's
    /// (`danger digest --carry SIDECAR --from OLD.dg` keys the recorded binary's answer).
    pub binary: Option<String>,
}

pub(crate) type Slices = (Option<String>, String, Vec<(crate::slice::Slice, String)>);

/// The slice of each claim in `wanted` (each claim and `@run` when `None`) of `text`, read as the
/// file `path`, with its digest; and the spec the run judges and the binary's SHA-256.
fn exe_sha256() -> Result<String, String> {
    static HASH: std::sync::OnceLock<Result<String, String>> = std::sync::OnceLock::new();
    HASH.get_or_init(|| std::env::current_exe().map_err(|e| e.to_string()).and_then(|exe| crate::cli::toolchain::sha256_file(&exe))).clone()
}

pub(crate) fn slices(text: &str, path: &Path, request: &Request, wanted: Option<&[String]>) -> Result<Slices, String> {
    let f = path.display().to_string();
    let Request { spec, model, variants, prove, run, called, fold, binary } = request;
    let (spec, model, prove) = (spec.clone(), model.clone(), *prove);
    let at = |e: crate::diag::Error| format!("{f}:{}: {}", e.line, e.message);
    let resolved = crate::imports::resolve(crate::lexer::lex(text).map_err(at)?, path).map_err(at)?;
    let program = crate::parser::parse(resolved.clone()).map_err(at)?;
    crate::deprecations::record(&f, &program.deprecations);
    if let Some(s) = &spec {
        if !program.specs.iter().any(|p| p.name == *s) {
            return Err(format!("{f}: no `spec {s}`"));
        }
    }
    if let Some(v) = variants.iter().find(|v| !program.variants.iter().any(|d| d.name == **v)) {
        return Err(format!("{f} has no `variant {v};`"));
    }
    // The spec that a run judges: the one named, or the only one of a file without processes.
    let spec = spec.or_else(|| (program.procs.is_empty() && program.specs.len() == 1).then(|| program.specs[0].name.clone()));
    // What a run's front end reads: refuse what it would refuse, and bind the params as it would.
    let program = crate::helpers::with_sources(&program, path).map_err(at)?.into_owned();
    let mut search = program.for_search();
    let constraints = search.apply_model(model.as_deref()).map_err(at)?;
    crate::sema::analyze(&search).map_err(at)?;
    let params = search.params.iter().map(|p| (p.name.clone(), (p.ty.clone(), p.value.clone()))).collect();
    let binary = match binary {
        Some(b) => b.clone(),
        None => exe_sha256()?,
    };
    let mut fixed = format!("binary {binary}\n{}\nmode {}\nrun", crate::version(), if prove { "prove" } else { "check" });
    for option in run {
        fixed.push_str(&format!(" {}", crate::cli::quoted(option)));
    }
    for item in program.rust_items.iter().filter(|i| i.module_source.is_some()) {
        fixed.push_str(&format!("\nmodule {}\n{}", item.name.as_deref().unwrap_or("?"), item.module_source.as_deref().unwrap_or("")));
    }
    let pieces = crate::slice::split(&crate::parser::expanded(resolved).map_err(at)?, false);
    let names: Vec<String> = if let Some(wanted) = wanted { wanted.to_vec() } else {
        crate::slice::claims(&pieces, spec.as_deref()).into_iter().map(|(n, _)| n).chain([crate::slice::RUN.to_string()]).collect()
    };
    let mode = if prove { crate::slice::Mode::Prove } else { crate::slice::Mode::Check };
    let pinned = program
        .rust_items
        .iter()
        .filter(|i| i.inlined || (prove && !i.contract.is_empty()))
        .filter_map(|i| i.name.clone())
        .collect();
    // Features may turn a variant on where the fold would read it as off: then nothing folds.
    let features = run.iter().any(|o| matches!(o.as_str(), "--features" | "-F" | "--all-features") || o.starts_with("--features="));
    let selection = crate::slice::Selection { spec: spec.as_deref(), mode, variants, params, constraints, fixed, called: called.clone(), pinned, fold: *fold && !features };
    let mut out = Vec::new();
    for name in &names {
        let slice = crate::slice::slice(&pieces, name, &selection).map_err(|e| format!("{f}: {e}"))?;
        let digest = slice.digest(&selection.fixed);
        out.push((slice, digest));
    }
    Ok((spec, binary, out))
}

/// Whether `raw` asks `danger check` or `danger prove` to record the calls of its run.
pub(crate) fn records(raw: &[std::ffi::OsString]) -> bool {
    raw.first().is_some_and(|c| c == "check" || c == "c" || c == "prove") && raw.iter().take_while(|a| *a != "--").any(|a| a == "--record-calls")
}

/// Options of `danger check` or `danger prove` that change only how its answer is shown.
const SHOWN: &[&str] = &["--json", "--brief", "--sarif", "--verbose", "-v"];

/// The text of a called function in a slice, as the sidecar digests it.
fn called_text(slice: Option<&crate::slice::Slice>, name: &str) -> String {
    let label = format!("fn {name}");
    slice.into_iter().flat_map(|s| &s.units).filter(|(l, _)| *l == label).map(|(_, b)| b.as_str()).collect()
}

/// `danger check FILE.dg .. --record-calls SIDECAR` or `danger prove FILE.dg .. --record-calls SIDECAR`:
/// runs the check or proof recording each function it reads, then writes SIDECAR: the run, each
/// called function with its digest, and each claim's digest over its slice without the functions
/// the run never read. `danger digest --carry SIDECAR` later says whether the answer still stands
/// (see [`crate::slice`]).
pub(crate) fn recorded_check(raw: Vec<std::ffi::OsString>, run: impl FnOnce(Vec<std::ffi::OsString>) -> Result<ExitCode, String>) -> Result<ExitCode, String> {
    const VALUE_FLAGS: &[&str] = &["--spec", "--model", "--variant", "--explorer", "--only", "--assume", "--try", "--solver", "--timeout"];
    let args: Vec<String> = raw.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    let at = args.iter().position(|a| a == "--record-calls").unwrap();
    let sidecar = args.get(at + 1).filter(|a| !a.starts_with('-')).ok_or("--record-calls takes the path of the file to write")?.clone();
    let mut rest = args.clone();
    rest.drain(at..at + 2);
    let ours: Vec<&String> = rest.iter().take_while(|a| *a != "--").collect();
    let is_prove_cmd = rest.first().is_some_and(|c| c == "prove");
    let has_prove_flag = ours.iter().any(|a| *a == "--prove" || a.starts_with("--prove="));
    let prove = is_prove_cmd || has_prove_flag;
    let mut file = None;
    let mut fit = ours.iter().skip(1);
    while let Some(a) = fit.next() {
        if VALUE_FLAGS.contains(&a.as_str()) {
            let _ = fit.next();
            continue;
        }
        if !a.starts_with('-') && a.ends_with(".dg") {
            file = Some((*a).clone());
            break;
        }
    }
    let file = file.ok_or("--record-calls records a check or proof of a .dg file: danger check|prove FILE.dg .. --record-calls SIDECAR")?;
    if !prove && !ours.windows(2).any(|w| w[0] == "--explorer" && w[1] == "local") {
        return Err("--record-calls needs --explorer local: only the local explorer's checker records its calls".into());
    }
    let calls = std::path::absolute(format!("{sidecar}.raw")).map_err(|e| format!("{sidecar}: {e}"))?;
    std::fs::write(&calls, "").map_err(|e| format!("cannot write {}: {e}", calls.display()))?;
    unsafe { std::env::set_var(crate::slice::CALLS_ENV, &calls) };
    let code = run(rest.iter().map(std::ffi::OsString::from).collect());
    unsafe { std::env::remove_var(crate::slice::CALLS_ENV) };
    let code = code?;
    let text = std::fs::read_to_string(&calls).map_err(|e| format!("cannot read {}: {e}", calls.display()))?;
    let _ = std::fs::remove_file(&calls);
    if !text.lines().any(|l| l == "@ran") {
        return Err(format!("{file}: no run that records its calls executed, so {sidecar} is not written"));
    }
    let called: std::collections::BTreeSet<String> = text.lines().filter(|l| !l.is_empty() && *l != "@ran").map(str::to_owned).collect();
    // What picks the claims and binds the params, and the rest of the run's options as written.
    let (mut spec, mut model, mut variants, mut options) = (None, None, Vec::new(), Vec::new());
    let mut skipped_file = false;
    let mut it = rest[1..].iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            s if !skipped_file && s == file => skipped_file = true,
            "--spec" => spec = it.next().cloned(),
            "--model" => model = it.next().cloned(),
            "--variant" => variants.extend(it.next().cloned()),
            "--prove" => {}
            s if s.starts_with("--prove=") => {}
            _ if SHOWN.contains(&a.as_str()) => {}
            _ => options.push(a.clone()),
        }
    }
    variants.sort();
    variants.dedup();
    let path = Path::new(&file);
    let source = std::fs::read_to_string(path).map_err(|e| format!("cannot read {file}: {e}"))?;
    let request = Request { spec, model, variants, prove, run: options, called: Some(called), fold: !prove, binary: None };
    let (spec, binary, slices) = slices(&source, path, &request, None)?;
    let mut out = if prove {
        format!("danger calls v1\nfile {file}\nbinary {binary}\nmode prove\nslices v1\nexit {}\n", exit_number(code))
    } else {
        format!("danger calls v1\nfile {file}\nbinary {binary}\nslices v2\nexit {}\n", exit_number(code))
    };
    out.extend(spec.iter().map(|s| format!("spec {s}\n")));
    out.extend(request.model.iter().map(|m| format!("model {m}\n")));
    out.extend(request.variants.iter().map(|v| format!("variant {v}\n")));
    out.extend(request.run.iter().map(|o| format!("option {o}\n")));
    let run_slice = slices.iter().find(|(s, _)| s.claim == crate::slice::RUN).map(|(s, _)| s);
    for name in request.called.as_ref().unwrap() {
        out.push_str(&format!("called {name} {}\n", crate::cli::toolchain::sha256_bytes(called_text(run_slice, name).as_bytes())));
    }
    for (slice, digest) in &slices {
        out.push_str(&format!("claim {} {digest}\n", slice.claim));
    }
    std::fs::write(&sidecar, out).map_err(|e| format!("cannot write {sidecar}: {e}"))?;
    Ok(code)
}

/// The number an exit code stands for (`ExitCode` does not say).
fn exit_number(code: ExitCode) -> String {
    let shown = format!("{code:?}");
    shown.chars().filter(char::is_ascii_digit).collect::<String>().parse::<u8>().map_or(shown, |n| n.to_string())
}

/// `danger digest --carry SIDECAR [FILE.dg] [--from OLD.dg] [--claim NAME].. [--units] [--json]`:
/// exits 0 when the answer of the recorded check still stands for FILE (by default the recorded
/// file): each claim's digest, over its slice without the functions that search never called, is
/// the same. Exits 1 when one is not: run that check again.
///
/// With `--from OLD.dg`, the file the check read: each claim's recorded digest must be OLD's (a claim
/// whose is not is not carried), and then OLD's and FILE's slices are compared folded (see
/// the fold in `slice.rs`), both keyed by the recorded binary. So a sidecar that an earlier
/// Danger wrote, without folding, carries through an edit to a branch its model never takes, and the
/// answer carried is the recorded binary's.
fn carry(args: &[String]) -> Result<ExitCode, String> {
    let usage = "usage: danger digest --carry SIDECAR [FILE.dg] [--from OLD.dg] [--claim NAME].. [--units] [--json]";
    let (mut sidecar, mut file, mut from, mut wanted, mut units, mut json) = (None, None, None, Vec::<String>::new(), false, false);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--carry" => sidecar = Some(it.next().ok_or(usage)?.clone()),
            "--from" => from = Some(it.next().ok_or(usage)?.clone()),
            "--claim" => wanted.push(it.next().ok_or(usage)?.clone()),
            "--units" => units = true,
            "--json" | "--brief" => json = true,
            _ if a.starts_with('-') => return Err(format!("unknown option `{a}` with --carry. {usage}")),
            _ if file.is_none() => file = Some(a.clone()),
            _ => return Err(usage.into()),
        }
    }
    let sidecar = sidecar.ok_or(usage)?;
    let text = std::fs::read_to_string(&sidecar).map_err(|e| format!("cannot read {sidecar}: {e}"))?;
    let mut lines = text.lines();
    if lines.next() != Some("danger calls v1") {
        return Err(format!("{sidecar} is not a file that `danger check --record-calls` or `danger prove --record-calls` wrote"));
    }
    let (mut recorded, mut recorded_binary) = (None, None);
    let mut request =
        Request { spec: None, model: None, variants: Vec::new(), prove: false, run: Vec::new(), called: Some(Default::default()), fold: false, binary: None };
    let (mut shas, mut digests) = (Vec::<(String, String)>::new(), Vec::<(String, String)>::new());
    for line in lines {
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        match key {
            "file" => recorded = Some(value.to_owned()),
            "binary" => recorded_binary = Some(value.to_owned()),
            "mode" => request.prove = value == "prove",
            "slices" => request.fold = value == "v2",
            "spec" => request.spec = Some(value.to_owned()),
            "model" => request.model = Some(value.to_owned()),
            "variant" => request.variants.push(value.to_owned()),
            "option" => request.run.push(value.to_owned()),
            "called" => {
                let (name, sha) = value.split_once(' ').unwrap_or((value, ""));
                request.called.as_mut().unwrap().insert(name.to_owned());
                shas.push((name.to_owned(), sha.to_owned()));
            }
            "claim" => {
                let (name, digest) = value.split_once(' ').unwrap_or((value, ""));
                digests.push((name.to_owned(), digest.to_owned()));
            }
            _ => {}
        }
    }
    if let Some(missing) = wanted.iter().find(|w| !digests.iter().any(|(n, _)| n == *w)) {
        return Err(format!("{sidecar} has no claim `{missing}`"));
    }
    let f = file.or(recorded).ok_or(usage)?;
    let read = |f: &str| std::fs::read_to_string(f).map_err(|e| format!("cannot read {f}: {e}"));
    let source = read(&f)?;
    // Every claim of FILE: a recorded claim that is gone is not carried. An input the front end
    // refuses is never carried. `then` is what each claim is compared with: the recorded digests,
    // or the folded slices of OLD for the claims whose recorded digest is OLD's.
    type ClaimSlice = (crate::slice::Slice, String);
    type ClaimDigest = (String, String);
    let (now, then): (Vec<ClaimSlice>, Vec<ClaimDigest>);
    let mut moved_from: Option<Vec<(crate::slice::Slice, String)>> = None;
    if let Some(old) = &from {
        let binary = recorded_binary.clone().ok_or_else(|| format!("{sidecar} names no binary"))?;
        let old_source = read(old)?;
        let as_recorded = Request { binary: Some(binary.clone()), ..request.clone() };
        let (_, _, was) = slices(&old_source, Path::new(old), &as_recorded, None)?;
        let folded = Request { binary: Some(binary), fold: !request.prove, ..request.clone() };
        let (_, _, old_folded) = slices(&old_source, Path::new(old), &folded, None)?;
        then = digests
            .iter()
            .filter(|(name, digest)| was.iter().any(|(s, d)| s.claim == *name && d == digest))
            .filter_map(|(name, _)| old_folded.iter().find(|(s, _)| s.claim == *name).map(|(_, d)| (name.clone(), d.clone())))
            .collect();
        for (name, _) in digests.iter().filter(|(n, _)| !then.iter().any(|(t, _)| t == n)) {
            eprintln!("danger: the recorded digest of `{name}` is not {old}'s, so it is not carried");
        }
        now = slices(&source, Path::new(&f), &folded, None)?.2;
        moved_from = Some(old_folded);
    } else {
        now = slices(&source, Path::new(&f), &request, None)?.2;
        then = digests.clone();
    }
    let asked = |name: &str| wanted.is_empty() || wanted.iter().any(|w| w == name);
    let mut all = true;
    let q = crate::cli::quoted;
    let mut rows = Vec::new();
    for (name, _) in digests.iter().filter(|(n, _)| asked(n)) {
        let kept = then.iter().any(|(t, digest)| t == name && now.iter().any(|(s, d)| s.claim == *name && d == digest));
        all &= kept;
        if json {
            rows.push(format!("{{\"claim\":{},\"carry\":{kept}}}", q(name)));
        } else {
            println!("{} {name}", if kept { "carry" } else { "rerun" });
        }
    }
    // Which called functions moved, to see why.
    let run_of = |v: &[(crate::slice::Slice, String)]| v.iter().position(|(s, _)| s.claim == crate::slice::RUN);
    let run_now = run_of(&now).map(|k| &now[k].0);
    let moved: Vec<&String> = match &moved_from {
        Some(old) => {
            let run_old = run_of(old).map(|k| &old[k].0);
            shas.iter().filter(|(name, _)| called_text(run_old, name) != called_text(run_now, name)).map(|(name, _)| name).collect()
        }
        None => shas
            .iter()
            .filter(|(name, sha)| crate::cli::toolchain::sha256_bytes(called_text(run_now, name).as_bytes()) != *sha)
            .map(|(name, _)| name)
            .collect(),
    };
    if json {
        let moved: Vec<String> = moved.iter().map(|m| q(m)).collect();
        crate::cli::brief::emit(&format!(
            "{{\"version\":1,\"command\":\"digest\",\"carry\":{all},\"file\":{},\"sidecar\":{},\"called\":{},\"moved\":[{}],\"claims\":[{}]}}",
            q(&f),
            q(&sidecar),
            shas.len(),
            moved.join(","),
            rows.join(",")
        ));
    } else if units {
        for name in moved {
            println!("    moved: fn {name}");
        }
    }
    Ok(if all { ExitCode::SUCCESS } else { ExitCode::from(1) })
}

/// `danger digest FILE.dg --claim NAME.. | --claims [--spec S] [--model M] [--variant V].. [--prove]
/// [--units] [--json] [-- OPTIONS OF THE RUN]`: the digest of each claim's slice (see [`crate::slice`]).
fn claims(args: &[String]) -> Result<ExitCode, String> {
    let usage = "usage: danger digest FILE.dg (--claim NAME.. | --claims) [--spec S] [--model M] [--variant V].. [--prove] [--units] [--json] [-- OPTIONS OF THE RUN]";
    let (ours, run) = match args.iter().position(|a| a == "--") {
        Some(at) => (&args[..at], &args[at + 1..]),
        None => (args, &args[..0]),
    };
    let (mut file, mut spec, mut model) = (None, None, None);
    let (mut wanted, mut variants) = (Vec::<String>::new(), Vec::<String>::new());
    let (mut every, mut prove, mut units, mut json) = (false, false, false, false);
    let mut it = ours.iter();
    while let Some(a) = it.next() {
        let mut value = |what: &str| it.next().cloned().ok_or_else(|| format!("{a} takes {what}. {usage}"));
        match a.as_str() {
            "--claim" => wanted.push(value("the name of a claim")?),
            "--claims" => every = true,
            "--spec" => spec = Some(value("the name of a spec")?),
            "--model" => model = Some(value("the name of a `model` block")?),
            "--variant" => variants.push(value("the name of a variant")?),
            "--prove" => prove = true,
            "--units" => units = true,
            "--json" | "--brief" => json = true,
            _ if a.starts_with('-') => return Err(format!("unknown option `{a}`. See `danger help digest`.")),
            _ if file.is_none() => file = Some(a.clone()),
            _ => return Err(format!("one file at a time with --claim or --claims. {usage}")),
        }
    }
    let Some(f) = file else { return Err(usage.into()) };
    if every == !wanted.is_empty() {
        return Err(format!("name the claims with --claim, or ask for all with --claims, not both. {usage}"));
    }
    let path = Path::new(&f);
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {f}: {e}"))?;
    variants.sort();
    variants.dedup();
    let wanted = (!every).then_some(wanted);
    let request = Request { spec, model: model.clone(), variants: variants.clone(), prove, run: run.to_vec(), called: None, fold: true, binary: None };
    let (spec, binary, slices) = slices(&text, path, &request, wanted.as_deref())?;
    let q = crate::cli::quoted;
    let mut rows = Vec::new();
    for (slice, digest) in &slices {
        let name = &slice.claim;
        if json {
            let parts = if units {
                let each: Vec<String> = slice
                    .units
                    .iter()
                    .map(|(label, body)| format!("{{\"unit\":{},\"sha256\":{}}}", q(label), q(&crate::cli::toolchain::sha256_bytes(body.as_bytes()))))
                    .collect();
                format!(",\"slice\":[{}]", each.join(","))
            } else {
                String::new()
            };
            rows.push(format!("{{\"claim\":{},\"kind\":{},\"digest\":{},\"units\":{}{parts}}}", q(name), q(&slice.kind), q(digest), slice.units.len()));
        } else {
            println!("{digest}  {name}");
            if units {
                for (label, body) in &slice.units {
                    println!("    {}  {label}", &crate::cli::toolchain::sha256_bytes(body.as_bytes())[..12]);
                }
            }
        }
    }
    if json {
        let opt = |v: &Option<String>| v.as_deref().map_or("null".to_string(), q);
        let vs: Vec<String> = variants.iter().map(|v| q(v)).collect();
        crate::cli::brief::emit(&format!(
            "{{\"version\":1,\"command\":\"digest\",\"file\":{},\"spec\":{},\"model\":{},\"variants\":[{}],\"mode\":\"{}\",\"binary\":{},\"claims\":[{}]}}",
            q(&f),
            opt(&spec),
            opt(&model),
            vs.join(","),
            if prove { "prove" } else { "check" },
            q(&binary),
            rows.join(",")
        ));
    }
    Ok(ExitCode::SUCCESS)
}

/// `danger digest FILE.dg.. [--json]`: both digests of each file.
pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
    if args.iter().any(|a| a == "--carry") {
        return carry(&args);
    }
    if args.iter().take_while(|a| *a != "--").any(|a| a == "--claim" || a == "--claims") {
        return claims(&args);
    }
    let json = args.iter().any(|a| a == "--json" || a == "--brief");
    if let Some(bad) = args.iter().find(|a| a.starts_with('-') && !matches!(a.as_str(), "--json" | "--brief")) {
        return Err(format!("unknown option `{bad}`. See `danger help digest`."));
    }
    let files: Vec<&String> = args.iter().filter(|a| !a.starts_with('-')).collect();
    if files.is_empty() {
        return Err("usage: danger digest FILE.dg.. [--json]".into());
    }
    let q = crate::cli::quoted;
    let mut rows = Vec::new();
    for f in files {
        let path = Path::new(f);
        let bytes = std::fs::read(path).map_err(|e| format!("cannot read {f}: {e}"))?;
        let text = String::from_utf8(bytes.clone()).map_err(|_| format!("{f} is not UTF-8"))?;
        let semantic = semantic(&text, path)?;
        let raw = crate::cli::toolchain::sha256_bytes(&bytes);
        if json {
            rows.push(format!("{{\"file\":{},\"semantic\":{},\"bytes\":{}}}", q(f), q(&semantic), q(&raw)));
        } else {
            println!("{semantic}  {f}  (semantic)\n{raw}  {f}  (bytes)");
        }
    }
    if json {
        crate::cli::brief::emit(&format!("{{\"version\":1,\"command\":\"digest\",\"files\":[{}]}}", rows.join(",")));
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_and_layout_change_no_semantic_digest() {
        let p = Path::new("x.dg");
        let a = semantic("const A: u64 = 1; // one\n/* f */ fn f() -> u64 { A }\n", p).unwrap();
        let b = semantic("/// the constant\nconst A: u64 =\n    1;\n\nfn f() -> u64 {A}", p).unwrap();
        assert_eq!(a, b);
        // A literal, a name or an operator does.
        assert_ne!(a, semantic("const A: u64 = 2; fn f() -> u64 { A }", p).unwrap());
        assert_ne!(a, semantic("const A: u64 = 1; fn g() -> u64 { A }", p).unwrap());
        assert_ne!(semantic("fn f() -> bool { 1 < 2 }", p).unwrap(), semantic("fn f() -> bool { 1 <= 2 }", p).unwrap());
        // And so does what a string says, comments inside it included.
        assert_ne!(semantic("const S: &str = \"a\";", p).unwrap(), semantic("const S: &str = \"a // b\";", p).unwrap());
    }

    const SPEC: &str = "variant bug;\nvariant bug2;\nparam N: u64 = 2;\nparam M: u64 = 1;\nconst LIMIT: u64 = 3;\n\
        fn bump(x: u64) -> u64 { if bug { x + 2 } else { x + 1 } }\nfn cap() -> u64 { LIMIT }\nfn ok(x: u64) -> bool { x <= cap() }\n\
        fn other(x: u64) -> u64 { if bug2 { x * 3 } else { x * 2 } }\nfn small(x: u64) -> bool { other(x) < 100 }\n\
        spec S {\n    var x: u64 = 0;\n    action step() when x < N { x = bump(x); }\n    invariant a: ok(x);\n    invariant b: small(x);\n}\n\
        model two { N = 2; }\nmodel three { N = 3; }\nmodel other_m { N = 2; M = 5; }\n";

    /// The digests of claims `a`, `b` and `@run` of `text`.
    fn of(text: &str, model: &str, variants: &[&str]) -> [String; 3] {
        let request = Request {
            spec: Some("S".into()),
            model: Some(model.into()),
            variants: variants.iter().map(|v| v.to_string()).collect(),
            prove: false,
            run: Vec::new(),
            called: None,
            fold: true,
            binary: None,
        };
        let (_, _, slices) = slices(text, Path::new("x.dg"), &request, None).unwrap();
        let get = |name: &str| slices.iter().find(|(s, _)| s.claim == name).unwrap().1.clone();
        [get("a"), get("b"), get(crate::slice::RUN)]
    }

    #[test]
    fn a_claim_digest_moves_with_what_it_reaches_only() {
        let base = of(SPEC, "two", &[]);
        // An edit to a function that only claim b reaches.
        let edited = of(&SPEC.replace("x * 2 }", "x * 4 }"), "two", &[]);
        assert_eq!(base[0], edited[0], "a does not reach other()");
        assert_ne!(base[1], edited[1]);
        assert_ne!(base[2], edited[2]);
        // A const that a reaches through two calls.
        let edited = of(&SPEC.replace("LIMIT: u64 = 3", "LIMIT: u64 = 4"), "two", &[]);
        assert_ne!(base[0], edited[0]);
        assert_eq!(base[1], edited[1]);
        // A function called from the action: every claim.
        let edited = of(&SPEC.replace("x + 1 }", "x + 3 }"), "two", &[]);
        assert_ne!(base[0], edited[0]);
        assert_ne!(base[1], edited[1]);
        // A definition nothing reaches.
        let edited = of(&format!("{SPEC}fn unused() -> u64 {{ 7 }}\n"), "two", &[]);
        assert_eq!(base, edited);
        // Another claim's text is not in a claim's slice, but is in the run's.
        let edited = of(&SPEC.replace("other(x) < 100", "other(x) < 101"), "two", &[]);
        assert_eq!(base[0], edited[0]);
        assert_ne!(base[2], edited[2]);
    }

    #[test]
    fn variants_and_models_move_the_claims_that_read_them() {
        let base = of(SPEC, "two", &[]);
        // `bug` is read by the action, so every claim moves; `bug2` only by b's helper.
        let bug = of(SPEC, "two", &["bug"]);
        assert_ne!(base[0], bug[0]);
        assert_ne!(base[1], bug[1]);
        let bug2 = of(SPEC, "two", &["bug2"]);
        assert_eq!(base[0], bug2[0]);
        assert_ne!(base[1], bug2[1]);
        // N bounds the action; M is read by nothing.
        assert_ne!(base[0], of(SPEC, "three", &[])[0]);
        assert_eq!(base, of(SPEC, "other_m", &[]));
        // The default of a param a model sets does not matter; one it leaves does.
        assert_eq!(base, of(&SPEC.replace("N: u64 = 2", "N: u64 = 9"), "two", &[]));
    }

    #[test]
    fn comments_and_layout_move_no_claim_digest() {
        let base = of(SPEC, "two", &[]);
        let noisy = SPEC.replace("fn ok(", "// the bound\n/* b */ fn ok(").replace("x <= cap()", "x <=\n        cap()").replace("    var x", "\n\n  var x");
        assert_eq!(base, of(&noisy, "two", &[]));
    }

    #[test]
    fn a_claim_that_is_not_there_is_refused() {
        let request = Request { spec: Some("S".into()), model: None, variants: Vec::new(), prove: false, run: Vec::new(), called: None, fold: true, binary: None };
        let err = slices(SPEC, Path::new("x.dg"), &request, Some(&["c".to_string()])).err().unwrap();
        assert!(err.contains("no claim `c`") && err.contains("`a`"), "{err}");
    }

    const DISPATCH: &str = "param SCEN: u64 = 0;\nconst B_STEP: u64 = 2;\nconst A_STEP: u64 = 1;\n\
        fn step_a(x: u64) -> u64 { x + A_STEP }\nfn step_b(x: u64) -> u64 { x + B_STEP }\nfn helper(x: u64) -> u64 { x }\n\
        fn step_of(p: u64, x: u64) -> u64 { if p == 0 { step_a(helper(x)) } else { step_b(x) } }\n\
        spec S {\n    var x: u64 = 0;\n    var p: u64 = SCEN;\n    action go() when x < 3 { x = step_of(p, x); }\n    invariant small: x < 10;\n}\n";

    /// The digest of `small` with the calls of a search that dispatched only step_a.
    fn carried(text: &str, called: &[&str]) -> String {
        let request = Request {
            spec: Some("S".into()),
            model: None,
            variants: Vec::new(),
            prove: false,
            run: Vec::new(),
            called: Some(called.iter().map(|c| c.to_string()).collect()),
            fold: true,
            binary: None,
        };
        slices(text, Path::new("x.dg"), &request, Some(&["small".to_string()])).unwrap().2[0].1.clone()
    }

    #[test]
    fn a_function_the_search_never_called_carries() {
        let called = ["step_of", "step_a", "helper"];
        let base = carried(DISPATCH, &called);
        // step_b, and the const only it reads, are named only by step_of's other branch.
        assert_eq!(base, carried(&DISPATCH.replace("x + B_STEP", "x + B_STEP + 1"), &called));
        assert_eq!(base, carried(&DISPATCH.replace("B_STEP: u64 = 2", "B_STEP: u64 = 7"), &called));
        // With static dispatch-word folding and no call list, step_b is pruned too.
        let folded_req = Request { spec: Some("S".into()), model: None, variants: Vec::new(), prove: false, run: Vec::new(), called: None, fold: true, binary: None };
        let folded_digest = |t: &str| slices(t, Path::new("x.dg"), &folded_req, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_eq!(folded_digest(DISPATCH), folded_digest(&DISPATCH.replace("x + B_STEP", "x + B_STEP + 1")));
        // Without folding or calls, both are in the slice.
        let request = Request { spec: Some("S".into()), model: None, variants: Vec::new(), prove: false, run: Vec::new(), called: None, fold: false, binary: None };
        let digest = |t: &str| slices(t, Path::new("x.dg"), &request, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_ne!(digest(DISPATCH), digest(&DISPATCH.replace("x + B_STEP", "x + B_STEP + 1")));
    }

    #[test]
    fn a_change_to_what_the_search_called_reruns() {
        let called = ["step_of", "step_a", "helper"];
        let base = carried(DISPATCH, &called);
        // The step it dispatched, and a const that step reads.
        assert_ne!(base, carried(&DISPATCH.replace("x + A_STEP", "x + A_STEP + 1"), &called));
        assert_ne!(base, carried(&DISPATCH.replace("A_STEP: u64 = 1", "A_STEP: u64 = 4"), &called));
        // A called helper that now calls the step never dispatched: the helper moved.
        assert_ne!(base, carried(&DISPATCH.replace("fn helper(x: u64) -> u64 { x }", "fn helper(x: u64) -> u64 { step_b(x) - 2 }"), &called));
        // Changing the dispatcher condition so p == 0 takes the other branch.
        assert_ne!(base, carried(&DISPATCH.replace("if p == 0", "if p == 1"), &called));
        // A const fn may run in the compiler: it is never left out.
        let with_const = DISPATCH.replace("fn step_b(", "const fn step_b(");
        let const_req = Request {
            spec: Some("S".into()),
            model: None,
            variants: Vec::new(),
            prove: false,
            run: Vec::new(),
            called: Some(called.iter().map(|c| c.to_string()).collect()),
            fold: false,
            binary: None,
        };
        let const_dig = |t: &str| slices(t, Path::new("x.dg"), &const_req, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_ne!(const_dig(&with_const), const_dig(&with_const.replace("x + B_STEP", "x + B_STEP + 1")));
        // Comments carry.
        assert_eq!(base, carried(&DISPATCH.replace("fn step_a(", "// the insert\nfn step_a("), &called));
    }

    #[test]
    fn dynamic_dispatch_keeps_uncalled_without_calls_and_prunes_with_calls() {
        let dyn_src = "const B_STEP: u64 = 2;\nfn step_a(x: u64) -> u64 { x + 1 }\nfn step_b(x: u64) -> u64 { x + B_STEP }\n\
            fn step_of(p: u64, x: u64) -> u64 { if p == 0 { step_a(x) } else { step_b(x) } }\n\
            spec S {\n    var x: u64 = 0;\n    action go() when x < 3 { let d = if x < 10 { 0 } else { 1 }; x = step_of(d, x); }\n    invariant small: x < 10;\n}\n";
        let static_req = Request { spec: Some("S".into()), model: None, variants: Vec::new(), prove: false, run: Vec::new(), called: None, fold: true, binary: None };
        let static_dig = |t: &str| slices(t, Path::new("x.dg"), &static_req, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_ne!(static_dig(dyn_src), static_dig(&dyn_src.replace("x + B_STEP", "x + B_STEP + 1")));
        let called_req = Request {
            called: Some(["step_of", "step_a"].into_iter().map(str::to_owned).collect()),
            ..static_req
        };
        let called_dig = |t: &str| slices(t, Path::new("x.dg"), &called_req, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_eq!(called_dig(dyn_src), called_dig(&dyn_src.replace("x + B_STEP", "x + B_STEP + 1")));
        assert_ne!(called_dig(dyn_src), called_dig(&dyn_src.replace("if p == 0", "if p <= 1")));
        let with_const = dyn_src.replace("fn step_b(", "const fn step_b(");
        assert_ne!(called_dig(&with_const), called_dig(&with_const.replace("x + B_STEP", "x + B_STEP + 1")));
    }

    const SCENARIOS: &str = "variant leak;\nparam SCEN: u64 = 0;\nparam FAULTS: u64 = 0;\nparam K: u64 = 1 + 1;\nconst A: u64 = 1;\n\
        fn f(x: u64) -> u64 { x + 1 }\nfn g(x: u64) -> u64 { x + 2 }\n\
        fn turn(x: u64) -> u64 {\n    if SCEN == 1 && FAULTS == 0 { return g(x); }\n    if SCEN != 2 && x > 1 { return x; }\n    \
        let y: u64 = if leak { x + 7 } else { x };\n    if f(y) > 3 && SCEN == 1 { return 0; }\n    if x > K { return 1; }\n    f(y)\n}\n\
        spec S {\n    var x: u64 = 0;\n    action go() when x < 3 { x = turn(x); }\n    invariant small: x < 10;\n}\n\
        model zero { SCEN = 0; }\nmodel one { SCEN = 1; }\n";

    /// The digest of `small` in a check of `model`, with the calls of a search when `called`.
    fn small(text: &str, model: &str, variants: &[&str], fold: bool) -> String {
        let request = Request {
            spec: Some("S".into()),
            model: Some(model.into()),
            variants: variants.iter().map(|v| v.to_string()).collect(),
            prove: false,
            run: Vec::new(),
            called: None,
            fold,
            binary: None,
        };
        slices(text, Path::new("x.dg"), &request, Some(&["small".to_string()])).unwrap().2[0].1.clone()
    }

    #[test]
    fn an_edit_to_a_branch_the_model_never_takes_keeps_its_digest() {
        let base = small(SCENARIOS, "zero", &[], true);
        // The scenario 1 branch, and g, which only it calls: model zero never takes it.
        let edited = SCENARIOS.replace("return g(x); }", "return g(x) + 1; }");
        assert_eq!(base, small(&edited, "zero", &[], true));
        assert_ne!(small(SCENARIOS, "one", &[], true), small(&edited, "one", &[], true), "model one takes it");
        let edited = SCENARIOS.replace("x + 2 }", "x + 3 }");
        assert_eq!(base, small(&edited, "zero", &[], true));
        // A new scenario's branch, and a new param it reads.
        let added = SCENARIOS.replace("    if x > K", "    if SCEN == 9 && FAULTS == 1 { return 5; }\n    if x > K").replace("param K", "param NEW: u64 = 0;\nparam K");
        let added = added.replace("    if x > K", "    if NEW == 1 { return 6; }\n    if x > K");
        assert_eq!(base, small(&added, "zero", &[], true));
        // A new conjunct that is true on the model.
        assert_eq!(base, small(&SCENARIOS.replace("SCEN != 2 && x > 1", "SCEN != 2 && SCEN != 9 && x > 1"), "zero", &[], true));
        // The variant's branch, while the variant is off; on, it is read.
        let leaky = SCENARIOS.replace("x + 7 }", "x + 8 }");
        assert_eq!(base, small(&leaky, "zero", &[], true));
        assert_ne!(small(SCENARIOS, "zero", &["leak"], true), small(&leaky, "zero", &["leak"], true));
        // Without the fold, each of these moves the digest.
        assert_ne!(small(SCENARIOS, "zero", &[], false), small(&leaky, "zero", &[], false));
        assert_ne!(small(SCENARIOS, "zero", &[], false), small(&added, "zero", &[], false));
    }

    #[test]
    fn an_edit_to_what_the_model_runs_moves_its_digest() {
        let base = small(SCENARIOS, "zero", &[], true);
        // The branch it takes, and what that branch calls.
        assert_ne!(base, small(&SCENARIOS.replace("return x; }", "return x + 1; }"), "zero", &[], true));
        assert_ne!(base, small(&SCENARIOS.replace("x + 1 }", "x + 4 }"), "zero", &[], true));
        // A condition that is not all constants keeps what it evaluates: f(y) runs before `SCEN == 1`.
        let edited = SCENARIOS.replace("fn f(x: u64) -> u64 { x + 1 }", "fn f(x: u64) -> u64 { x / (x - x) }");
        assert_ne!(base, small(&edited, "zero", &[], true));
        assert_ne!(base, small(&SCENARIOS.replace("f(y) > 3 &&", "f(y) > 4 &&"), "zero", &[], true));
        // A param whose value is not one literal is not folded: K is read as written.
        assert_ne!(base, small(&SCENARIOS.replace("K: u64 = 1 + 1", "K: u64 = 1 + 2"), "zero", &[], true));
        // A branch that the model's values now take.
        assert_ne!(base, small(&SCENARIOS.replace("SCEN == 1 && FAULTS == 0", "SCEN == 0 && FAULTS == 0"), "zero", &[], true));
        assert_ne!(base, small(&SCENARIOS.replace("model zero { SCEN = 0; }", "model zero { SCEN = 1; }"), "zero", &[], true));
        // A const is not folded: an edit to A, which is named in the dead branch only, does not matter,
        // but one in the branch taken does.
        let with_a = SCENARIOS.replace("return x; }", "return x + A; }");
        assert_ne!(small(&with_a, "zero", &[], true), small(&with_a.replace("A: u64 = 1", "A: u64 = 2"), "zero", &[], true));
    }

    #[test]
    fn a_name_that_may_mean_something_else_is_not_folded() {
        // A field and a path that spell a param's name are not the param.
        let field = SCENARIOS.replace("    if SCEN != 2 && x > 1", "    let s = (1u64,);\n    if s.SCEN == 2 { return 4; }\n    if SCEN != 2 && x > 1");
        assert_ne!(small(&field, "zero", &[], true), small(&field.replace("return 4;", "return 5;"), "zero", &[], true));
        // A spec var of a param's name: nothing is folded for it.
        let shadow = "param SCEN: u64 = 0;\nfn t(x: u64) -> u64 { x }\nspec S {\n    var SCEN: u64 = 1;\n    \
            action go() when SCEN < 3 { if SCEN == 1 { SCEN = SCEN + 1; } }\n    invariant small: SCEN < 10;\n}\nmodel zero { SCEN = 0; }\n";
        assert_ne!(small(shadow, "zero", &[], true), small(&shadow.replace("SCEN = SCEN + 1", "SCEN = SCEN + 2"), "zero", &[], true));
    }

    #[test]
    fn a_run_that_names_features_folds_nothing() {
        let request = Request {
            spec: Some("S".into()),
            model: Some("zero".into()),
            variants: Vec::new(),
            prove: false,
            run: vec!["--features".into(), "leak".into()],
            called: None,
            fold: true,
            binary: None,
        };
        let digest = |t: &str| slices(t, Path::new("x.dg"), &request, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_ne!(digest(SCENARIOS), digest(&SCENARIOS.replace("x + 7 }", "x + 8 }")));
    }

    #[test]
    fn match_folding_prunes_unreachable_arms_and_keeps_guarded_ones() {
        let src = "param SCEN: u64 = 0;\nfn f(x: u64) -> u64 { x + 1 }\nfn g(x: u64) -> u64 { x + 2 }\nfn h(x: u64) -> u64 { x + 3 }\n\
            fn turn(x: u64) -> u64 { match SCEN { 0 => f(x), 1 => g(x), 2..=4 => h(x), _ => x } }\n\
            spec S {\n    var x: u64 = 0;\n    action go() when x < 3 { x = turn(x); }\n    invariant small: x < 10;\n}\n\
            model zero { SCEN = 0; }\nmodel three { SCEN = 3; }\n";
        let base = small(src, "zero", &[], true);
        assert_eq!(base, small(&src.replace("x + 2", "x + 9"), "zero", &[], true));
        assert_eq!(base, small(&src.replace("x + 3", "x + 9"), "zero", &[], true));
        assert_ne!(base, small(&src.replace("x + 1", "x + 9"), "zero", &[], true));
        assert_eq!(small(src, "three", &[], true), small(&src.replace("x + 2", "x + 9"), "three", &[], true));
        assert_ne!(small(src, "three", &[], true), small(&src.replace("x + 3", "x + 9"), "three", &[], true));
        let guarded = src.replace("0 => f(x),", "0 if x > 1 => f(x),");
        assert_ne!(small(&guarded, "zero", &[], true), small(&guarded.replace("_ => x", "_ => x + 9"), "zero", &[], true));
        assert_eq!(small(&guarded, "zero", &[], true), small(&guarded.replace("x + 2", "x + 9"), "zero", &[], true));
    }

    #[test]
    fn dispatch_word_analysis_tracks_multi_value_domains_and_widens_unsound_cases() {
        let src = "param SCEN: u64 = 0;\n\
            fn s0(x: u64) -> u64 { x }\nfn s21(x: u64) -> u64 { x + 1 }\nfn s22(x: u64) -> u64 { x + 2 }\nfn s23(x: u64) -> u64 { x + 3 }\n\
            fn step_of(p: u64, x: u64) -> u64 { if p == 22 { return s22(x); } match p { 0 => s0(x), 21 => s21(x), 22 => s22(x), _ => x } }\n\
            spec S {\n    var x: u64 = 0;\n    var p: u64 = 0;\n\
                action go() when x < 3 { if SCEN == 1 { p = 22; } else { p = 21; } x = step_of(p, x); }\n\
                invariant small: x < 10;\n}\n\
            model zero { SCEN = 0; }\nmodel one { SCEN = 1; }\n";
        let base = small(src, "zero", &[], true);
        assert_eq!(base, small(&src.replace("x + 2", "x + 8"), "zero", &[], true));
        assert_eq!(base, small(&src.replace("_ => x", "23 => s23(x), _ => x"), "zero", &[], true));
        assert_ne!(base, small(&src.replace("x + 1", "x + 8"), "zero", &[], true));
        assert_ne!(small(src, "one", &[], true), small(&src.replace("x + 2", "x + 8"), "one", &[], true));

        let widened_inc = src.replace("p = 21;", "p = p + 1;");
        assert_ne!(small(&widened_inc, "zero", &[], true), small(&widened_inc.replace("x + 2", "x + 8"), "zero", &[], true));

        let widened_ref = src.replace("p = 21;", "let _r = &mut p;");
        assert_ne!(small(&widened_ref, "zero", &[], true), small(&widened_ref.replace("x + 2", "x + 8"), "zero", &[], true));

        let widened_mut = src.replace("fn step_of(p: u64,", "fn step_of(mut p: u64,");
        assert_ne!(small(&widened_mut, "zero", &[], true), small(&widened_mut.replace("x + 2", "x + 8"), "zero", &[], true));

        let widened_shadow = src.replace("if p == 22", "let p = x; if p == 22");
        assert_ne!(small(&widened_shadow, "zero", &[], true), small(&widened_shadow.replace("x + 2", "x + 8"), "zero", &[], true));

        let widened_val = src.replace("invariant small: x < 10;", "invariant small: { let _f = step_of; x < 10 };");
        assert_ne!(small(&widened_val, "zero", &[], true), small(&widened_val.replace("x + 2", "x + 8"), "zero", &[], true));
    }

    #[test]
    fn dispatch_word_analysis_propagates_interprocedurally() {
        let src = "fn s21(x: u64) -> u64 { x + 1 }\nfn s22(x: u64) -> u64 { x + 2 }\n\
            fn step_of(k: u64, x: u64) -> u64 { match k { 21 => s21(x), 22 => s22(x), _ => x } }\n\
            fn begin(k: u64, x: u64) -> u64 { step_of(k, x) }\n\
            spec S {\n    var x: u64 = 0;\n    action go() when x < 3 { x = begin(21, x); }\n    invariant small: x < 10;\n}\n";
        let req = Request { spec: Some("S".into()), model: None, variants: Vec::new(), prove: false, run: Vec::new(), called: None, fold: true, binary: None };
        let dig = |t: &str| slices(t, Path::new("x.dg"), &req, Some(&["small".to_string()])).unwrap().2[0].1.clone();
        assert_eq!(dig(src), dig(&src.replace("x + 2", "x + 9")));
        assert_ne!(dig(src), dig(&src.replace("x + 1", "x + 9")));
    }
}
