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

/// What a run is, besides its file: the options that pick what it judges, and the rest of its options.
pub(crate) struct Request {
    pub spec: Option<String>,
    pub model: Option<String>,
    /// Sorted, without repeats.
    pub variants: Vec<String>,
    pub prove: bool,
    pub run: Vec<String>,
}

pub(crate) type Slices = (Option<String>, String, Vec<(crate::slice::Slice, String)>);

/// The slice of each claim in `wanted` (each claim and `@run` when `None`) of `text`, read as the
/// file `path`, with its digest; and the spec the run judges and the binary's SHA-256.
pub(crate) fn slices(text: &str, path: &Path, request: &Request, wanted: Option<&[String]>) -> Result<Slices, String> {
    let f = path.display().to_string();
    let Request { spec, model, variants, prove, run } = request;
    let (spec, model, prove) = (spec.clone(), model.clone(), *prove);
    let at = |e: crate::diag::Error| format!("{f}:{}: {}", e.line, e.message);
    let resolved = crate::imports::resolve(crate::lexer::lex(text).map_err(at)?, path).map_err(at)?;
    let program = crate::parser::parse(resolved.clone()).map_err(at)?;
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
    let binary = std::env::current_exe().map_err(|e| e.to_string()).and_then(|exe| crate::cli::toolchain::sha256_file(&exe))?;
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
    let selection = crate::slice::Selection { spec: spec.as_deref(), mode, variants, params, constraints, fixed };
    let mut out = Vec::new();
    for name in &names {
        let slice = crate::slice::slice(&pieces, name, &selection).map_err(|e| format!("{f}: {e}"))?;
        let digest = slice.digest(&selection.fixed);
        out.push((slice, digest));
    }
    Ok((spec, binary, out))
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
    let request = Request { spec, model: model.clone(), variants: variants.clone(), prove, run: run.to_vec() };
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
        println!(
            "{{\"version\":1,\"command\":\"digest\",\"file\":{},\"spec\":{},\"model\":{},\"variants\":[{}],\"mode\":\"{}\",\"binary\":{},\"claims\":[{}]}}",
            q(&f),
            opt(&spec),
            opt(&model),
            vs.join(","),
            if prove { "prove" } else { "check" },
            q(&binary),
            rows.join(",")
        );
    }
    Ok(ExitCode::SUCCESS)
}

/// `danger digest FILE.dg.. [--json]`: both digests of each file.
pub(crate) fn run(options: &[std::ffi::OsString]) -> Result<ExitCode, String> {
    let args: Vec<String> = options.iter().map(|a| a.to_string_lossy().into_owned()).collect();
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
        println!("{{\"version\":1,\"command\":\"digest\",\"files\":[{}]}}", rows.join(","));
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
        let request = Request { spec: Some("S".into()), model: None, variants: Vec::new(), prove: false, run: Vec::new() };
        let err = slices(SPEC, Path::new("x.dg"), &request, Some(&["c".to_string()])).err().unwrap();
        assert!(err.contains("no claim `c`") && err.contains("`a`"), "{err}");
    }
}
