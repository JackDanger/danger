use super::Module;
use std::fmt::Write;
use std::process::ExitCode;

pub(super) fn runtime(m: &Module) -> Result<ExitCode, String> {
    print!("{}", runtime_source(m)?);
    Ok(ExitCode::SUCCESS)
}

/// The Rust that `--emit-runtime` prints: the checker's machine, the plan values, and the C ABI.
pub(super) fn runtime_source(m: &Module) -> Result<String, String> {
    let mut source = include_str!("runtime.rs").to_owned();
    source.push_str("\nfn open(value:&str)->Option<Machine> { match value {\n");
    for (value, (name, args)) in &m.values {
        let l = m.plans[name]
            .listing
            .as_ref()
            .ok_or("runtime requires only listing plans")?;
        let width = m.plans[name].bind(args)?.width;
        writeln!(source,"{value:?} => Some(Machine::new(Listing {{ root:{:?}.into(), partition:{:?}.into(), mode:Mode::{:?}, hold:{:?}, stages:vec!{:?}.into_iter().map(String::from).collect() }}, {width})),",l.root,l.partition,l.mode,l.hold,l.stages).unwrap();
    }
    source.push_str("_=>None } }\n");
    source.push_str(include_str!("abi.rs.in"));
    source.push_str(&monitors(m)?);
    for (name, policy) in &m.policies {
        use super::parse::Policy;
        write!(
            source,
            "\n#[no_mangle]\npub unsafe extern \"C\" fn danger_policy_{name}("
        )
        .unwrap();
        match policy {
            Policy::Flags(names, clauses) => {
                for i in 0..names.len() {
                    write!(source, "_a{i}:bool,").unwrap();
                }
                source.push_str(") -> bool { ");
                for (i, terms) in clauses.iter().enumerate() {
                    if i > 0 {
                        source.push_str(" || ");
                    }
                    for (j, (index, negated)) in terms.iter().enumerate() {
                        if j > 0 {
                            source.push_str(" && ");
                        }
                        if *negated {
                            source.push('!');
                        }
                        write!(source, "_a{index}").unwrap();
                    }
                }
            }
            Policy::Tags(tags) => {
                source.push_str("ptr:*const u8,len:usize) -> bool {\n");
                source.push_str("let tag = if len == 0 { &[][..] } else { unsafe { core::slice::from_raw_parts(ptr,len) } };\n");
                for (i, tag) in tags.iter().enumerate() {
                    if i > 0 {
                        source.push_str(" || ");
                    }
                    write!(source, "tag == {tag:?}.as_bytes()").unwrap();
                }
            }
        }
        source.push_str(" }\n");
    }
    Ok(source)
}

/// How many flags a policy may take for `--emit-tests` to try every input: 2^12 rows.
const EVERY_INPUT_UP_TO: usize = 12;

/// `--emit-tests cpp|rust`: a test of each policy that `--emit-runtime` exports, in the host's language.
pub(super) fn tests(m: &Module, lang: &str) -> Result<ExitCode, String> {
    print!("{}", tests_source(m, lang)?);
    Ok(ExitCode::SUCCESS)
}

/// The inputs of a flag policy that a test tries: every one up to [`EVERY_INPUT_UP_TO`] flags. Past
/// that, a covering set: all false and all true, each flag flipped from both, and for each clause the
/// inputs that make only its terms true, with the rest false and then true.
fn flag_rows(count: usize, clauses: &[Vec<(usize, bool)>]) -> Vec<Vec<bool>> {
    if count <= EVERY_INPUT_UP_TO {
        return (0..1u32 << count).map(|bits| (0..count).map(|i| bits >> i & 1 == 1).collect()).collect();
    }
    let mut rows: Vec<Vec<bool>> = Vec::new();
    for base in [false, true] {
        rows.push(vec![base; count]);
        for i in 0..count {
            let mut row = vec![base; count];
            row[i] = !base;
            rows.push(row);
        }
        for terms in clauses {
            let mut row = vec![base; count];
            for &(index, negated) in terms {
                row[index] = !negated;
            }
            rows.push(row);
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    rows.retain(|r| seen.insert(r.clone()));
    rows
}

/// The model's value of a flag policy at one input.
fn flags_value(clauses: &[Vec<(usize, bool)>], row: &[bool]) -> bool {
    clauses.iter().any(|terms| terms.iter().all(|&(index, negated)| row[index] != negated))
}

/// The tags a test tries: each tag, which the policy accepts, and near misses, which it does not
/// unless they are tags too: the empty tag, each tag with a byte more and with its last byte less.
fn tag_rows(tags: &std::collections::BTreeSet<String>) -> Vec<(String, bool)> {
    let mut all: std::collections::BTreeSet<String> = tags.clone();
    all.insert(String::new());
    for tag in tags {
        all.insert(format!("{tag}x"));
        let mut less = tag.clone();
        less.pop();
        all.insert(less);
    }
    all.into_iter().map(|t| {
        let hit = tags.contains(&t);
        (t, hit)
    }).collect()
}

/// A C or Rust string literal of `text`, escaping what is not printable ASCII.
fn literal(text: &str) -> String {
    let mut out = String::from("\"");
    for b in text.bytes() {
        match b {
            b'"' | b'\\' => write!(out, "\\{}", b as char).unwrap(),
            0x20..=0x7e => out.push(b as char),
            _ => write!(out, "\\x{b:02x}").unwrap(),
        }
    }
    out.push('"');
    out
}

pub(super) fn tests_source(m: &Module, lang: &str) -> Result<String, String> {
    use super::parse::Policy;
    let cpp = match lang {
        "cpp" | "c++" => true,
        "rust" => false,
        other => return Err(format!("--emit-tests takes cpp or rust, not `{other}`")),
    };
    if m.policies.is_empty() {
        return Err("--emit-tests: the executor declares no `policy`, so there is nothing to test".into());
    }
    let mut s = String::new();
    if cpp {
        s.push_str("// Written by `danger plan --emit-tests cpp`: each policy's value at each input, from the model.\n");
        s.push_str("// Link with the runtime of `danger plan --emit-runtime`. danger_policy_tests() prints each input\n");
        s.push_str("// whose value differs and returns how many did; main() runs it unless DANGER_POLICY_TESTS_NO_MAIN.\n");
        s.push_str("#include <cstddef>\n#include <cstdio>\n#include <cstring>\n\nextern \"C\" {\n");
        for (name, policy) in &m.policies {
            match policy {
                Policy::Flags(names, _) => writeln!(s, "bool danger_policy_{name}({});", vec!["bool"; names.len()].join(", ")).unwrap(),
                Policy::Tags(_) => writeln!(s, "bool danger_policy_{name}(const char *, size_t);").unwrap(),
            }
        }
        s.push_str("}\n\nint danger_policy_tests()\n{\n    int failed = 0;\n");
    } else {
        s.push_str("// Written by `danger plan --emit-tests rust`: each policy's value at each input, from the model.\n");
        s.push_str("// Append it to the source of `danger plan --emit-runtime` and run `rustc --test`.\n");
        s.push_str("#[cfg(test)]\nmod danger_policy_tests {\n    use super::*;\n");
    }
    for (name, policy) in &m.policies {
        match policy {
            Policy::Flags(names, clauses) => {
                let rows = flag_rows(names.len(), clauses);
                let every = names.len() <= EVERY_INPUT_UP_TO;
                let what = if every { "every input" } else { "a covering set of inputs" };
                let row_text = |row: &[bool]| row.iter().map(|b| b.to_string()).collect::<Vec<_>>();
                if cpp {
                    writeln!(s, "    // {name}({}): {what}, {} rows.", names.join(", "), rows.len()).unwrap();
                    writeln!(s, "    static const bool {name}_rows[][{}] = {{", names.len() + 1).unwrap();
                    for row in &rows {
                        writeln!(s, "        {{{}, {}}},", row_text(row).join(", "), flags_value(clauses, row)).unwrap();
                    }
                    s.push_str("    };\n");
                    writeln!(s, "    for (const auto & r : {name}_rows)\n        if (danger_policy_{name}({}) != r[{}])\n        {{", (0..names.len()).map(|i| format!("r[{i}]")).collect::<Vec<_>>().join(", "), names.len()).unwrap();
                    let fmt: Vec<String> = names.iter().map(|n| format!("{n}=%d")).collect();
                    let vals: Vec<String> = (0..names.len()).map(|i| format!("int(r[{i}])")).collect();
                    writeln!(s, "            std::fprintf(stderr, \"{name}({}): the model says %d\\n\", {}, int(r[{}]));\n            ++failed;\n        }}", fmt.join(", "), vals.join(", "), names.len()).unwrap();
                } else {
                    writeln!(s, "    /// {name}({}): {what}, {} rows.\n    #[test]\n    fn {name}_agrees_with_the_model() {{", names.join(", "), rows.len()).unwrap();
                    writeln!(s, "        let rows: &[([bool; {}], bool)] = &[", names.len()).unwrap();
                    for row in &rows {
                        writeln!(s, "            ([{}], {}),", row_text(row).join(", "), flags_value(clauses, row)).unwrap();
                    }
                    s.push_str("        ];\n        for (r, want) in rows {\n");
                    let args: Vec<String> = (0..names.len()).map(|i| format!("r[{i}]")).collect();
                    writeln!(s, "            assert_eq!(unsafe {{ danger_policy_{name}({}) }}, *want, \"{name}({}) = {{:?}}\", r);\n        }}\n    }}", args.join(", "), names.join(", ")).unwrap();
                }
            }
            Policy::Tags(tags) => {
                let rows = tag_rows(tags);
                if cpp {
                    writeln!(s, "    // {name}: each tag and its near misses, {} rows.", rows.len()).unwrap();
                    writeln!(s, "    static const struct {{ const char * tag; bool want; }} {name}_rows[] = {{").unwrap();
                    for (tag, want) in &rows {
                        writeln!(s, "        {{{}, {want}}},", literal(tag)).unwrap();
                    }
                    s.push_str("    };\n");
                    writeln!(s, "    for (const auto & r : {name}_rows)\n        if (danger_policy_{name}(r.tag, std::strlen(r.tag)) != r.want)\n        {{\n            std::fprintf(stderr, \"{name}(\\\"%s\\\"): the model says %d\\n\", r.tag, int(r.want));\n            ++failed;\n        }}").unwrap();
                } else {
                    writeln!(s, "    /// {name}: each tag and its near misses, {} rows.\n    #[test]\n    fn {name}_agrees_with_the_model() {{\n        let rows: &[(&str, bool)] = &[", rows.len()).unwrap();
                    for (tag, want) in &rows {
                        writeln!(s, "            ({}, {want}),", literal(tag)).unwrap();
                    }
                    writeln!(s, "        ];\n        for (tag, want) in rows {{\n            assert_eq!(unsafe {{ danger_policy_{name}(tag.as_ptr(), tag.len()) }}, *want, \"{name}({{:?}})\", tag);\n        }}\n    }}").unwrap();
                }
            }
        }
    }
    if cpp {
        s.push_str("    return failed;\n}\n\n#ifndef DANGER_POLICY_TESTS_NO_MAIN\nint main()\n{\n    int failed = danger_policy_tests();\n    if (failed == 0)\n        std::puts(\"every policy agrees with the model\");\n    return failed == 0 ? 0 : 1;\n}\n#endif\n");
    } else {
        s.push_str("}\n");
    }
    Ok(s)
}

/// The Rust of an expression of a claim, as `Option<u64>`: `None` where the arithmetic fails, as
/// [`super::arithmetic::Expr::eval`] fails.
fn rust_expr(e: &super::arithmetic::Expr) -> String {
    use super::arithmetic::Expr;
    match e {
        Expr::Num(n) => format!("Some({n}u64)"),
        Expr::Name(name) => format!("env.get({name:?}).copied()"),
        Expr::Binary(op, a, b) => format!("__dg_bin({op:?}, {}, {})", rust_expr(a), rust_expr(b)),
    }
}

/// The cost claims' monitor in the runtime: for each gated value, the claim's `work[R]` of each
/// resource, the value's plan arguments, and the arithmetic of [`super::arithmetic::Expr::eval`].
fn monitors(m: &Module) -> Result<String, String> {
    let mut args = String::new();
    let mut claimed = String::new();
    let mut bounds = String::new();
    for (value, (plan, given)) in &m.values {
        let names = &m.plans[plan].params;
        let pairs: Vec<String> = names.iter().zip(given).map(|((n, _), v)| format!("({n:?}, {v}u64)")).collect();
        writeln!(args, "        {value:?} => &[{}],", pairs.join(", ")).unwrap();
        let Some(claim) = m.gates.get(value) else { continue };
        let c = m.claims.get(claim).ok_or_else(|| format!("unknown claim `{claim}`"))?;
        let resources: Vec<String> = c.work.keys().map(|r| format!("{r:?}")).collect();
        writeln!(claimed, "        {value:?} => &[{}],", resources.join(", ")).unwrap();
        for (r, e) in &c.work {
            writeln!(bounds, "        ({value:?}, {r:?}) => Some(({claim:?}, {})),", rust_expr(e)).unwrap();
        }
    }
    // Each `ensures` a value's return owes: its name, what it runs, and its `unless`.
    let (mut owed, mut unless_fns) = (String::new(), String::new());
    let mut by_value: std::collections::BTreeMap<&str, Vec<String>> = std::collections::BTreeMap::new();
    for (name, e) in &m.ensures {
        for v in [&e.value, &e.runs] {
            if !m.values.contains_key(v) && !m.users.contains_key(v) {
                return Err(format!("ensures {name}: `{v}` is not a plan value or a user of the shared lanes"));
            }
        }
        if !e.unless.is_empty() && !m.values.contains_key(&e.value) {
            return Err(format!("ensures {name}: `{}` is a user of the shared lanes, which has no parameters for an `unless` to read", e.value));
        }
    }
    for (k, (name, e)) in m.ensures.iter().enumerate() {
        let conds: Vec<String> = e.unless.iter().map(|c| format!("{}.unwrap_or(false)", c.rust_over_env())).collect();
        let body = if conds.is_empty() { "false".to_owned() } else { conds.join(" || ") };
        writeln!(unless_fns, "#[allow(unused_variables)]\nfn __dg_unless_{k}(env: &BTreeMap<&str, u64>) -> bool {{ {body} }}").unwrap();
        by_value.entry(e.value.as_str()).or_default().push(format!("({name:?}, {:?}, __dg_unless_{k})", e.runs));
    }
    for (value, list) in &by_value {
        writeln!(owed, "        {value:?} => &[{}],", list.join(", ")).unwrap();
    }
    let runs: std::collections::BTreeSet<&str> = m.ensures.values().map(|e| e.runs.as_str()).collect();
    let slots: String = runs.iter().enumerate().map(|(k, r)| format!("        {r:?} => Some({k}),\n")).collect();
    let words = vec!["core::sync::atomic::AtomicU64::new(0)"; runs.len().max(1)].join(", ");
    let count = runs.len().max(1);
    Ok(format!(
        "
/// Each `ensures` a return of the value owes: its name, the value or user it runs, and whether an
/// `unless` excuses the return, over the plan's parameters.
#[allow(clippy::type_complexity)]
fn owed(value: &str) -> &'static [(&'static str, &'static str, fn(&BTreeMap<&str, u64>) -> bool)] {{
    match value {{
{owed}        _ => &[],
    }}
}}

/// The word of `ENSURES_RAN` of a value or user that some `ensures` runs.
#[allow(unused_variables)]
fn ran_slot(name: &str) -> Option<usize> {{
    match name {{
{slots}        _ => None,
    }}
}}

static ENSURES_RAN: [core::sync::atomic::AtomicU64; {count}] = [{words}];

{unless_fns}
/// The arguments a value binds its plan's parameters to.
fn plan_args(value: &str) -> &'static [(&'static str, u64)] {{
    match value {{
{args}        _ => &[],
    }}
}}

/// The resources whose `work[R]` the value's cost claim bounds.
fn claimed(value: &str) -> &'static [&'static str] {{
    match value {{
{claimed}        _ => &[],
    }}
}}

/// The claim that bounds `work[resource]` of a value, and the bound at `env`.
#[allow(unused_variables)]
fn work_bound(value: &str, resource: &str, env: &BTreeMap<&str, u64>) -> Option<(&'static str, Option<u64>)> {{
    match (value, resource) {{
{bounds}        _ => None,
    }}
}}

fn __dg_bin(op: &str, a: Option<u64>, b: Option<u64>) -> Option<u64> {{
    let (a, b) = (a?, b?);
    match op {{
        \"+\" => a.checked_add(b),
        \"-\" => a.checked_sub(b),
        \"*\" => a.checked_mul(b),
        \"/\" => a.checked_div(b),
        \"%\" => a.checked_rem(b),
        \"ceil_div\" => a.checked_div(b).map(|q| q + u64::from(a % b != 0)),
        \"min\" => Some(a.min(b)),
        \"max\" => Some(a.max(b)),
        _ => None,
    }}
}}
"
    ))
}
