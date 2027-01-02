//! `danger emit FILE.dg --functions --tests cpp|rust`: a test, in the host's language, of each exported
//! function over a finite domain, with the model's value at every input (or at a covering set, when the
//! domain is large).
//!
//! A parameter's domain is `bool`, a fieldless `enum`, `u8`, or an unsigned integer that a
//! `#[requires]` bounds (`x < K`, `x <= K`, with `K` any constant expression). An input that breaks the
//! `#[requires]` is left out. The values come from running the function in Danger's interpreter, not
//! from the compiled object the host links, so a test that fails says the two differ.

use std::fmt::Write;

use super::{Form, Function, Plan, Ty};
use crate::ast::{Program, RustItem};
use crate::interpret::Called;
use crate::lexer::Token;

/// The most inputs a test tries one by one; past it, a covering set.
const EVERY_INPUT_UP_TO: u64 = 4096;

/// The values a parameter or a result takes.
#[derive(Clone, Debug)]
enum Domain {
    Bool,
    Enum(String, Vec<String>),
    /// The Rust type, the C type, and the least and the greatest value.
    Int(&'static str, &'static str, u64, u64),
}

impl Domain {
    fn values(&self) -> Vec<u64> {
        match self {
            Domain::Bool => vec![0, 1],
            Domain::Enum(_, variants) => (0..variants.len() as u64).collect(),
            Domain::Int(_, _, lo, hi) => (*lo..=*hi).collect(),
        }
    }

    fn size(&self) -> u64 {
        match self {
            Domain::Bool => 2,
            Domain::Enum(_, variants) => variants.len() as u64,
            Domain::Int(_, _, lo, hi) => hi - lo + 1,
        }
    }

    /// The values a covering set takes: each end and its neighbour.
    fn edges(&self) -> Vec<u64> {
        match self {
            Domain::Int(_, _, lo, hi) => {
                let mut v = vec![*lo, lo.saturating_add(1).min(*hi), hi.saturating_sub(1).max(*lo), *hi];
                v.sort_unstable();
                v.dedup();
                v
            }
            _ => self.values(),
        }
    }

    /// The Rust that turns the interpreter's `u64` argument `a` into this type.
    fn read_u64(&self, a: &str) -> String {
        match self {
            Domain::Bool => format!("{a} != 0"),
            Domain::Enum(name, variants) => {
                let arms: Vec<String> = variants.iter().enumerate().map(|(i, v)| if i + 1 == variants.len() { format!("_ => {name}::{v}") } else { format!("{i} => {name}::{v}") }).collect();
                format!("match {a} {{ {} }}", arms.join(", "))
            }
            Domain::Int(ty, ..) => format!("{a} as {ty}"),
        }
    }

    /// The Rust that turns a value `r` of this type into a `u64`.
    fn to_u64(&self, r: &str) -> String {
        match self {
            Domain::Bool => format!("if {r} {{ 1 }} else {{ 0 }}"),
            Domain::Enum(name, variants) => {
                let arms: Vec<String> = variants.iter().enumerate().map(|(i, v)| format!("{name}::{v} => {i}")).collect();
                format!("match {r} {{ {} }}", arms.join(", "))
            }
            Domain::Int(..) => format!("{r} as u64"),
        }
    }

    fn rust(&self, v: u64) -> String {
        match self {
            Domain::Bool => (v != 0).to_string(),
            Domain::Enum(name, variants) => format!("{name}::{}", variants[v as usize]),
            Domain::Int(..) => v.to_string(),
        }
    }

    fn cpp(&self, v: u64) -> String {
        match self {
            Domain::Bool => (v != 0).to_string(),
            Domain::Enum(..) => format!("{v}u"),
            Domain::Int(_, "uint64_t", ..) => format!("UINT64_C({v})"),
            Domain::Int(..) => v.to_string(),
        }
    }

    fn c_type(&self) -> &'static str {
        match self {
            Domain::Bool => "bool",
            Domain::Enum(..) => "uint32_t",
            Domain::Int(_, c, ..) => c,
        }
    }
}

/// A function the tests cover: its C form, its item, and the domains of its parameters and result.
struct Decision<'a> {
    f: &'a Function,
    item: &'a RustItem,
    params: Vec<Domain>,
    result: Domain,
}

fn text(tokens: &[Token]) -> String {
    crate::lexer::render(tokens)
}

/// The conjuncts of `tokens` at the top level of `&&`.
fn conjuncts(tokens: &[Token]) -> Vec<&[Token]> {
    let mut out = Vec::new();
    let (mut depth, mut start) = (0i32, 0);
    for (i, t) in tokens.iter().enumerate() {
        match t.text.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "&&" if depth == 0 => {
                out.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&tokens[start..]);
    out
}

/// What the domains of `f`'s parameters and result are, or why it has none to test.
fn decision<'a>(f: &'a Function, item: &'a RustItem, plan: &Plan, bound: &mut dyn FnMut(&str) -> Result<u64, String>) -> Result<Decision<'a>, String> {
    let domain = |ty: &Ty| -> Option<Domain> {
        match ty {
            Ty::Scalar("bool", _) => Some(Domain::Bool),
            Ty::Enum(name) => plan.types.enums.get(name).map(|e| Domain::Enum(name.clone(), e.variants.clone())),
            Ty::Scalar(r @ ("u8" | "u16" | "u32" | "u64" | "usize"), c) => Some(Domain::Int(r, c, 0, if *r == "u8" { 255 } else { u64::MAX })),
            _ => None,
        }
    };
    let mut params = Vec::new();
    for p in &f.params {
        let Form::Direct(ty) = &p.form else { return Err(format!("its parameter `{}` is passed by reference", p.name)) };
        params.push(domain(ty).ok_or_else(|| format!("its parameter `{}` has no finite domain this test reads (bool, a fieldless enum, or an unsigned integer)", p.name))?);
    }
    // `x < K` and `x <= K` in a `#[requires]` bound an integer parameter.
    for clause in &item.contract.requires {
        for c in conjuncts(&clause.expr) {
            let [name, op, rest @ ..] = c else { continue };
            let Some(k) = f.params.iter().position(|p| p.name == name.text) else { continue };
            if !(op.is("<") || op.is("<=")) || rest.is_empty() {
                continue;
            }
            let limit = bound(&text(rest))?;
            if let Domain::Int(_, _, lo, hi) = &mut params[k] {
                let top = if op.is("<") { limit.checked_sub(1).ok_or_else(|| format!("its `#[requires]` leaves `{}` no value", name.text))? } else { limit };
                *hi = (*hi).min(top);
                if *hi < *lo {
                    return Err(format!("its `#[requires]` leaves `{}` no value", name.text));
                }
            }
        }
    }
    if let Some((p, _)) = f.params.iter().zip(&params).find(|(_, d)| matches!(d, Domain::Int(r, _, _, hi) if *r != "u8" && *hi == u64::MAX)) {
        return Err(format!("nothing bounds its parameter `{}`: give it a `#[requires({} < K)]`", p.name, p.name));
    }
    let result = domain(&f.result).ok_or("its result is not a bool, a fieldless enum or an unsigned integer")?;
    Ok(Decision { f, item, params, result })
}

/// The inputs a test tries: every one, or past [`EVERY_INPUT_UP_TO`] a covering set: each
/// parameter at each of its edges, with the rest at their least and then at their greatest values.
fn inputs(params: &[Domain]) -> (Vec<Vec<u64>>, bool) {
    let total = params.iter().try_fold(1u64, |n, d| n.checked_mul(d.size()));
    if total.is_some_and(|n| n <= EVERY_INPUT_UP_TO) {
        let mut rows: Vec<Vec<u64>> = vec![Vec::new()];
        for d in params {
            rows = rows.into_iter().flat_map(|r| d.values().into_iter().map(move |v| [r.clone(), vec![v]].concat())).collect();
        }
        return (rows, true);
    }
    let lows: Vec<u64> = params.iter().map(|d| d.edges()[0]).collect();
    let highs: Vec<u64> = params.iter().map(|d| *d.edges().last().expect("a domain has a value")).collect();
    let mut rows = vec![lows.clone(), highs.clone()];
    for base in [&lows, &highs] {
        for (k, d) in params.iter().enumerate() {
            for v in d.edges() {
                let mut row = base.clone();
                row[k] = v;
                rows.push(row);
            }
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    rows.retain(|r| seen.insert(r.clone()));
    (rows, false)
}

/// The Rust, appended to the functions, that the interpreter calls: each decision and its
/// `#[requires]` over `u64` arguments.
fn wrappers(d: &Decision<'_>) -> String {
    let args: Vec<String> = (0..d.params.len()).map(|i| format!("__a{i}: u64")).collect();
    let binds: String = d.f.params.iter().zip(&d.params).enumerate().map(|(i, (p, dom))| format!("let {}: {} = {}; ", p.name, rust_type(dom), dom.read_u64(&format!("__a{i}")))).collect();
    let names: Vec<&str> = d.f.params.iter().map(|p| p.name.as_str()).collect();
    let requires: Vec<String> = d.item.contract.requires.iter().map(|c| format!("({})", text(&c.expr))).collect();
    let requires = if requires.is_empty() { "true".to_owned() } else { requires.join(" && ") };
    format!(
        "\n#[allow(unused_variables)]\npub fn __dgt_call_{0}({1}) -> u64 {{ {binds}let __r = {0}({2}); {3} }}\n#[allow(unused_variables)]\npub fn __dgt_req_{0}({1}) -> bool {{ {binds}{requires} }}\n",
        d.f.name,
        args.join(", "),
        names.join(", "),
        d.result.to_u64("__r")
    )
}

fn counted(rows: usize) -> String {
    if rows == 1 { "1 row".into() } else { format!("{rows} rows") }
}

fn rust_type(d: &Domain) -> String {
    match d {
        Domain::Bool => "bool".into(),
        Domain::Enum(name, _) => name.clone(),
        Domain::Int(ty, ..) => (*ty).into(),
    }
}

/// `--functions --tests cpp|rust`: the test source.
pub fn tests(program: &Program, prefix: &str, lang: &str, features: &[String]) -> Result<String, String> {
    let cpp = match lang {
        "cpp" => true,
        "rust" => false,
        other => return Err(format!("--tests takes cpp or rust, not `{other}`")),
    };
    let plan = super::plan(program, None, prefix)?;
    let mut functions = crate::gen::functions(program)?;
    // The interpreter reads each variant as the constant that this build's features make it.
    for v in &program.variants {
        let on = features.contains(&v.name);
        let declared = format!("pub const {0}: bool = cfg!(feature = \"{0}\");", v.name);
        if functions.contains(&declared) {
            functions = functions.replace(&declared, &format!("pub const {}: bool = {on};", v.name));
        } else {
            functions.push_str(&format!("\npub const {}: bool = {on};", v.name));
        }
    }
    let items: Vec<&RustItem> = crate::gen::function_items(program).collect();
    // Each bound of a `#[requires]` is a constant expression that the interpreter works out.
    let mut bounds = String::new();
    let mut asked: Vec<String> = Vec::new();
    for f in &plan.functions {
        let Some(item) = items.iter().find(|i| i.name.as_deref() == Some(f.name.as_str())) else { continue };
        for clause in &item.contract.requires {
            for c in conjuncts(&clause.expr) {
                if let [name, op, rest @ ..] = c {
                    if f.params.iter().any(|p| p.name == name.text) && (op.is("<") || op.is("<=")) && !rest.is_empty() && !asked.contains(&text(rest)) {
                        writeln!(bounds, "pub fn __dgt_bound_{}() -> u64 {{ ({}) as u64 }}", asked.len(), text(rest)).unwrap();
                        asked.push(text(rest));
                    }
                }
            }
        }
    }
    let with_bounds = format!("{functions}\n{bounds}");
    let bounded = crate::interpret::Functions::new(&with_bounds, features);
    let mut bound = |expr: &str| -> Result<u64, String> {
        let k = asked.iter().position(|a| a == expr).expect("asked");
        match bounded.as_ref().map_err(Clone::clone)?.call(&format!("__dgt_bound_{k}"), &[Vec::new()])?.as_slice() {
            [Called::Value(v)] => Ok(*v),
            _ => Err(format!("its bound `{expr}` panics")),
        }
    };
    let mut decisions = Vec::new();
    let mut skipped: Vec<(String, String)> = plan.refused.clone();
    for f in &plan.functions {
        let Some(item) = items.iter().find(|i| i.name.as_deref() == Some(f.name.as_str())) else { continue };
        match decision(f, item, &plan, &mut bound) {
            Ok(d) => decisions.push(d),
            Err(why) => skipped.push((f.name.clone(), why)),
        }
    }
    let mut source = with_bounds.clone();
    for d in &decisions {
        source.push_str(&wrappers(d));
    }
    let interpreted = crate::interpret::Functions::new(&source, features);
    // Each decision's rows and values, or why the interpreter could not work them out.
    let mut worked = Vec::new();
    for d in decisions {
        let (all, every) = inputs(&d.params);
        let answer = interpreted.as_ref().map_err(Clone::clone).and_then(|i| i.call(&format!("__dgt_req_{}", d.f.name), &all)).and_then(|wanted| {
            let rows: Vec<Vec<u64>> = all.into_iter().zip(wanted).filter(|(_, w)| *w == Called::Value(1)).map(|(r, _)| r).collect();
            let values = interpreted.as_ref().map_err(Clone::clone)?.call(&format!("__dgt_call_{}", d.f.name), &rows)?;
            Ok((rows, values))
        });
        match answer {
            Ok((rows, values)) => worked.push((d, rows, values, every)),
            Err(why) => skipped.push((d.f.name.clone(), format!("the interpreter does not know its Rust: {why}"))),
        }
    }
    if worked.is_empty() {
        return Err(format!(
            "--tests: no exported function has a finite domain{}",
            skipped.first().map_or(String::new(), |(n, why)| format!(" (`{n}`: {why})"))
        ));
    }
    let mut s = String::new();
    writeln!(s, "// Written by `danger emit --functions --tests {lang}`.").unwrap();
    writeln!(s, "// Each exported function over a finite domain, with the model's value at each input, which Danger's").unwrap();
    writeln!(s, "// interpreter works out from the .dg file.").unwrap();
    if cpp {
        s.push_str("// Link with the object of `danger build --functions`. danger_decision_tests() prints each input whose\n");
        s.push_str("// value differs and returns how many did; main() runs it unless DANGER_DECISION_TESTS_NO_MAIN.\n");
        s.push_str("#include <cstdint>\n#include <cstdio>\n\nextern \"C\" {\n");
        for (d, ..) in &worked {
            let params: Vec<&str> = d.params.iter().map(Domain::c_type).collect();
            writeln!(s, "{} {}({});", d.result.c_type(), d.f.symbol, params.join(", ")).unwrap();
        }
        s.push_str("}\n\nint danger_decision_tests()\n{\n    int failed = 0;\n");
    } else {
        s.push_str("// Append it to the source of `danger emit --functions` and run `rustc --test`.\n");
        s.push_str("#[cfg(test)]\n#[allow(unused_parens)]\nmod danger_decision_tests {\n    use super::*;\n");
    }
    for (d, rows, values, every) in &worked {
        let every = *every;
        let panics = values.iter().filter(|v| matches!(v, Called::Panicked(_))).count();
        let names: Vec<&str> = d.f.params.iter().map(|p| p.name.as_str()).collect();
        let what = if every { "every input" } else { "a covering set of inputs" };
        let note = if panics > 0 { format!(", less {panics} at which the model panics") } else { String::new() };
        let kept: Vec<(&Vec<u64>, u64)> = rows.iter().zip(values.iter()).filter_map(|(r, v)| match v {
            Called::Value(v) => Some((r, *v)),
            Called::Panicked(_) => None,
        }).collect();
        if cpp {
            writeln!(s, "    // {}({}): {what}, {}{note}.", d.f.name, names.join(", "), counted(kept.len())).unwrap();
            let fmt: Vec<String> = names.iter().map(|n| format!("{n}=%llu")).collect();
            for (row, want) in &kept {
                let args: Vec<String> = row.iter().zip(&d.params).map(|(v, dom)| dom.cpp(*v)).collect();
                let shown: Vec<String> = row.iter().map(|v| format!("{v}ull")).collect();
                writeln!(
                    s,
                    "    if (static_cast<unsigned long long>({}({})) != {want}ull) {{ std::fprintf(stderr, \"{}({}): the model says {want}\\n\"{}); ++failed; }}",
                    d.f.symbol,
                    args.join(", "),
                    d.f.name,
                    fmt.join(", "),
                    shown.iter().map(|v| format!(", {v}")).collect::<String>()
                )
                .unwrap();
            }
        } else {
            writeln!(s, "    /// {}({}): {what}, {}{note}.\n    #[test]\n    fn {}_agrees_with_the_model() {{", d.f.name, names.join(", "), counted(kept.len()), d.f.name).unwrap();
            for (row, want) in &kept {
                let args: Vec<String> = row.iter().zip(&d.params).map(|(v, dom)| dom.rust(*v)).collect();
                let call = format!("{}({})", d.f.name, args.join(", "));
                match &d.result {
                    Domain::Enum(..) => writeln!(s, "        assert!(matches!({call}, {}), \"{}\");", d.result.rust(*want), call.replace('"', "\\\"")).unwrap(),
                    dom => writeln!(s, "        assert_eq!({call}, {}, \"{}\");", dom.rust(*want), call.replace('"', "\\\"")).unwrap(),
                }
            }
            s.push_str("    }\n");
        }
    }
    if cpp {
        s.push_str("    return failed;\n}\n\n#ifndef DANGER_DECISION_TESTS_NO_MAIN\nint main()\n{\n    int failed = danger_decision_tests();\n    if (failed == 0)\n        std::puts(\"every decision agrees with the model\");\n    return failed == 0 ? 0 : 1;\n}\n#endif\n");
    } else {
        s.push_str("}\n");
    }
    for (name, why) in &skipped {
        writeln!(s, "// Not tested: `{name}`: {why}.").unwrap();
    }
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_small_domain_is_tried_whole_and_a_large_one_at_its_edges() {
        let (rows, every) = inputs(&[Domain::Bool, Domain::Int("u64", "uint64_t", 0, 3)]);
        assert!(every);
        assert_eq!(rows.len(), 8);
        let (rows, every) = inputs(&[Domain::Int("u64", "uint64_t", 0, 999), Domain::Int("u64", "uint64_t", 0, 999)]);
        assert!(!every);
        assert!(rows.contains(&vec![0, 999]) && rows.contains(&vec![999, 1]) && rows.len() < 20, "{rows:?}");
    }
}
