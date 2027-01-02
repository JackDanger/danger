//! `danger emit FILE.dg --functions --tests cpp|rust`: a test, in the host's language, of each exported
//! function, with the model's value at each input it tries.
//!
//! A parameter is a `bool`, a fieldless `enum`, an unsigned integer, or an array of unsigned integers or
//! `bool`s; so is the result. A function of scalars with at most [`EVERY_INPUT_UP_TO`] inputs, once a
//! `#[requires]` bounds its integers (`x < K`, `x <= K`, with `K` any constant expression), is tried at
//! every input. Any other is tried at one input for each path through it that the solver finds
//! (src/formal/control/paths.rs): first one for each side of each decision, then the paths left, at
//! most [`paths::MOST`]. An input that breaks the `#[requires]`, or at which the function panics, is
//! left out. The values come from running the function in Danger's interpreter, not from the compiled
//! object the host links, so a test that fails says the two differ.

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

/// A parameter or a result: one value of a domain, or an array of `len` of them.
#[derive(Clone, Debug)]
struct Shape {
    of: Domain,
    len: Option<usize>,
}

impl Shape {
    fn words(&self) -> usize {
        self.len.unwrap_or(1)
    }

    fn rust_type(&self) -> String {
        match self.len {
            Some(n) => format!("[{}; {n}]", rust_type(&self.of)),
            None => rust_type(&self.of),
        }
    }

    fn rust(&self, words: &[u64]) -> String {
        match self.len {
            Some(_) => format!("[{}]", words.iter().map(|&v| self.of.rust(v)).collect::<Vec<_>>().join(", ")),
            None => self.of.rust(words[0]),
        }
    }
}

/// A function the tests cover: its C form, its item, and the shapes of its parameters and result.
struct Decision<'a> {
    f: &'a Function,
    item: &'a RustItem,
    params: Vec<Shape>,
    result: Shape,
}

impl Decision<'_> {
    /// Whether every input is few enough to try each.
    fn whole(&self) -> bool {
        let scalars = self.params.iter().all(|p| p.len.is_none() && !matches!(p.of, Domain::Int(r, _, _, hi) if r != "u8" && hi == u64::MAX));
        scalars && self.params.iter().try_fold(1u64, |n, p| n.checked_mul(p.of.size())).is_some_and(|n| n <= EVERY_INPUT_UP_TO)
    }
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

/// What the shapes of `f`'s parameters and result are, or why it has none to test.
fn decision<'a>(f: &'a Function, item: &'a RustItem, plan: &Plan, bound: &mut dyn FnMut(&str) -> Result<u64, String>) -> Result<Decision<'a>, String> {
    let domain = |ty: &Ty| -> Option<Domain> {
        match ty {
            Ty::Scalar("bool", _) => Some(Domain::Bool),
            Ty::Enum(name) => plan.types.enums.get(name).map(|e| Domain::Enum(name.clone(), e.variants.clone())),
            Ty::Scalar(r @ ("u8" | "u16" | "u32" | "u64" | "usize"), c) => {
                let most = match *r {
                    "u8" => u8::MAX as u64,
                    "u16" => u16::MAX as u64,
                    "u32" => u32::MAX as u64,
                    _ => u64::MAX,
                };
                Some(Domain::Int(r, c, 0, most))
            }
            _ => None,
        }
    };
    let mut shape = |ty: &Ty| -> Result<Option<Shape>, String> {
        Ok(match ty {
            Ty::Array(elem, len) => match domain(elem) {
                Some(of @ (Domain::Bool | Domain::Int(..))) => Some(Shape { of, len: Some(bound(len)? as usize) }),
                _ => None,
            },
            ty => domain(ty).map(|of| Shape { of, len: None }),
        })
    };
    let mut params = Vec::new();
    for p in &f.params {
        let Form::Direct(ty) = &p.form else { return Err(format!("its parameter `{}` is passed by reference", p.name)) };
        params.push(shape(ty)?.ok_or_else(|| format!("its parameter `{}` is none of a bool, a fieldless enum, an unsigned integer or an array of them", p.name))?);
    }
    let result = shape(&f.result)?.ok_or("its result is none of a bool, a fieldless enum, an unsigned integer or an array of them")?;
    // `x < K` and `x <= K` in a `#[requires]` bound an integer parameter.
    for clause in &item.contract.requires {
        for c in conjuncts(&clause.expr) {
            let [name, op, rest @ ..] = c else { continue };
            let Some(k) = f.params.iter().position(|p| p.name == name.text) else { continue };
            if !(op.is("<") || op.is("<=")) || rest.is_empty() || params[k].len.is_some() {
                continue;
            }
            let limit = bound(&text(rest))?;
            if let Domain::Int(_, _, lo, hi) = &mut params[k].of {
                let top = if op.is("<") { limit.checked_sub(1).ok_or_else(|| format!("its `#[requires]` leaves `{}` no value", name.text))? } else { limit };
                *hi = (*hi).min(top);
                if *hi < *lo {
                    return Err(format!("its `#[requires]` leaves `{}` no value", name.text));
                }
            }
        }
    }
    Ok(Decision { f, item, params, result })
}

/// Every input of scalar parameters, one by one.
fn every(params: &[Domain]) -> Vec<Vec<u64>> {
    let mut rows: Vec<Vec<u64>> = vec![Vec::new()];
    for d in params {
        rows = rows.into_iter().flat_map(|r| d.values().into_iter().map(move |v| [r.clone(), vec![v]].concat())).collect();
    }
    rows
}

/// The Rust, appended to the functions, that the interpreter calls: each decision and its
/// `#[requires]` over the words of its parameters, as `u64` arguments.
fn wrappers(d: &Decision<'_>) -> String {
    let words: usize = d.params.iter().map(Shape::words).sum();
    let args: Vec<String> = (0..words).map(|i| format!("__a{i}: u64")).collect();
    let mut binds = String::new();
    let mut at = 0;
    for (p, shape) in d.f.params.iter().zip(&d.params) {
        let value = match shape.len {
            Some(n) => format!("[{}]", (at..at + n).map(|i| shape.of.read_u64(&format!("__a{i}"))).collect::<Vec<_>>().join(", ")),
            None => shape.of.read_u64(&format!("__a{at}")),
        };
        binds.push_str(&format!("let {}: {} = {value}; ", p.name, shape.rust_type()));
        at += shape.words();
    }
    let names: Vec<&str> = d.f.params.iter().map(|p| p.name.as_str()).collect();
    let requires: Vec<String> = d.item.contract.requires.iter().map(|c| format!("({})", text(&c.expr))).collect();
    let requires = if requires.is_empty() { "true".to_owned() } else { requires.join(" && ") };
    let (ty, value) = match d.result.len {
        Some(n) => (format!("[u64; {n}]"), format!("[{}]", (0..n).map(|i| d.result.of.to_u64(&format!("__r[{i}]"))).collect::<Vec<_>>().join(", "))),
        None => ("u64".to_owned(), d.result.of.to_u64("__r")),
    };
    format!(
        "\n#[allow(unused_variables)]\npub fn __dgt_call_{0}({1}) -> {ty} {{ {binds}let __r = {0}({2}); {value} }}\n#[allow(unused_variables)]\npub fn __dgt_req_{0}({1}) -> bool {{ {binds}{requires} }}\n",
        d.f.name,
        args.join(", "),
        names.join(", "),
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

/// Which inputs a test tries, in words.
enum Tried {
    Every,
    /// The paths found, and how many.
    Paths(crate::formal::control::paths::Paths, usize),
}

impl Tried {
    fn said(&self) -> String {
        match self {
            Tried::Every => "every input".into(),
            Tried::Paths(p, n) => {
                let paths = match (p.all, n) {
                    (true, 1) => "its one path".to_owned(),
                    (true, n) => format!("all {n} paths"),
                    (false, n) => format!("{n} paths, of more"),
                };
                let infeasible = if p.infeasible > 0 { format!(" ({} that no input reaches)", p.infeasible) } else { String::new() };
                if p.sides == 0 {
                    return format!("an input for {paths}, which decides nothing");
                }
                let edges = if p.edges > 0 { format!(", and at {} of the {} edges of its comparisons", p.at_edges, p.edges) } else { String::new() };
                format!("an input for each of {paths}, taking {} of the {} sides of its decisions{infeasible}{edges}", p.taken, p.sides)
            }
        }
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
    // Each bound of a `#[requires]` and each array's length is a constant expression that the
    // interpreter works out.
    let mut bounds = String::new();
    let mut asked: Vec<String> = Vec::new();
    let mut ask = |expr: String, bounds: &mut String| {
        if !asked.contains(&expr) {
            writeln!(bounds, "pub fn __dgt_bound_{}() -> u64 {{ ({}) as u64 }}", asked.len(), expr).unwrap();
            asked.push(expr);
        }
    };
    for f in &plan.functions {
        let Some(item) = items.iter().find(|i| i.name.as_deref() == Some(f.name.as_str())) else { continue };
        for clause in &item.contract.requires {
            for c in conjuncts(&clause.expr) {
                if let [name, op, rest @ ..] = c {
                    if f.params.iter().any(|p| p.name == name.text) && (op.is("<") || op.is("<=")) && !rest.is_empty() {
                        ask(text(rest), &mut bounds);
                    }
                }
            }
        }
        for ty in f.params.iter().filter_map(|p| match &p.form { Form::Direct(ty) => Some(ty), _ => None }).chain([&f.result]) {
            if let Ty::Array(_, len) = ty {
                ask(len.clone(), &mut bounds);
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
    // Each decision's rows and values, or why they could not be worked out.
    let mut worked = Vec::new();
    for d in decisions {
        let (all, tried) = if d.whole() {
            (every(&d.params.iter().map(|p| p.of.clone()).collect::<Vec<_>>()), Tried::Every)
        } else {
            match crate::formal::control::paths::of(program, &d.f.name) {
                Ok(mut paths) => {
                    // A variant's number past the last one is the last one, as the interpreter reads it.
                    for row in &mut paths.rows {
                        let mut at = 0;
                        for p in &d.params {
                            if let Domain::Enum(_, variants) = &p.of {
                                row[at] = row[at].min(variants.len() as u64 - 1);
                            }
                            at += p.words();
                        }
                    }
                    let n = paths.paths;
                    (std::mem::take(&mut paths.rows), Tried::Paths(paths, n))
                }
                Err(why) => {
                    skipped.push((d.f.name.clone(), format!("no path through it is found: {why}")));
                    continue;
                }
            }
        };
        let answer = interpreted.as_ref().map_err(Clone::clone).and_then(|i| i.call(&format!("__dgt_req_{}", d.f.name), &all)).and_then(|wanted| {
            let rows: Vec<Vec<u64>> = all.into_iter().zip(wanted).filter(|(_, w)| *w == Called::Value(1)).map(|(r, _)| r).collect();
            let values = interpreted.as_ref().map_err(Clone::clone)?.call(&format!("__dgt_call_{}", d.f.name), &rows)?;
            Ok((rows, values))
        });
        match answer {
            Ok((rows, values)) => worked.push((d, rows, values, tried)),
            Err(why) => skipped.push((d.f.name.clone(), format!("the interpreter does not know its Rust: {why}"))),
        }
    }
    if worked.is_empty() {
        return Err(format!(
            "--tests: no exported function has inputs to try{}",
            skipped.first().map_or(String::new(), |(n, why)| format!(" (`{n}`: {why})"))
        ));
    }
    let mut s = String::new();
    writeln!(s, "// Written by `danger emit --functions --tests {lang}`.").unwrap();
    writeln!(s, "// Each exported function at every input, or at one input for each path through it, with the model's").unwrap();
    writeln!(s, "// value there, which Danger's interpreter works out from the .dg file.").unwrap();
    if cpp {
        s.push_str("// Link with the object of `danger build --functions`. danger_decision_tests() prints each input whose\n");
        s.push_str("// value differs and returns how many did; main() runs it unless DANGER_DECISION_TESTS_NO_MAIN.\n");
        s.push_str("#include <cstdint>\n#include <cstdio>\n\nextern \"C\" {\n");
        for (d, ..) in &worked {
            let mut params: Vec<String> = d.params.iter().map(|p| match p.len { Some(n) => format!("const {}[{n}]", p.of.c_type()), None => p.of.c_type().to_owned() }).collect();
            let ret = match d.result.len {
                Some(n) => {
                    params.push(format!("{}[{n}]", d.result.of.c_type()));
                    "void"
                }
                None => d.result.of.c_type(),
            };
            writeln!(s, "{ret} {}({});", d.f.symbol, params.join(", ")).unwrap();
        }
        s.push_str("}\n\nint danger_decision_tests()\n{\n    int failed = 0;\n");
    } else {
        s.push_str("// Append it to the source of `danger emit --functions` and run `rustc --test`.\n");
        s.push_str("#[cfg(test)]\n#[allow(unused_parens)]\nmod danger_decision_tests {\n    use super::*;\n");
    }
    let (mut by_paths, mut sides, mut taken) = (0, 0, 0);
    for (d, rows, values, tried) in &worked {
        if let Tried::Paths(p, _) = tried {
            by_paths += 1;
            sides += p.sides;
            taken += p.taken;
        }
        let panics = values.iter().filter(|v| matches!(v, Called::Panicked(_))).count();
        let names: Vec<&str> = d.f.params.iter().map(|p| p.name.as_str()).collect();
        let what = tried.said();
        let note = if panics > 0 { format!(", less {panics} at which the model panics") } else { String::new() };
        let kept: Vec<(&Vec<u64>, Vec<u64>)> = rows.iter().zip(values.iter()).filter_map(|(r, v)| match v {
            Called::Value(v) => Some((r, vec![*v])),
            Called::Words(w) => Some((r, w.clone())),
            Called::Panicked(_) => None,
        }).collect();
        // Each parameter's words in a row.
        let split = |row: &[u64]| -> Vec<Vec<u64>> {
            let mut at = 0;
            d.params.iter().map(|p| { let w = row[at..at + p.words()].to_vec(); at += p.words(); w }).collect()
        };
        let scalars = d.params.iter().all(|p| p.len.is_none());
        if cpp {
            writeln!(s, "    // {}({}): {what}, {}{note}.", d.f.name, names.join(", "), counted(kept.len())).unwrap();
            for (k, (row, want)) in kept.iter().enumerate() {
                let parts = split(row);
                let mut args = Vec::new();
                let mut decls = String::new();
                for ((p, shape), words) in d.f.params.iter().zip(&d.params).zip(&parts) {
                    match shape.len {
                        Some(_) => {
                            let items: Vec<String> = words.iter().map(|&v| shape.of.cpp(v)).collect();
                            write!(decls, "const {} {}[] = {{{}}}; ", shape.of.c_type(), p.name, items.join(", ")).unwrap();
                            args.push(p.name.clone());
                        }
                        None => args.push(shape.of.cpp(words[0])),
                    }
                }
                if let Some(n) = d.result.len {
                    let items: Vec<String> = want.iter().map(|v| format!("{v}ull")).collect();
                    args.push("got".into());
                    writeln!(
                        s,
                        "    {{ {decls}{} got[{n}] = {{}}; const unsigned long long want[] = {{{}}}; {}({}); for (int i = 0; i < {n}; ++i) if (static_cast<unsigned long long>(got[i]) != want[i]) {{ std::fprintf(stderr, \"{}, row {k}: word %d is %llu, the model says %llu\\n\", i, static_cast<unsigned long long>(got[i]), want[i]); ++failed; break; }} }}",
                        d.result.of.c_type(),
                        items.join(", "),
                        d.f.symbol,
                        args.join(", "),
                        d.f.name,
                    )
                    .unwrap();
                } else {
                    let shown = if scalars {
                        let fmt: Vec<String> = names.iter().zip(row.iter()).map(|(n, v)| format!("{n}={v}")).collect();
                        format!("{}({})", d.f.name, fmt.join(", "))
                    } else {
                        format!("{}, row {k}", d.f.name)
                    };
                    writeln!(
                        s,
                        "    {{ {decls}if (static_cast<unsigned long long>({}({})) != {}ull) {{ std::fprintf(stderr, \"{shown}: the model says {}\\n\"); ++failed; }} }}",
                        d.f.symbol,
                        args.join(", "),
                        want[0],
                        want[0],
                    )
                    .unwrap();
                }
            }
        } else {
            writeln!(s, "    /// {}({}): {what}, {}{note}.\n    #[test]\n    fn {}_agrees_with_the_model() {{", d.f.name, names.join(", "), counted(kept.len()), d.f.name).unwrap();
            for (row, want) in &kept {
                let args: Vec<String> = split(row).iter().zip(&d.params).map(|(words, shape)| shape.rust(words)).collect();
                let call = format!("{}({})", d.f.name, args.join(", "));
                let shown = if call.len() > 200 { format!("{}, row {}", d.f.name, kept.iter().position(|(r, _)| r == row).unwrap_or(0)) } else { call.replace('"', "\\\"") };
                match (&d.result.of, d.result.len) {
                    (Domain::Enum(..), None) => writeln!(s, "        assert!(matches!({call}, {}), \"{shown}\");", d.result.of.rust(want[0])).unwrap(),
                    _ => writeln!(s, "        assert_eq!({call}, {}, \"{shown}\");", d.result.rust(want)).unwrap(),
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
    writeln!(
        s,
        "// Tested: {} functions, {} of them at every input and {by_paths} by their paths, whose inputs take {taken} of the {sides} sides of their decisions; {} not tested.",
        worked.len(),
        worked.len() - by_paths,
        skipped.len()
    )
    .unwrap();
    for (name, why) in &skipped {
        writeln!(s, "// Not tested: `{name}`: {why}.").unwrap();
    }
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_input_of_small_domains_is_tried() {
        let rows = every(&[Domain::Bool, Domain::Int("u64", "uint64_t", 0, 3)]);
        assert_eq!(rows.len(), 8);
        assert!(rows.contains(&vec![1, 3]));
    }
}
