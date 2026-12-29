//! The code that tells the audit's engine about one model's states.

use std::collections::HashSet;
use std::fmt::Write;

use super::breaks::{later, retries, Broken, ASK, TURNED};
use crate::ast::*;
use crate::lexer::render;
use crate::sema::ProcInfo;

/// Array elements past this many are not named in suggested claims.
const ELEMENTS: usize = 64;

/// The named fields of a struct the file declares, each with whether it is an array.
fn fields(program: &Program, ty: &str) -> Option<Vec<(String, bool)>> {
    let item = program.rust_items.iter().find(|i| i.keyword == "struct" && i.name.as_deref() == Some(ty.trim()))?;
    let open = item.body.iter().position(|t| t.is("{"))?;
    let inner = &item.body[open + 1..item.body.len() - 1];
    let parts = crate::sugar::split_top(inner, ",");
    Some(
        parts
            .iter()
            .filter_map(|part| {
                let colon = part.iter().position(|t| t.is(":"))?;
                Some((part[colon.checked_sub(1)?].text.clone(), part.get(colon + 1)?.is("[")))
            })
            .collect(),
    )
}

/// How a claim writes element `k` of an array. A field of an array of structs is an array of its
/// own here, under a name that joins the two and that the file never uses.
fn element(name: &str, words: &HashSet<String>) -> String {
    let joined = |(at, _): &(usize, &str)| words.contains(&name[..*at]) && words.contains(&name[at + 1..]);
    match name.match_indices('_').find(joined) {
        Some((at, _)) if !words.contains(name) => format!("{}[{{k}}].{}", &name[..at], &name[at + 1..]),
        _ => format!("{name}[{{k}}]"),
    }
}

/// The variants of an enum the file declares, each as a pattern that matches it.
fn variants(program: &Program, ty: &str) -> Vec<String> {
    let Some(item) = program.rust_items.iter().find(|i| i.keyword == "enum" && i.name.as_deref() == Some(ty)) else { return Vec::new() };
    let Some(open) = item.body.iter().position(|t| t.is("{")) else { return Vec::new() };
    let named = |part: &Vec<crate::lexer::Token>| {
        let mut at = 0;
        while part.get(at)?.is("#") {
            let mut depth = 0;
            at += 1 + part[at + 1..].iter().position(|t| {
                depth += i32::from(t.is("[")) - i32::from(t.is("]"));
                depth == 0
            })? + 1;
        }
        let fields = match part.get(at + 1) {
            Some(t) if t.is("(") => "(..)",
            Some(t) if t.is("{") => " {{ .. }}",
            _ => "",
        };
        Some(format!("{ty}::{}{fields}", part[at].text))
    };
    crate::sugar::split_top(&item.body[open + 1..item.body.len() - 1], ",").iter().filter_map(named).collect()
}

/// Statements that call `emit(nameable, name, value, member, element, kind)` for every value a
/// claim could be about. `emit` is a macro the caller defines.
fn each_value(program: &Program, infos: &[ProcInfo], words: &HashSet<String>) -> String {
    let mut out = String::new();
    let nameable = |name: &str| words.contains(name);
    let scalar = |out: &mut String, expr: &str, value: &str, what: &str| {
        writeln!(out, "        emit!(true, format!(\"{expr}\"), {value}, None, None, {what});").unwrap();
    };
    let array = |out: &mut String, expr: &str, value: &str, what: &str| {
        writeln!(
            out,
            "        for (k, v) in {value}.iter().enumerate().take({ELEMENTS}) {{ emit!(true, format!(\"{expr}\"), v, None, Some(k), {what}); }}"
        )
        .unwrap();
    };
    let structured = |out: &mut String, name: &str, ty: &str, value: &str, what: &str| -> bool {
        let Some(fields) = fields(program, ty) else { return false };
        for (field, is_array) in fields {
            let (expr, value) = (format!("{name}.{field}"), format!("{value}.{field}"));
            if is_array { array(out, &format!("{expr}[{{k}}]"), &value, what) } else { scalar(out, &expr, &format!("&{value}"), what) }
        }
        true
    };
    for s in &program.shared {
        let (name, value) = (&s.name, format!("s.g.{}", s.name));
        match &s.kind {
            SharedKind::Atomic { .. } => scalar(&mut out, name, &format!("&{value}"), "What::Shared"),
            SharedKind::AtomicArray { .. } | SharedKind::Mutex { len: Some(_), .. } => array(&mut out, &element(name, words), &value, "What::Shared"),
            SharedKind::Mutex { inner, len: None } => {
                let ty = render(inner);
                if !structured(&mut out, name, &ty, &value, "What::Shared") {
                    scalar(&mut out, &format!("*{name}"), &format!("&{value}"), "What::Shared");
                }
            }
        }
    }
    for a in &program.auxes {
        let (ty, value) = (render(&a.ty), format!("s.g.{}", a.name));
        if a.ty.first().is_some_and(|t| t.is("[")) {
            array(&mut out, &element(&a.name, words), &value, "What::Aux");
        } else if !structured(&mut out, &a.name, &ty, &value, "What::Aux") {
            scalar(&mut out, &a.name, &format!("&{value}"), "What::Aux");
        }
    }
    for (set, (proc, info)) in program.procs.iter().zip(infos).enumerate() {
        let n = &proc.name;
        writeln!(out, "        for (k, l) in s.{n}.iter().enumerate() {{").unwrap();
        for h in info.hoisted.iter().filter(|h| !h.name.starts_with("__")) {
            if proc.index.as_ref().is_some_and(|(v, _, _)| *v == h.name) {
                continue;
            }
            let (named, expr) = (nameable(&h.name), format!("{n}[{{k}}].{}", h.name));
            let ty = h.ty.split_whitespace().collect::<String>();
            let choices = variants(program, &ty);
            let asked = ["Result<", "Option<"].iter().position(|t| ty.starts_with(t)).map(|k| ["is_ok", "is_some"][k]);
            if let Some(question) = asked {
                writeln!(out, "            ask!({named}, format!(\"{expr}.{question}()\"), format!(\"{expr}\"), l.{}.{question}(), Some(({set}, k)));", h.name).unwrap();
            }
            for choice in &choices {
                writeln!(out, "            ask!({named}, format!(\"matches!({expr}, {choice})\"), format!(\"{expr}\"), matches!(l.{}, {}), Some(({set}, k)));", h.name, choice.replace("{{", "{").replace("}}", "}")).unwrap();
            }
            writeln!(out, "            emit!({named}, format!(\"{expr}\"), &l.{}, Some(({set}, k)), None, What::Local);", h.name).unwrap();
        }
        for label in labels(proc) {
            writeln!(out, "            emit!(true, format!(\"{n}[{{k}}].at({label})\"), &l.at_{label}(), Some(({set}, k)), None, What::Label);").unwrap();
        }
        writeln!(out, "            emit!(true, format!(\"{n}[{{k}}].done()\"), &l.done(), Some(({set}, k)), None, What::Done);\n        }}").unwrap();
    }
    out
}

fn labels(proc: &Proc) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    walk(&proc.body, &mut |s| {
        if let StmtKind::Label(name) = &s.kind {
            if !all.contains(name) && all.len() < 64 {
                all.push(name.clone());
            }
        }
    });
    all
}

/// The `Audited` implementation and the `main` of an audit's checker.
pub fn code(program: &Program, infos: &[ProcInfo], broken: &Broken, words: &HashSet<String>) -> String {
    let (breaks, claims) = (broken.breaks.len(), &broken.claims);
    let mut out = format!("fn {ASK}(number: u32) -> bool {{ danger_rt::audit::broken(number) }}\nfn {TURNED}(number: u32) -> bool {{ danger_rt::audit::turned(number) }}\n{}\nimpl danger_rt::audit::Audited for __TheModel {{\n    fn breaks() -> u32 {{ {breaks} }}\n\n", later(claims));
    let names: String = claims.iter().map(|(number, name)| format!("{number} => Some(\"{name}\"), ")).collect();
    writeln!(out, "    fn claim(number: u32) -> Option<&'static str> {{ match number {{ {names}_ => None }} }}\n").unwrap();
    let sites: String = broken.orderings.iter().map(|(number, site)| format!("{number} => Some({site}), ")).collect();
    writeln!(out, "    fn weaker(number: u32) -> Option<u64> {{ match number {{ {sites}_ => None }} }}\n").unwrap();
    let per_process = |otherwise: &str, body: &dyn Fn(usize) -> String| -> String {
        let mut text = String::new();
        for (k, proc) in program.procs.iter().enumerate() {
            writeln!(
                text,
                "        if pid >= pid::base_{0}() && pid < pid::base_{0}() + pid::count_{0}() {{ {1} }}",
                proc.name,
                body(k)
            )
            .unwrap();
        }
        writeln!(text, "        {otherwise}\n    }}\n").unwrap();
        text
    };
    let local = |k: usize| format!("let l = &s.{0}[pid - pid::base_{0}()];", program.procs[k].name);
    out.push_str("    fn view<H: std::hash::Hasher>(s: &__State, pid: usize, h: &mut H) -> Option<()> {\n        use std::hash::Hash;\n");
    out.push_str(&per_process("None", &|k| {
        let proc = &program.procs[k];
        let mut set = std::collections::BTreeSet::new();
        walk(&proc.body, &mut |s| set.extend(retries(s).into_iter().flatten()));
        let hashes: String = infos[k]
            .hoisted
            .iter()
            .filter(|h| !h.name.starts_with("__danger_") && !h.name.starts_with("__end_"))
            .map(|h| if set.contains(&h.name) { format!(" if !retried_{0}(l.pc, \"{1}\") {{ l.{1}.hash(h); }}", proc.name, h.name) } else { format!(" l.{}.hash(h);", h.name) })
            .collect();
        format!("{} if broken_{}(l.pc) {{ return None; }} l.pc.hash(h);{hashes} return Some(());", local(k), proc.name)
    }));
    out.push_str("    fn place<H: std::hash::Hasher>(s: &__State, pid: usize, h: &mut H) {\n        use std::hash::Hash;\n");
    out.push_str(&per_process("", &|k| format!("{} l.pc.hash(h);", local(k))));
    out.push_str("    fn retry(s: &__State, pid: usize) -> u32 {\n");
    out.push_str(&per_process("0", &|k| format!("{} return retry_{}(l.pc);", local(k), program.procs[k].name)));
    out.push_str("    fn memory<H: std::hash::Hasher>(s: &__State, h: &mut H) {\n        use std::hash::Hash;\n");
    for name in program.shared.iter().map(|s| &s.name).chain(program.auxes.iter().map(|a| &a.name)) {
        writeln!(out, "        s.g.{name}.hash(h);").unwrap();
    }
    if program.procs.iter().any(|p| p.mailbox.is_some()) {
        out.push_str("    }\n\n    fn mail<H: std::hash::Hasher>(s: &__State, h: &mut H) {\n        use std::hash::Hash;\n        s.net.hash(h);\n    }\n\n    fn labels(s: &__State, pid: usize) -> u64 {\n");
    } else {
        out.push_str("    }\n\n    fn mail<H: std::hash::Hasher>(_: &__State, _: &mut H) {}\n\n    fn labels(s: &__State, pid: usize) -> u64 {\n");
    }
    out.push_str(&per_process("0", &|k| {
        let bits: String = labels(&program.procs[k]).iter().enumerate().map(|(b, l)| format!(" | (u64::from(l.at_{l}()) << {b})")).collect();
        format!("{} return 0{bits};", local(k))
    }));
    out.push_str("    fn label_names(pid: usize) -> Vec<&'static str> {\n");
    out.push_str(&per_process("Vec::new()", &|k| format!("return vec!{:?};", labels(&program.procs[k]))));
    out.push_str("    fn bytes(s: &__State) -> usize {\n        std::mem::size_of_val(s)");
    for proc in &program.procs {
        write!(out, " + std::mem::size_of_val(&s.{}[..])", proc.name).unwrap();
    }
    out.push_str("\n    }\n\n");
    let values = each_value(program, infos, words);
    out.push_str("    fn cells(s: &__State) -> Vec<danger_rt::audit::Cell> {\n        use danger_rt::audit::{Anything, Cell, Look, Number, What};\n        let mut all = Vec::new();\n");
    out.push_str("        macro_rules! emit { ($n:expr, $e:expr, $v:expr, $m:expr, $i:expr, $w:expr) => { { let expr = $e; all.push(Cell { nameable: $n, of: expr.clone(), expr, ty: (&Look($v)).ty(), coded: (&Look($v)).coded(), member: $m, element: $i, what: $w }) } } }\n");
    out.push_str("        #[allow(unused_macros)]\n        macro_rules! ask { ($n:expr, $e:expr, $of:expr, $v:expr, $m:expr) => { all.push(Cell { nameable: $n, of: $of, expr: $e, ty: \"bool\", coded: false, member: $m, element: None, what: What::Local }) } }\n");
    write!(out, "{values}        all\n    }}\n\n    fn values(s: &__State, out: &mut Vec<i64>) {{\n        use danger_rt::audit::{{Anything, Look, Number}};\n").unwrap();
    out.push_str("        macro_rules! emit { ($n:expr, $e:expr, $v:expr, $m:expr, $i:expr, $w:expr) => { out.push((&Look($v)).look()) } }\n");
    out.push_str("        #[allow(unused_macros)]\n        macro_rules! ask { ($n:expr, $e:expr, $of:expr, $v:expr, $m:expr) => { out.push(i64::from($v)) } }\n");
    write!(out, "{values}    }}\n\n    fn params() -> Vec<(&'static str, &'static str, i64)> {{\n        use danger_rt::audit::{{Anything, Look, Number}};\n        vec![").unwrap();
    for p in &program.params {
        write!(out, "(\"{0}\", (&Look(&{0})).ty(), (&Look(&{0})).look()), ", p.name).unwrap();
    }
    out.push_str("]\n    }\n\n    fn parts() -> Option<Box<dyn danger_rt::check::packed::Parts<__State>>> {\n        Some(Box::new(__Snapshots::default()))\n    }\n}\n\n#[cfg(not(danger_quick))]\nuse danger_rt::audit::run as __audit;\n#[cfg(danger_quick)]\nuse danger_rt::check::erased::audit as __audit;\n\nfn main() {\n    __audit::<__TheModel>();\n}\n");
    out
}
