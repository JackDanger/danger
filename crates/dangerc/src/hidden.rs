//! Refuses a model that keeps state where neither the local checker nor a proof looks.
//!
//! Both know a model's `shared` and `aux` state and its processes' locals. A `static` that Rust code
//! changes is in none of them, so its values would neither be told apart nor interleave.
use std::collections::BTreeSet;

use crate::ast::{walk, Only, Program, RustItem};
use crate::diag::{Error, Result};
use crate::lexer::{lex, Token};

/// Types that nobody can change through a shared reference, if that holds for their arguments.
const FIXED: &[&str] = &[
    "bool", "char", "str", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64", "Option", "Result",
    "String", "Vec", "Box", "BTreeMap", "BTreeSet", "VecDeque", "Duration", "LazyLock", "PhantomData", "fn",
];

/// Fails at the first `static` of the model that can change.
pub fn refuse(program: &Program) -> Result<()> {
    for item in &program.rust_items {
        scan(program, &item.body)?;
        if let Some(source) = &item.module_source {
            let line = item.body.first().map_or(0, |t| t.line);
            let here = |e: Error| Error::at(line, format!("in `mod {}`: {}", item.name.as_deref().unwrap_or("_"), e.message));
            scan(program, &lex(source).map_err(here)?).map_err(here)?;
        }
    }
    let mut found = Ok(());
    for p in &program.procs {
        walk(&p.body, &mut |s| {
            for tokens in s.tokens() {
                if found.is_ok() {
                    found = scan(program, tokens);
                }
            }
        });
    }
    found?;
    check_fs_channel(program)
}

const FS_WRITES: &[&str] = &[
    "write",
    "create_dir",
    "create_dir_all",
    "rename",
    "copy",
    "hard_link",
    "remove_file",
    "remove_dir",
    "remove_dir_all",
    "set_permissions",
];

const FS_READS: &[&str] = &[
    "read",
    "read_to_string",
    "read_dir",
    "metadata",
    "symlink_metadata",
    "exists",
    "read_link",
    "canonicalize",
];

#[derive(Default)]
struct FsImports {
    wildcard: bool,
    writes: BTreeSet<String>,
    reads: BTreeSet<String>,
}

fn collect_fs_imports(tokens: &[Token], imports: &mut FsImports) {
    let mut k = 0;
    while k < tokens.len() {
        if !tokens[k].is("use") {
            k += 1;
            continue;
        }
        let end = (k + 1..tokens.len()).find(|&j| tokens[j].is(";")).unwrap_or(tokens.len());
        let stmt = &tokens[k + 1..end];
        if let Some(fs_at) = stmt.iter().position(|t| t.is("fs")) {
            let after = &stmt[fs_at + 1..];
            if after.first().is_some_and(|t| t.is("::")) {
                let tail = &after[1..];
                match tail {
                    [star] if star.is("*") => imports.wildcard = true,
                    [open, inner @ .., close] if open.is("{") && close.is("}") => {
                        for part in inner.split(|t| t.is(",")) {
                            if part.first().is_some_and(|t| t.is("*")) {
                                imports.wildcard = true;
                                continue;
                            }
                            let Some(orig) = part.first().filter(|t| t.is_ident()) else { continue };
                            let local = match part {
                                [_, as_kw, alias] if as_kw.is("as") && alias.is_ident() => &alias.text,
                                _ => &orig.text,
                            };
                            if FS_WRITES.contains(&orig.text.as_str()) {
                                imports.writes.insert(local.clone());
                            }
                            if FS_READS.contains(&orig.text.as_str()) {
                                imports.reads.insert(local.clone());
                            }
                        }
                    }
                    [orig] if orig.is_ident() => {
                        if FS_WRITES.contains(&orig.text.as_str()) {
                            imports.writes.insert(orig.text.clone());
                        }
                        if FS_READS.contains(&orig.text.as_str()) {
                            imports.reads.insert(orig.text.clone());
                        }
                    }
                    [orig, as_kw, alias] if orig.is_ident() && as_kw.is("as") && alias.is_ident() => {
                        if FS_WRITES.contains(&orig.text.as_str()) {
                            imports.writes.insert(alias.text.clone());
                        }
                        if FS_READS.contains(&orig.text.as_str()) {
                            imports.reads.insert(alias.text.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        k = end + 1;
    }
}

fn is_non_false_call(tokens: &[Token], open: usize) -> bool {
    !tokens.get(open + 1).is_some_and(|t| t.is("false"))
}

fn scan_fs_ops(
    tokens: &[Token],
    imports: &FsImports,
    write_site: &mut Option<(u32, String)>,
    read_site: &mut Option<(u32, String)>,
) {
    let mut local = FsImports {
        wildcard: imports.wildcard,
        writes: imports.writes.clone(),
        reads: imports.reads.clone(),
    };
    collect_fs_imports(tokens, &mut local);

    let mut has_open_options = false;
    let mut has_path_new = false;
    for k in 0..tokens.len() {
        let t = &tokens[k];
        if t.is("OpenOptions") && tokens.get(k + 1).is_some_and(|n| n.is("::")) && tokens.get(k + 2).is_some_and(|n| n.is("new")) && tokens.get(k + 3).is_some_and(|n| n.is("(")) {
            has_open_options = true;
        }
        if t.is("Path") && tokens.get(k + 1).is_some_and(|n| n.is("::")) && tokens.get(k + 2).is_some_and(|n| n.is("new")) && tokens.get(k + 3).is_some_and(|n| n.is("(")) {
            has_path_new = true;
        }
        let is_call = tokens.get(k + 1).is_some_and(|n| n.is("("));
        let prev = k.checked_sub(1).and_then(|j| tokens.get(j));
        if is_call && !prev.is_some_and(|p| p.is(".") || p.is("::")) {
            let name = t.text.as_str();
            let is_w = local.writes.contains(name) || (local.wildcard && FS_WRITES.contains(&name));
            let is_r = local.reads.contains(name) || (local.wildcard && FS_READS.contains(&name));
            if is_w && write_site.is_none() {
                *write_site = Some((t.line, format!("fs::{name}")));
            }
            if is_r && read_site.is_none() {
                *read_site = Some((t.line, format!("fs::{name}")));
            }
        }
        if let (Some(colons), Some(op), Some(open)) = (tokens.get(k + 1), tokens.get(k + 2), tokens.get(k + 3)) {
            if colons.is("::") && op.is_ident() && open.is("(") {
                if t.is("fs") {
                    if FS_WRITES.contains(&op.text.as_str()) && write_site.is_none() {
                        *write_site = Some((op.line, format!("fs::{}", op.text)));
                    }
                    if FS_READS.contains(&op.text.as_str()) && read_site.is_none() {
                        *read_site = Some((op.line, format!("fs::{}", op.text)));
                    }
                } else if t.is("File") {
                    if matches!(op.text.as_str(), "create" | "create_new" | "options") && write_site.is_none() {
                        *write_site = Some((op.line, format!("File::{}", op.text)));
                    }
                    if op.text == "open" && read_site.is_none() {
                        *read_site = Some((op.line, "File::open".to_owned()));
                    }
                }
            }
        }
    }
    if has_open_options {
        for k in 0..tokens.len().saturating_sub(2) {
            if tokens[k].is(".") && tokens[k + 2].is("(") && is_non_false_call(tokens, k + 2) {
                let method = tokens[k + 1].text.as_str();
                if matches!(method, "write" | "create" | "create_new" | "append" | "truncate") && write_site.is_none() {
                    *write_site = Some((tokens[k + 1].line, format!("OpenOptions::{method}")));
                }
                if method == "read" && read_site.is_none() {
                    *read_site = Some((tokens[k + 1].line, "OpenOptions::read".to_owned()));
                }
            }
        }
    }
    if has_path_new {
        for k in 0..tokens.len().saturating_sub(2) {
            if tokens[k].is(".") && tokens[k + 2].is("(") {
                let method = tokens[k + 1].text.as_str();
                if matches!(method, "exists" | "is_file" | "is_dir" | "metadata") && read_site.is_none() {
                    *read_site = Some((tokens[k + 1].line, format!("Path::{method}")));
                }
            }
        }
    }
}

fn collect_idents(tokens: &[Token], out: &mut BTreeSet<String>) -> bool {
    let mut grew = false;
    for t in tokens {
        if t.is_ident() && out.insert(t.text.clone()) {
            grew = true;
        }
    }
    grew
}

fn check_fs_channel(program: &Program) -> Result<()> {
    let mut imports = FsImports::default();
    let mut mod_tokens: Vec<(usize, Vec<Token>)> = Vec::new();
    for (idx, item) in program.rust_items.iter().enumerate() {
        if item.only == Some(Only::Native) {
            continue;
        }
        collect_fs_imports(&item.body, &mut imports);
        if let Some(source) = &item.module_source {
            let line = item.body.first().map_or(0, |t| t.line);
            let here = |e: Error| Error::at(line, format!("in `mod {}`: {}", item.name.as_deref().unwrap_or("_"), e.message));
            let toks = lex(source).map_err(here)?;
            collect_fs_imports(&toks, &mut imports);
            mod_tokens.push((idx, toks));
        }
    }

    let mut reachable: BTreeSet<String> = BTreeSet::new();
    for p in &program.procs {
        walk(&p.body, &mut |s| {
            for tokens in s.tokens() {
                collect_idents(tokens, &mut reachable);
            }
        });
    }
    for claim in program
        .invariants
        .iter()
        .chain(&program.lemmas)
        .chain(&program.transitions)
        .chain(&program.covers)
    {
        collect_idents(&claim.expr, &mut reachable);
    }
    for prop in &program.properties {
        for part in prop.formula.parts() {
            collect_idents(part, &mut reachable);
        }
    }
    for r in &program.refinements {
        for (_, expr) in &r.fields {
            collect_idents(expr, &mut reachable);
        }
    }
    for spec in &program.specs {
        for v in &spec.vars {
            collect_idents(&v.init, &mut reachable);
        }
        for a in &spec.actions {
            if let Some(g) = &a.guard {
                collect_idents(g, &mut reachable);
            }
            collect_idents(&a.body, &mut reachable);
        }
        for c in spec.invariants.iter().chain(&spec.lemmas).chain(&spec.covers) {
            collect_idents(&c.expr, &mut reachable);
        }
        for prop in &spec.properties {
            for part in prop.formula.parts() {
                collect_idents(part, &mut reachable);
            }
        }
    }

    let mut reached_items = vec![false; program.rust_items.len()];
    loop {
        let mut grew = false;
        for (idx, item) in program.rust_items.iter().enumerate() {
            if item.only == Some(Only::Native) || reached_items[idx] {
                continue;
            }
            let hit = item.name.as_deref().is_some_and(|n| reachable.contains(n))
                || (item.keyword == "impl"
                    && item
                        .body
                        .iter()
                        .take_while(|t| !t.is("{"))
                        .any(|t| t.is_ident() && reachable.contains(&t.text)));
            if hit {
                reached_items[idx] = true;
                grew |= collect_idents(&item.body, &mut reachable);
                if let Some((_, toks)) = mod_tokens.iter().find(|(i, _)| *i == idx) {
                    grew |= collect_idents(toks, &mut reachable);
                }
            }
        }
        if !grew {
            break;
        }
    }

    let mut write_site: Option<(u32, String)> = None;
    let mut read_site: Option<(u32, String)> = None;
    for (idx, item) in program.rust_items.iter().enumerate() {
        if item.only == Some(Only::Native) || !reached_items[idx] {
            continue;
        }
        scan_fs_ops(&item.body, &imports, &mut write_site, &mut read_site);
    }
    for (idx, toks) in &mod_tokens {
        if reached_items[*idx] {
            scan_fs_ops(toks, &imports, &mut write_site, &mut read_site);
        }
    }
    for p in &program.procs {
        walk(&p.body, &mut |s| {
            for tokens in s.tokens() {
                scan_fs_ops(tokens, &imports, &mut write_site, &mut read_site);
            }
        });
    }

    if let (Some((w_line, w_op)), Some((r_line, r_op))) = (write_site, read_site) {
        return Err(Error::at(
            w_line,
            format!(
                "filesystem I/O ({w_op} at line {w_line} and {r_op} at line {r_line}) may pass hidden state between steps that this check cannot see: declare it `shared`"
            ),
        ));
    }
    Ok(())
}

fn scan(program: &Program, tokens: &[Token]) -> Result<()> {
    for (k, t) in tokens.iter().enumerate() {
        let next = |n: usize| tokens.get(k + n);
        let changes = if t.is("thread_local") {
            Some("a thread-local value")
        } else if t.is("include") && next(1).is_some_and(|n| n.is("!")) {
            Some("what `include!` brings in")
        } else if t.is("static") && next(1).is_some_and(|n| n.is("mut")) {
            Some("a `static mut`")
        } else if t.is("static") && next(2).is_some_and(|n| n.is(":")) {
            let ty = &tokens[k + 3..];
            let end = ty.iter().position(|t| t.is("=")).unwrap_or(ty.len());
            (!is_fixed(program, &ty[..end], &mut BTreeSet::new())).then_some("a `static` that can change")
        } else if t.is("static") {
            Some("a `static` that a macro writes")
        } else {
            None
        };
        if let Some(what) = changes {
            return Err(Error::at(t.line, format!("{what} may be state that this check cannot see: declare it `shared`")));
        }
    }
    Ok(())
}

/// Whether each type that `ty` names is known to be fixed.
fn is_fixed<'p>(program: &'p Program, ty: &'p [Token], seen: &mut BTreeSet<&'p str>) -> bool {
    ty.iter().enumerate().all(|(k, t)| {
        let leads = ty.get(k + 1).is_some_and(|n| n.is("::"));
        if !t.is_ident() || leads || t.is("const") || FIXED.iter().any(|f| t.is(f)) {
            return true;
        }
        let Some(item) = program.rust_items.iter().find(|i| i.name.as_deref() == Some(&t.text)) else { return false };
        match item.keyword.as_str() {
            "const" => true,
            "struct" | "enum" | "type" => !seen.insert(&t.text) || holds_fixed(program, item, seen),
            _ => false,
        }
    })
}

/// The same for the fields of a type.
fn holds_fixed<'p>(program: &'p Program, item: &'p RustItem, seen: &mut BTreeSet<&'p str>) -> bool {
    let body = &item.body;
    let name = body.iter().position(|t| item.name.as_deref() == Some(&t.text)).map_or(0, |k| k + 1);
    let open = body[name..].iter().position(|t| ["{", "(", "=", ";"].iter().any(|p| t.is(p))).map_or(body.len(), |k| name + k);
    let own: BTreeSet<&str> = body[name..open].iter().filter(|t| t.is_ident()).map(|t| t.text.as_str()).collect();
    let mut depth = 0;
    (open..body.len()).all(|k| {
        let t = &body[k];
        depth += i32::from(["{", "(", "["].iter().any(|p| t.is(p))) - i32::from(["}", ")", "]"].iter().any(|p| t.is(p)));
        let names = body.get(k + 1).is_some_and(|n| n.is(":")) || item.keyword == "enum" && depth == 1;
        let word = ["pub", "crate", "super", "self", "in"].iter().any(|w| t.is(w));
        names || word || own.contains(t.text.as_str()) || is_fixed(program, &body[k..body.len().min(k + if body.get(k + 1).is_some_and(|n| n.is("::")) { 2 } else { 1 })], seen)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn refused(items: &str, body: &str) -> Option<String> {
        let source = format!("{items}\nshared x: u8 = 0;\nproc p {{ {body} store x = 1; }}\ninvariant c: x < 2;\n");
        refuse(&crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap()).err().map(|e| e.message)
    }

    #[test]
    fn a_static_that_rust_code_can_change_is_refused() {
        for items in [
            "static M: std::sync::Mutex<u8> = std::sync::Mutex::new(0);",
            "static A: AtomicU8 = AtomicU8::new(0);\nfn next() -> u8 { A.fetch_add(1, SeqCst) }",
            "static A: [std::sync::atomic::AtomicU8; 2] = [const { AtomicU8::new(0) }; 2];",
            "static mut N: u8 = 0;",
            "static C: std::sync::OnceLock<u8> = std::sync::OnceLock::new();",
            "static L: LazyLock<Mutex<u8>> = LazyLock::new(|| Mutex::new(0));",
            "struct Gate { pub open: Cell<bool> }\nstatic G: Gate = Gate { open: Cell::new(false) };",
            "struct Gate(Cell<bool>);\nstatic G: Gate = Gate(Cell::new(false));",
            "enum Gate { Cell, Open(std::cell::Cell<bool>) }\nstatic G: Gate = Gate::Cell;",
            "type Gate = AtomicBool;\nstatic G: Gate = Gate::new(false);",
            "struct Wrap<T>(T);\nstatic G: Wrap<Cell<u8>> = Wrap(Cell::new(0));",
            "static G: Unknown = Unknown;",
            "fn next() -> u8 { static N: AtomicU8 = AtomicU8::new(0); N.fetch_add(1, SeqCst) }",
            "mod k { macro_rules! mk { ($n:ident) => { static $n: AtomicU8 = AtomicU8::new(0); } } mk!(M); }",
            "fn cell() -> u8 { macro_rules! mk { ($n:ident) => { static $n: AtomicU8 = AtomicU8::new(0); } } mk!(M); 0 }",
            "mod k { macro_rules! mk { ($($t:tt)*) => { $($t)* } } mk!(static M: AtomicU8 = AtomicU8::new(0);); }",
            "mod k { macro_rules! mk { ($s:tt $n:ident) => { $s $n: AtomicU8 = AtomicU8::new(0); } } mk!(static M); }",
            "mod k { macro_rules! mk { ($t:ty) => { static M: $t = <$t>::new(0); } } mk!(AtomicU8); }",
            "mod k { include!(\"k.rs\"); }",
            "fn next() -> u8 { thread_local! { static N: Cell<u8> = Cell::new(0); } 0 }",
        ] {
            let why = refused(items, "").unwrap_or_else(|| panic!("{items}"));
            assert!(why.ends_with("declare it `shared`"), "{why}");
        }
        assert!(refused("", "{ static mut N: u8 = 0; }").is_some());
    }

    #[test]
    fn a_module_in_a_file_of_its_own_is_read_too() {
        let source = "mod gate;\nshared x: u8 = 0;\nproc p { store x = gate::get(); }\ninvariant c: x < 2;\n";
        let mut program = crate::parser::parse(lex(source).unwrap()).unwrap();
        for (text, fine) in [("static A: AtomicU8 = AtomicU8::new(0);", false), ("static T: [u8; 2] = [1, 2];", true), ("pub fn get() -> u8 { 1 }", true)] {
            program.rust_items[0].module_source = Some(text.to_owned());
            assert_eq!(refuse(&program).is_ok(), fine, "{text}");
        }
    }

    #[test]
    fn a_static_that_stays_as_it_is_is_no_state() {
        for items in [
            "const N: usize = 2;\nstatic TABLE: [u8; N] = [1, 2];",
            "static NAMES: &'static [&'static str] = &[\"a\"];",
            "struct Node { next: Option<&'static Node>, value: u8 }\nstatic HEAD: Node = Node { next: None, value: 1 };",
            "enum Kind { Cell, Many(u8) }\nstatic K: Kind = Kind::Cell;",
            "struct Wrap<T> { inner: T }\nstatic W: Wrap<u8> = Wrap { inner: 1 };",
            "static WAIT: std::time::Duration = std::time::Duration::from_secs(1);",
            "fn name() -> &'static str { \"static\" }",
        ] {
            assert_eq!(refused(items, ""), None, "{items}");
        }
    }

    #[test]
    fn a_file_written_and_read_is_refused_in_either_order() {
        let w = "fn set(v: u8) { let _ = std::fs::write(\"f\", [v]); }";
        let r = "fn count() -> u8 { std::fs::read(\"f\").map(|b| b.len() as u8).unwrap_or(0) }";
        assert!(refused(&format!("{w}\n{r}"), "set(3); let n = count();").unwrap().contains("hidden state"));
        assert!(refused(&format!("{r}\n{w}"), "let n = count(); set(3);").unwrap().contains("hidden state"));

        let imported = "use std::fs::{write, read};\nfn set(v: u8) { let _ = write(\"f\", [v]); }\nfn count() -> u8 { read(\"f\").map(|b| b.len() as u8).unwrap_or(0) }";
        assert!(refused(imported, "set(3); let _ = count();").unwrap().contains("hidden state"));
        assert_eq!(refused(&format!("{w}\n{r}"), "let _ = count();"), None);

        let opts = "use std::fs::OpenOptions;\nfn rw() { let _ = OpenOptions::new().create(true).write(true).read(true).open(\"f\"); }";
        assert!(refused(opts, "rw();").unwrap().contains("hidden state"));

        let log_only = "use std::fs::OpenOptions;\nfn log_it() { let _ = OpenOptions::new().create(true).append(true).open(\"log\"); }";
        assert_eq!(refused(log_only, ""), None);

        let read_only = "fn cfg() -> u8 { std::fs::read_to_string(\"cfg\").map(|s| s.len() as u8).unwrap_or(0) }";
        assert_eq!(refused(read_only, ""), None);

        let fmt_macro = "use std::fmt::Write;\nfn fmt_it() -> String { let mut s = String::new(); let _ = write!(&mut s, \"ok\"); s }\nfn cfg() -> u8 { std::fs::read(\"cfg\").map(|b| b.len() as u8).unwrap_or(0) }";
        assert_eq!(refused(fmt_macro, ""), None);

        let native_io = "#[native]\nfn set(v: u8) { let _ = std::fs::write(\"f\", [v]); }\n#[native]\nfn count() -> u8 { std::fs::read(\"f\").map(|b| b.len() as u8).unwrap_or(0) }";
        assert_eq!(refused(native_io, ""), None);
    }
}
