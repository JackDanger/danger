//! Refuses a model that keeps state where neither the local checker nor a proof looks.
//!
//! Both know a model's `shared` and `aux` state and its processes' locals. A `static` that Rust code
//! changes is in none of them, so its values would neither be told apart nor interleave.
use std::collections::BTreeSet;

use crate::ast::{walk, Program, RustItem};
use crate::diag::{Error, Result};
use crate::lexer::{lex, Token};

/// Types that nobody can change through a shared reference, if that holds for their arguments.
const FIXED: &[&str] = &[
    "bool",
    "char",
    "str",
    "u8",
    "u16",
    "u32",
    "u64",
    "u128",
    "usize",
    "i8",
    "i16",
    "i32",
    "i64",
    "i128",
    "isize",
    "f32",
    "f64",
    "Option",
    "Result",
    "String",
    "Vec",
    "Box",
    "BTreeMap",
    "BTreeSet",
    "VecDeque",
    "Duration",
    "LazyLock",
    "PhantomData",
    "fn",
];

/// Fails at the first `static` of the model that can change.
pub fn refuse(program: &Program) -> Result<()> {
    for item in &program.rust_items {
        scan(program, &item.body)?;
        if let Some(source) = &item.module_source {
            let line = item.body.first().map_or(0, |t| t.line);
            let here = |e: Error| {
                Error::at(
                    line,
                    format!(
                        "in `mod {}`: {}",
                        item.name.as_deref().unwrap_or("_"),
                        e.message
                    ),
                )
            };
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
    found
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
            (!is_fixed(program, &ty[..end], &mut BTreeSet::new()))
                .then_some("a `static` that can change")
        } else if t.is("static") {
            Some("a `static` that a macro writes")
        } else {
            None
        };
        if let Some(what) = changes {
            return Err(Error::at(
                t.line,
                format!("{what} may be state that this check cannot see: declare it `shared`"),
            ));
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
        let Some(item) = program
            .rust_items
            .iter()
            .find(|i| i.name.as_deref() == Some(&t.text))
        else {
            return false;
        };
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
    let name = body
        .iter()
        .position(|t| item.name.as_deref() == Some(&t.text))
        .map_or(0, |k| k + 1);
    let open = body[name..]
        .iter()
        .position(|t| ["{", "(", "=", ";"].iter().any(|p| t.is(p)))
        .map_or(body.len(), |k| name + k);
    let own: BTreeSet<&str> = body[name..open]
        .iter()
        .filter(|t| t.is_ident())
        .map(|t| t.text.as_str())
        .collect();
    let mut depth = 0;
    (open..body.len()).all(|k| {
        let t = &body[k];
        depth += i32::from(["{", "(", "["].iter().any(|p| t.is(p)))
            - i32::from(["}", ")", "]"].iter().any(|p| t.is(p)));
        let names =
            body.get(k + 1).is_some_and(|n| n.is(":")) || item.keyword == "enum" && depth == 1;
        let word = ["pub", "crate", "super", "self", "in"]
            .iter()
            .any(|w| t.is(w));
        names
            || word
            || own.contains(t.text.as_str())
            || is_fixed(
                program,
                &body[k..body.len().min(
                    k + if body.get(k + 1).is_some_and(|n| n.is("::")) {
                        2
                    } else {
                        1
                    },
                )],
                seen,
            )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn refused(items: &str, body: &str) -> Option<String> {
        let source = format!(
            "{items}\nshared x: u8 = 0;\nproc p {{ {body} store x = 1; }}\ninvariant c: x < 2;\n"
        );
        refuse(&crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap())
            .err()
            .map(|e| e.message)
    }

    #[test]
    fn a_static_that_rust_code_can_change_is_refused() {
        for items in [
            "static M: std::sync::Mutex<u8> = std::sync::Mutex::new(0);",
            "static A: AtomicU8 = AtomicU8::new(0);",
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
        for (text, fine) in [
            ("static A: AtomicU8 = AtomicU8::new(0);", false),
            ("static T: [u8; 2] = [1, 2];", true),
            ("pub fn get() -> u8 { 1 }", true),
        ] {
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
}
