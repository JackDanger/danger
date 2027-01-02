use std::path::PathBuf;

use super::super::host::MacroDef;
use super::*;

fn scope() -> Scope {
    let derive = |name: &str, helpers: &[&str]| MacroDef {
        kind: MacroKind::Derive,
        name: name.to_string(),
        function: name.to_lowercase(),
        helpers: helpers.iter().map(|helper| helper.to_string()).collect(),
    };
    let mut scope = Scope::default();
    scope.reach.insert("serde".to_string(), vec![(1, "serde_derive".to_string())]);
    scope.reach.insert("thiserror".to_string(), vec![(1, "thiserror_impl".to_string())]);
    scope.reach.insert("snafu".to_string(), vec![(1, "snafu_derive".to_string())]);
    scope.definitions.insert("serde_derive".to_string(), vec![derive("Serialize", &["serde"]), derive("Deserialize", &["serde"])]);
    scope.definitions.insert("thiserror_impl".to_string(), vec![derive("Error", &["error", "from", "source"])]);
    scope.definitions.insert("snafu_derive".to_string(), vec![derive("Error", &[])]);
    scope.cfg.features.push("std".to_string());
    scope
}

fn imports(text: &str) -> Imports {
    Imports::of(&Tokens::lex(text).unwrap())
}

#[test]
fn resolves_through_paths_and_imports() {
    let scope = scope();
    let file = imports("use serde::{Serialize, de::{self, Deserialize as De}};\nuse thiserror::*;\nmacro_rules! local { () => {} }");
    let found = scope.resolve(MacroKind::Derive, &["Serialize"], &file).unwrap().unwrap();
    assert_eq!(found.package, "serde_derive");
    assert_eq!(scope.resolve(MacroKind::Derive, &["De"], &file).unwrap().unwrap().definition.name, "Deserialize");
    assert_eq!(scope.resolve(MacroKind::Derive, &["Error"], &file).unwrap().unwrap().package, "thiserror_impl");
    assert_eq!(scope.resolve(MacroKind::Derive, &["", "snafu", "Error"], &file).unwrap().unwrap().package, "snafu_derive");
    assert_eq!(scope.resolve(MacroKind::Derive, &["Debug"], &file).unwrap(), None);
    assert_eq!(scope.resolve(MacroKind::Derive, &["crate", "Serialize"], &file).unwrap(), None);
    assert_eq!(scope.resolve(MacroKind::Bang, &["local"], &file).unwrap(), None);
    let both = imports("use thiserror::*;\nuse snafu::*;");
    assert!(scope.resolve(MacroKind::Derive, &["Error"], &both).is_err());
}

#[test]
fn configures_a_derive_input() {
    let cfg = scope().cfg;
    let item = "#[cfg_attr(feature = \"std\", serde(rename = \"b\"))]\n#[cfg_attr(feature = \"alloc\", serde(skip))]\nstruct A {\n    #[cfg(feature = \"alloc\")]\n    v: Vec<u8>,\n    #[cfg(feature = \"std\")] x: u8,\n    y: (u8, u16),\n}";
    let configured = configure(item, &cfg).unwrap();
    assert!(configured.contains("#[serde(rename = \"b\")]"));
    assert!(!configured.contains("skip"));
    assert!(!configured.contains("Vec<u8>"));
    assert!(configured.contains("x: u8"));
    assert!(configured.contains("y: (u8, u16)"));
}

#[test]
fn strips_derives_and_helpers() {
    let item = "#[derive(Debug, serde::Serialize, Clone)]\n#[serde(rename_all = \"x\")]\nstruct A { #[serde(skip)] #[doc = \"kept\"] a: u8 }";
    let kept = without_derives(item, Some(&[vec!["serde".to_string(), "Serialize".to_string()]][..])).unwrap();
    assert!(kept.starts_with("#[derive(Debug, Clone)]"));
    let stripped = strip_helpers(&kept, &["serde".to_string()]).unwrap();
    assert!(!stripped.contains("serde"));
    assert!(stripped.contains("#[doc = \"kept\"]"));
    assert!(!without_derives(item, None).unwrap().contains("derive"));
}

#[test]
fn finds_items_and_out_dir_paths() {
    let tokens = Tokens::lex("pub(crate) const fn f() -> [u8; 2] { [0; 2] } struct T(u8); m! { a } n!(b); x").unwrap();
    let f_end = item_end(&tokens, 0).unwrap();
    assert_eq!(tokens.spelling(f_end), "}");
    let t_end = item_end(&tokens, f_end + 1).unwrap();
    assert_eq!(tokens.spelling(t_end), ";");
    let m_end = item_end(&tokens, t_end + 1).unwrap();
    assert_eq!(tokens.spelling(m_end), "}");
    let n_end = item_end(&tokens, m_end + 1).unwrap();
    assert_eq!(tokens.spelling(n_end), ";");
    assert_eq!(item_end(&tokens, n_end + 1), None);
    let call = Tokens::lex("concat!(env!(\"OUT_DIR\"), \"/gen\", \".rs\")").unwrap();
    assert_eq!(out_dir_suffix(&call, 0, call.len()).as_deref(), Some("/gen.rs"));
    assert_eq!(relative_path(Path::new("/p/src/a"), Path::new("/p/src/__danger_out/x.bin")), "../__danger_out/x.bin");
    assert_eq!(unquote("r#\"a\"#").as_deref(), Some("a"));
}

#[test]
fn splices_includes_inside_macro_rules_bodies() {
    let root = std::env::temp_dir().join(format!("danger-rewrite-macro-include-{}", std::process::id()));
    let src = root.join("src");
    let out_orig = root.join("out_orig");
    let out_copy = src.join(OUT_COPY);
    std::fs::create_dir_all(&src).unwrap();
    std::fs::create_dir_all(&out_orig).unwrap();
    std::fs::create_dir_all(&out_copy).unwrap();
    std::fs::write(
        out_orig.join("private.rs"),
        "#[doc(hidden)]\npub mod __private228 {\n    pub use crate::private::*;\n}\n",
    )
    .unwrap();
    std::fs::write(src.join("extra.rs"), "pub const EXTRA: u32 = 7;\n").unwrap();
    std::fs::write(src.join("captures.rs"), "let _ = $x;\n").unwrap();

    let scope = Scope {
        out_dir: Some((out_orig.clone(), out_copy.clone())),
        ..Scope::default()
    };
    let macros = HashMap::new();
    let mut expanders = HashMap::new();
    let mut rewriter = Rewriter { scope: &scope, macros: &macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new(), expansion_cache: None };

    let input = r#"macro_rules! crate_root {
    (include!("extra.rs")) => {
        // Matcher must not be rewritten, transcriber is rewritten.
        const S: &str = include_str!(concat!(env!("OUT_DIR"), "/data.txt"));
        include!("extra.rs");
    };
    ($p:expr) => {
        include!($p);
        include!("missing_conditional.rs");
    };
    ($x:ident) => {
        include!("captures.rs");
    };
    () => {
        macro_rules! tri {
            ($expr:expr) => { $expr };
        }
        pub mod __private {}
        include!(concat!(env!("OUT_DIR"), "/private.rs"));
    };
}
"#;
    let rewritten = rewriter.file(input, &src).unwrap();
    assert!(rewritten.contains("(include!(\"extra.rs\")) =>"), "matcher was altered:\n{rewritten}");
    assert!(rewritten.contains("pub mod __private228"), "OUT_DIR include was not spliced:\n{rewritten}");
    assert!(!rewritten.contains("}\n;"), "stray semicolon after spliced item:\n{rewritten}");
    assert!(!rewritten.contains("include!(concat!(env!(\"OUT_DIR\"), \"/private.rs\"))"), "include remained:\n{rewritten}");
    assert!(rewritten.contains("pub const EXTRA: u32 = 7;"), "literal include was not spliced:\n{rewritten}");
    assert!(rewritten.contains("include_str!(\"__danger_out/data.txt\")"), "include_str OUT_DIR not rewritten:\n{rewritten}");
    assert!(rewritten.contains("include!($p);"), "metavariable include was altered:\n{rewritten}");
    assert!(rewritten.contains("include!(\"missing_conditional.rs\");"), "missing macro include failed:\n{rewritten}");
    assert!(rewritten.contains("include!(\"captures.rs\");"), "metavariable-capturing include should be skipped:\n{rewritten}");

    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn an_include_after_the_doc_of_its_file_is_of_items() {
    let root = std::env::temp_dir().join(format!("danger-rewrite-doc-include-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(root.join("items.rs"), "#[inline]\npub fn nine() -> u8 { 9 }\n").unwrap();
    std::fs::write(root.join("value.rs"), "1 + 2\n").unwrap();
    let (scope, macros, mut expanders) = (Scope::default(), HashMap::new(), HashMap::new());
    let mut rewriter = Rewriter { scope: &scope, macros: &macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new(), expansion_cache: None };
    let rewritten = rewriter.file("//! What the file is.\n//! It has more lines.\n\ninclude!(\"items.rs\");\nconst N: u8 = include!(\"value.rs\") * 3;\n", &root).unwrap();
    std::fs::remove_dir_all(&root).unwrap();
    assert!(!rewritten.contains("(#[inline]") && rewritten.contains("pub fn nine()"), "{rewritten}");
    assert!(rewritten.contains("(1 + 2") && !rewritten.contains("include!"), "{rewritten}");
}

#[test]
fn strips_proc_macro_extern_crate_and_use_reexports() {
    let mut scope = Scope::default();
    scope.reach.insert("serde_derive".to_string(), vec![(0, "serde_derive-1".to_string())]);
    scope.reach.insert("async_trait".to_string(), vec![(0, "async_trait-0.1".to_string())]);
    scope.reach.insert("der_derive".to_string(), vec![(0, "der_derive-0.7".to_string())]);
    scope.reach.insert("serde_core".to_string(), vec![(1, "serde_derive-1".to_string())]);
    scope.cfg.features.push("derive".to_string());
    let macros = HashMap::new();
    let mut expanders = HashMap::new();
    let mut rewriter = Rewriter { scope: &scope, macros: &macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new(), expansion_cache: None };

    let input = r#"#[cfg(feature = "serde_derive")]
extern crate serde_derive;

#[cfg(feature = "serde_derive")]
#[cfg_attr(docsrs, doc(cfg(feature = "derive")))]
pub use serde_derive::{Deserialize, Serialize};

#[cfg(feature = "derive")]
pub use der_derive::{Choice, Enumerated, Sequence};

use ::serde_derive::Serialize as _;
use super::{async_trait, Bytes, HttpClient};
pub use serde_core::{Deserialize, Serialize};
"#;
    let rewritten = rewriter.file(input, Path::new(".")).unwrap();
    assert!(!rewritten.contains("serde_derive"), "proc-macro reference remained:\n{rewritten}");
    assert!(!rewritten.contains("der_derive"), "proc-macro reference remained:\n{rewritten}");
    assert!(rewritten.contains("macro_rules! Enumerated"), "active pub use proc-macro stub missing:\n{rewritten}");
    assert!(!rewritten.contains("macro_rules! Serialize"), "inactive cfg stub should not be emitted:\n{rewritten}");
    assert!(!rewritten.contains("async_trait"), "proc-macro group entry remained:\n{rewritten}");
    assert!(rewritten.contains("use super::{Bytes, HttpClient};"), "sibling imports were lost:\n{rewritten}");
    assert!(rewritten.contains("pub use serde_core::{Deserialize, Serialize};"), "normal crate use was stripped:\n{rewritten}");
}

#[test]
fn a_program_s_own_text_is_not_patched() {
    let scope = Scope::default();
    let macros = HashMap::new();
    let mut expanders = HashMap::new();
    let mut rewriter = Rewriter { scope: &scope, macros: &macros, expanders: &mut expanders, expansions: 0, emitted_macro_stubs: HashSet::new(), expansion_cache: None };
    let input = r##"const T: &[&str] = &["impl SmartDisplay for str {", "size_of_val::<[A]>(", "Layout::for_value::<[T]>(&self)", "\nextern {\n", r#"
extern {
#[no_mangle]
fn f() {}
"#];
"##;
    assert_eq!(rewriter.file(input, Path::new(".")).unwrap(), input);
}

#[test]
fn normalizes_exports_by_token() {
    let input = "extern {\n    fn c();\n}\n#[no_mangle]\n#[inline(never)]\npub(crate) unsafe fn hot() {}\n#[no_mangle]\npub extern \"C\" fn kept() {}\n";
    let out = normalize_exports(input.to_string()).unwrap();
    assert_eq!(out, "extern \"C\" {\n    fn c();\n}\n\n#[inline(never)]\npub(crate) unsafe fn hot() {}\n#[no_mangle]\npub extern \"C\" fn kept() {}\n");
}

#[test]
fn pub_use_bang_proc_macro_emits_builtin_proc_macro_stub() {
    let mut scope = Scope::default();
    let pkg = "registry+https://example.invalid#my_macros@1.0.0".to_string();
    scope.reach.insert("my_macros".to_string(), vec![(0, pkg.clone())]);
    let mut macros = HashMap::new();
    macros.insert(
        pkg.clone(),
        super::super::host::MacroCrate {
            definitions: vec![
                MacroDef {
                    kind: MacroKind::Bang,
                    name: "gen_enum".to_string(),
                    function: "gen_enum".to_string(),
                    helpers: Vec::new(),
                },
                MacroDef {
                    kind: MacroKind::Derive,
                    name: "MyDerive".to_string(),
                    function: "my_derive".to_string(),
                    helpers: Vec::new(),
                },
            ],
            expander: PathBuf::from("/tmp/expander"),
        },
    );
    let mut expanders = HashMap::new();
    let mut rewriter = Rewriter {
        scope: &scope,
        macros: &macros,
        expanders: &mut expanders,
        expansions: 0,
        emitted_macro_stubs: HashSet::new(),
        expansion_cache: None,
    };
    let input = "pub use my_macros::gen_enum;\npub use my_macros::gen_enum as renamed_gen;\npub use my_macros::MyDerive;\n";
    let rewritten = rewriter.file(input, Path::new(".")).unwrap();
    let key = super::super::host::digest(&[&pkg]);
    assert!(
        rewritten.contains(&format!(
            "macro_rules! gen_enum {{ ($($__t:tt)*) => {{ builtin # proc_macro {key:?} \"gen_enum\" }}; }}"
        )),
        "missing bang proc-macro stub:\n{rewritten}"
    );
    assert!(
        rewritten.contains(&format!(
            "macro_rules! renamed_gen {{ ($($__t:tt)*) => {{ builtin # proc_macro {key:?} \"gen_enum\" }}; }}"
        )),
        "missing aliased bang proc-macro stub:\n{rewritten}"
    );
    assert!(
        rewritten.contains(&format!(
            "macro_rules! MyDerive {{ ($($__t:tt)*) => {{ builtin # proc_macro {key:?} \"derive:MyDerive\" }}; }}"
        )),
        "missing derive proc-macro stub:\n{rewritten}"
    );
}

#[test]
fn resolves_direct_derive_and_attribute_through_local_reexports() {
    let mut scope = Scope::default();
    scope.reach.insert("my_derive".to_string(), vec![(0, "my_derive-1".to_string())]);
    scope.definitions.insert(
        "my_derive-1".to_string(),
        vec![
            MacroDef {
                kind: MacroKind::Derive,
                name: "FromBytes".to_string(),
                function: "from_bytes".to_string(),
                helpers: Vec::new(),
            },
            MacroDef {
                kind: MacroKind::Bang,
                name: "transmute".to_string(),
                function: "transmute".to_string(),
                helpers: Vec::new(),
            },
        ],
    );
    let named = imports("use crate::FromBytes;\nuse crate::transmute;");
    assert_eq!(scope.resolve(MacroKind::Derive, &["FromBytes"], &named).unwrap().unwrap().package, "my_derive-1");
    assert_eq!(scope.resolve(MacroKind::Bang, &["transmute"], &named).unwrap(), None);
    let glob = imports("use super::*;");
    assert_eq!(scope.resolve(MacroKind::Derive, &["FromBytes"], &glob).unwrap().unwrap().package, "my_derive-1");
    assert_eq!(scope.resolve(MacroKind::Bang, &["transmute"], &glob).unwrap(), None);
}

#[test]
fn glob_imports_do_not_hijack_builtin_or_core_test_attributes() {
    let mut scope = Scope::default();
    scope.reach.insert("tokio".to_string(), vec![(1, "tokio_macros".to_string())]);
    scope.reach.insert("bixby_medical".to_string(), vec![(2, "tokio_macros".to_string())]);
    scope.definitions.insert(
        "tokio_macros".to_string(),
        vec![MacroDef {
            kind: MacroKind::Attribute,
            name: "test".to_string(),
            function: "test".to_string(),
            helpers: Vec::new(),
        }],
    );
    let file = imports("use bixby_medical::medical::kaiser::chart::VisitListing::*;");
    assert_eq!(scope.resolve(MacroKind::Attribute, &["test"], &file).unwrap(), None);
    assert_eq!(scope.resolve(MacroKind::Attribute, &["", "core", "prelude", "v1", "test"], &file).unwrap(), None);
    assert_eq!(scope.resolve(MacroKind::Attribute, &["core", "prelude", "v1", "test"], &file).unwrap(), None);
    assert_eq!(scope.resolve(MacroKind::Attribute, &["std", "prelude", "v1", "test"], &file).unwrap(), None);
    assert_eq!(
        scope.resolve(MacroKind::Attribute, &["tokio", "test"], &file).unwrap().unwrap().package,
        "tokio_macros"
    );
    let explicit = imports("use tokio::test;");
    assert_eq!(
        scope.resolve(MacroKind::Attribute, &["test"], &explicit).unwrap().unwrap().package,
        "tokio_macros"
    );
}
