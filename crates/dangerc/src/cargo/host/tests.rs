use super::{
    instrument_proc_macro_attrs, parse_exports_tsv, patch_proc_macro2, MacroDef,
    MacroKind, HYGIENE_PATCH, PROBE, SHIM,
};
use std::process::Command;

#[test]
fn host_library_deriving_with_a_macro_crate_links_rustcs_own_macro() {
    use crate::cargo::metadata::{Graph, Selection, TargetPlatform};
    use std::collections::{BTreeSet, HashMap, HashSet};
    let dir = std::env::temp_dir().join(format!("danger-host-native-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let crates = [
        ("mac", "[lib]\nproc-macro = true\n", "extern crate proc_macro;\nuse proc_macro::TokenStream;\n#[proc_macro_derive(Hello)]\npub fn hello(_: TokenStream) -> TokenStream { \"impl Named for Thing { const NAME: &'static str = \\\"thing\\\"; }\".parse().unwrap() }\n"),
        ("model", "[dependencies]\nmac = { path = \"../mac\" }\n", "pub trait Named { const NAME: &'static str; }\n#[derive(mac::Hello)]\npub struct Thing;\n"),
        ("outer", "[lib]\nproc-macro = true\n[dependencies]\nmodel = { path = \"../model\" }\n", "extern crate proc_macro;\n"),
    ];
    for (name, extra, source) in crates {
        std::fs::create_dir_all(dir.join(name).join("src")).unwrap();
        std::fs::write(dir.join(name).join("src/lib.rs"), source).unwrap();
        std::fs::write(
            dir.join(name).join("Cargo.toml"),
            format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{extra}\n[workspace]\n"),
        )
        .unwrap();
    }
    let graph = Graph::load(&dir.join("outer/Cargo.toml"), &dir, &Selection::default(), TargetPlatform::X86_64_LINUX).unwrap();
    let id = |name: &str| graph.packages.values().find(|p| p.name == name).unwrap().id.clone();
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let scripts = HashMap::new();
    let mut host = super::HostBuild {
        graph: &graph,
        scripts: &scripts,
        rustc_version: super::rustc_version(&rustc).unwrap(),
        rustc,
        deps: dir.join("host/deps"),
        sources: dir.join("host/src"),
        built: HashMap::new(),
        native_built: HashMap::new(),
        definitions: HashMap::new(),
        shim: None,
        probe: None,
        proc_macro2: None,
        native: BTreeSet::new(),
    };
    std::fs::create_dir_all(&host.deps).unwrap();
    std::fs::create_dir_all(&host.sources).unwrap();
    let macro_crates: HashSet<String> = [id("mac"), id("outer")].into_iter().collect();
    let rlib = host.library(&id("model"), &macro_crates).unwrap();
    assert!(rlib.is_file());
    let dylib = &host.native_built[&id("mac")];
    assert!(dylib.extension().is_some_and(|ext| ext == std::env::consts::DLL_EXTENSION), "{}", dylib.display());
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn patches_proc_macro2_for_hygiene_or_refuses() {
    let original: String = HYGIENE_PATCH.iter().map(|(original, _)| format!("{original}\n")).collect();
    let patched = patch_proc_macro2(&original, "1.0.107").unwrap();
    assert!(patched.contains("Span { lo: 0, hi: 1 }"));
    assert!(patched.contains("fn is_mixed_site"));
    assert!(patch_proc_macro2(&patched, "1.0.107").is_err());
    assert!(patch_proc_macro2("", "9.0.0").unwrap_err().contains("refused"));
}

#[test]
fn instruments_top_level_and_macro_rules_proc_macros_without_touching_fn_bodies() {
    let text = "//! Crate doc.\n#![allow(unused)]\n\
        macro_rules! impl_macros {\n\
            ($($name:ident)*) => {$(\n\
                #[proc_macro]\n\
                pub fn $name(input: TokenStream) -> TokenStream { input }\n\
            )*};\n\
        }\n\
        #[cfg_attr(feature = \"a\", proc_macro_derive(Foo, attributes(foo)))]\n\
        pub fn derive_foo(input: TokenStream) -> TokenStream {\n\
            let _ = stringify!(#[proc_macro]);\n\
            input\n\
        }\n\
        mod inner { #[proc_macro] fn untouched() {} }\n";
    let rewritten = instrument_proc_macro_attrs(text, true).unwrap();
    assert!(rewritten.starts_with("//! Crate doc.\n#![allow(unused)]\n#[allow(unused_extern_crates)] extern crate __danger_pm;\n"));
    assert!(rewritten.contains("#[::__danger_pm::bang]"));
    assert!(rewritten.contains("#[cfg_attr(feature = \"a\", ::__danger_pm::derive(Foo, attributes(foo)))]"));
    assert!(rewritten.contains("stringify!(#[proc_macro])"));
    assert!(rewritten.contains("mod inner { #[proc_macro] fn untouched() {} }"));
}

#[test]
fn shim_exposes_proc_macro_span_start_end_and_punct_eq_char() {
    assert!(SHIM.contains("pub fn start(&self) -> Span"));
    assert!(SHIM.contains("pub fn end(&self) -> Span"));
    assert!(SHIM.contains("pub fn line(&self) -> usize"));
    assert!(SHIM.contains("pub fn column(&self) -> usize"));
    assert!(SHIM.contains("impl PartialEq<char> for Punct"));
    assert!(SHIM.contains("impl From<TokenStream> for proc_macro2::TokenStream"));
    assert!(SHIM.contains("impl From<proc_macro2::TokenStream> for TokenStream"));
}

#[test]
fn probe_discovers_macro_rules_and_cfg_gated_proc_macro_exports() {
    let dir = std::env::temp_dir().join(format!("danger-pm-probe-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let probe_rs = dir.join("probe.rs");
    std::fs::write(&probe_rs, PROBE).unwrap();
    let probe_dylib = dir.join(format!(
        "{}danger_pm_probe{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    ));
    let status = Command::new("rustc")
        .args(["--crate-type", "proc-macro", "--crate-name", "danger_pm_probe", "--edition", "2021", "-o"])
        .arg(&probe_dylib)
        .arg(&probe_rs)
        .status()
        .unwrap();
    assert!(status.success(), "probe failed to compile");

    let sample = r#"#![allow(unused)]
pub struct TokenStream;

macro_rules! impl_macros {
($($name:ident)*) => {$(
    #[proc_macro]
    pub fn $name(input: TokenStream) -> TokenStream { input }
)*};
}

impl_macros![date datetime offset];

macro_rules! derive_one {
($trait:ident => $outer:ident) => {
    #[proc_macro_derive($trait, attributes(zerocopy))]
    pub fn $outer(input: TokenStream) -> TokenStream { input }
};
}

derive_one!(KnownLayout => derive_known_layout);

#[cfg(feature = "enabled")]
#[proc_macro]
pub fn active_fn(input: TokenStream) -> TokenStream { input }

#[cfg(feature = "disabled")]
#[proc_macro]
pub fn inactive_fn(input: TokenStream) -> TokenStream { input }

#[proc_macro_attribute]
#[cfg(feature = "disabled")]
pub fn inactive_after_attr(_a: TokenStream, item: TokenStream) -> TokenStream { item }
"#;
    let instrumented = instrument_proc_macro_attrs(sample, true).unwrap();
    let sample_rs = dir.join("sample.rs");
    std::fs::write(&sample_rs, instrumented).unwrap();
    let exports = dir.join("exports.tsv");
    std::fs::write(&exports, "").unwrap();
    let rlib = dir.join("libsample.rlib");

    let output = Command::new("rustc")
        .args(["--crate-type", "rlib", "--crate-name", "sample", "--edition", "2021", "--cfg", "feature=\"enabled\"", "-o"])
        .arg(&rlib)
        .arg("--extern")
        .arg(format!("__danger_pm={}", probe_dylib.display()))
        .env("DANGER_PM_EXPORTS", &exports)
        .arg(&sample_rs)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "sample failed to compile:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );

    let parsed = parse_exports_tsv(&std::fs::read_to_string(&exports).unwrap()).unwrap();
    assert_eq!(
        parsed,
        vec![
            MacroDef { kind: MacroKind::Bang, name: "date".into(), function: "date".into(), helpers: vec![] },
            MacroDef { kind: MacroKind::Bang, name: "datetime".into(), function: "datetime".into(), helpers: vec![] },
            MacroDef { kind: MacroKind::Bang, name: "offset".into(), function: "offset".into(), helpers: vec![] },
            MacroDef { kind: MacroKind::Derive, name: "KnownLayout".into(), function: "derive_known_layout".into(), helpers: vec!["zerocopy".into()] },
            MacroDef { kind: MacroKind::Bang, name: "active_fn".into(), function: "active_fn".into(), helpers: vec![] },
        ]
    );
    std::fs::remove_dir_all(&dir).unwrap();
}
