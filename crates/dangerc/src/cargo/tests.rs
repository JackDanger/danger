use super::{base64, macro_use_crates, rewrite_main_for_model};

#[test]
fn encodes_as_base64_does() {
    assert_eq!(base64(b""), "\n");
    assert_eq!(base64(b"f"), "Zg==\n");
    assert_eq!(base64(b"fo"), "Zm8=\n");
    assert_eq!(base64(b"foobar"), "Zm9vYmFy\n");
}

#[test]
fn finds_macro_use_crates() {
    let root = "#[macro_use]\nextern crate serde_derive;\n#[macro_use] #[allow(unused)] pub extern crate log;\nextern crate other;";
    assert_eq!(macro_use_crates(root), vec!["serde_derive", "log"]);
}

#[test]
fn exposes_only_staged_model_declarations() {
    let text = r#"// mod wake;
const MSG: &str = "pub mod wake;";
macro_rules! example { () => { mod wake; } }
#[cfg(test)] pub(super) mod wake;
#[cfg(not(test))] mod /* model */ wake ;
mod unrelated;"#;
    let expected = text.replace("pub(super)", "pub(crate)").replace("] mod /*", "] pub(crate) mod /*");
    assert_eq!(super::expose_model_child(text, "wake"), Some(expected.clone()));
    assert_eq!(super::expose_model_child(&expected, "wake"), None);
    assert_eq!(super::expose_model_child("pub mod wake;", "wake"), None);
}

#[test]
fn nested_models_cross_rust_rattle_and_danger_parents() {
    use std::fs;
    let dir = std::env::temp_dir().join(format!("danger-parents-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let src = dir.join("src/outer");
    fs::create_dir_all(src.join("inner")).unwrap();
    let files = [
        (dir.join("src/outer.rs"), "inner"),
        (src.join("inner/mod.rt"), "parallel"),
        (src.join("inner/parallel.dg"), "wake"),
    ];
    for (file, child) in &files {
        fs::write(file, format!("mod {child};")).unwrap();
    }
    super::promote_module_visibility(&dir, std::path::Path::new("src"), "outer::inner::parallel::wake").unwrap();
    for (file, child) in &files {
        assert_eq!(fs::read_to_string(file).unwrap(), format!("pub(crate) mod {child};"));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn rewrites_root_main_for_dg_model_check() {
    let bin = "mod counter;\nfn main() {\n    println!(\"{}\", counter::get());\n}\n";
    let out = rewrite_main_for_model(bin, "counter");
    assert!(out.contains("fn __dg_orig_main()"));
    assert!(out.contains("fn main() {\n    crate::counter::__dg_model_main();\n}"));

    let lib = "pub mod ring;\n";
    let out_lib = rewrite_main_for_model(lib, "ring");
    assert!(!out_lib.contains("__dg_orig_main"));
    assert!(out_lib.contains("crate::ring::__dg_model_main();"));
}

fn make_ar_archive(member_name: &str, payload: &[u8]) -> Vec<u8> {
    let mut bytes = b"!<arch>\n".to_vec();
    let header = format!("{member_name:<16}0           0     0     100644  {:<10}`\n", payload.len());
    assert_eq!(header.len(), 60);
    bytes.extend_from_slice(header.as_bytes());
    bytes.extend_from_slice(payload);
    if payload.len() % 2 == 1 {
        bytes.push(b'\n');
    }
    bytes
}

fn make_elf_header(machine: u16) -> Vec<u8> {
    let mut elf = vec![0u8; 64];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // 64-bit
    elf[5] = 1; // little-endian
    elf[18..20].copy_from_slice(&machine.to_le_bytes());
    elf
}

fn make_test_graph(pkg_id: &str, pkg_dir: &std::path::Path, crate_name: &str) -> (super::Graph, Vec<super::Unit>) {
    use std::collections::{BTreeMap, HashMap};
    let root_file = pkg_dir.join("src/lib.rs");
    let target = super::Target {
        name: crate_name.to_string(),
        crate_name: crate_name.to_string(),
        root: root_file,
        edition: "2021".to_string(),
        is_proc_macro: false,
    };
    let package = super::Package {
        id: pkg_id.to_string(),
        name: crate_name.to_string(),
        version: "0.1.0".to_string(),
        dir: pkg_dir.to_path_buf(),
        lib: Some(target.clone()),
        bins: Vec::new(),
        benches: Vec::new(),
        build_script: None,
        authors: Vec::new(),
        description: String::new(),
        homepage: String::new(),
        repository: String::new(),
        license: String::new(),
        rust_version: String::new(),
    };
    let mut packages = BTreeMap::new();
    packages.insert(pkg_id.to_string(), package);
    let mut nodes = HashMap::new();
    nodes.insert(pkg_id.to_string(), super::metadata::Node::default());
    let graph = super::Graph {
        platform: super::TargetPlatform::X86_64_LINUX,
        packages,
        nodes,
        root: pkg_id.to_string(),
        manifest: pkg_dir.join("Cargo.toml"),
        workspace_root: pkg_dir.to_path_buf(),
        panic: None,
    };
    let units = vec![super::Unit {
        name: crate_name.to_string(),
        package: pkg_id.to_string(),
        target,
        deps: Vec::new(),
        dep_packages: Vec::new(),
    }];
    (graph, units)
}

#[test]
fn unit_cache_hits_and_invalidates_on_source_and_cfg_changes() {
    use std::collections::HashMap;
    use std::fs;
    let root = std::env::temp_dir().join(format!("danger-unit-cache-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let pkg_dir = root.join("demo");
    let work = root.join("work");
    let out_dir = root.join("out");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::create_dir_all(&work).unwrap();
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(pkg_dir.join("src/part.in"), "pub fn val() -> i32 { 7 }\n").unwrap();
    fs::write(pkg_dir.join("src/lib.rs"), "include!(\"part.in\");\n").unwrap();
    fs::write(out_dir.join("gen.txt"), "one").unwrap();

    let pkg_id = format!("path+file://{}#demo@0.1.0", pkg_dir.display());
    let (graph, units) = make_test_graph(&pkg_id, &pkg_dir, "demo");
    let mut outputs = HashMap::new();
    outputs.insert(
        pkg_id.clone(),
        super::scripts::Output {
            cfgs: vec!["mode=\"a\"".to_string()],
            out_dir: Some(out_dir.clone()),
            ..Default::default()
        },
    );
    let macros = HashMap::new();
    let prep = super::PrepareOptions {
        release: false,
        model_check: None,
        allow_native_links: false,
        is_local_host: true,
    };

    // Run 1: miss, populates cache and splices include!
    let (prepared1, stats1) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(stats1.cached, 0);
    let expanded1 = fs::read_to_string(prepared1.dir.join("units/demo/src/lib.rs")).unwrap();
    assert!(expanded1.contains("pub fn val() -> i32 { 7 }"), "got: {expanded1}");

    // Mark cached unit file with a sentinel to prove Run 2 skips Rewriter.
    let cache_entries: Vec<_> = fs::read_dir(work.join("unit-cache"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(cache_entries.len(), 1);
    let cached_lib = cache_entries[0].join("unit/src/lib.rs");
    fs::write(&cached_lib, "// FROM_UNIT_CACHE\n").unwrap();

    // Run 2: hit, restores sentinel directly without re-expanding.
    let (prepared2, stats2) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(stats2.cached, 1);
    assert_eq!(fs::read_to_string(prepared2.dir.join("units/demo/src/lib.rs")).unwrap(), "// FROM_UNIT_CACHE\n");

    // Run 3: edit source -> invalidates cache and re-expands.
    fs::write(pkg_dir.join("src/part.in"), "pub fn val() -> i32 { 99 }\n").unwrap();
    let (prepared3, stats3) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(stats3.cached, 0);
    let expanded3 = fs::read_to_string(prepared3.dir.join("units/demo/src/lib.rs")).unwrap();
    assert!(expanded3.contains("99"), "got: {expanded3}");

    // Run 4: change cfg -> invalidates cache.
    outputs.get_mut(&pkg_id).unwrap().cfgs = vec!["mode=\"b\"".to_string()];
    let (_, stats4) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(stats4.cached, 0);

    // Run 5: change OUT_DIR contents -> invalidates cache.
    fs::write(out_dir.join("gen.txt"), "two").unwrap();
    let (_, stats5) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(stats5.cached, 0);

    // Run 6: identical inputs again -> hit.
    let (_, stats6) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(stats6.cached, 1);

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn immutable_registry_unit_cache_hits_and_invalidates_on_out_dir() {
    use std::collections::HashMap;
    use std::fs;
    let root = std::env::temp_dir().join(format!("danger-reg-cache-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let pkg_dir = root.join("serde");
    let work = root.join("work");
    let out_dir = root.join("out");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::create_dir_all(&work).unwrap();
    fs::create_dir_all(&out_dir).unwrap();
    fs::write(pkg_dir.join("src/lib.rs"), "pub fn ser() -> u8 { 1 }\n").unwrap();
    fs::write(out_dir.join("cfg.rs"), "const X: u8 = 1;\n").unwrap();

    let pkg_id = "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.215".to_string();
    assert!(super::is_immutable_package(&pkg_id));
    let (graph, units) = make_test_graph(&pkg_id, &pkg_dir, "serde");
    let mut outputs = HashMap::new();
    outputs.insert(
        pkg_id,
        super::scripts::Output {
            out_dir: Some(out_dir.clone()),
            ..Default::default()
        },
    );
    let macros = HashMap::new();
    let prep = super::PrepareOptions {
        release: false,
        model_check: None,
        allow_native_links: false,
        is_local_host: true,
    };

    let (_, s1) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(s1.cached, 0);

    let (_, s2) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(s2.cached, 1);

    // Changing OUT_DIR invalidates even an immutable registry package.
    fs::write(out_dir.join("cfg.rs"), "const X: u8 = 2;\n").unwrap();
    let (_, s3) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &prep).unwrap();
    assert_eq!(s3.cached, 0);

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn parses_native_lib_specs_and_link_search_paths() {
    use super::{parse_link_search_path, parse_native_lib, NativeLibKind};
    use std::path::PathBuf;

    let a = parse_native_lib("static=foo").unwrap();
    assert_eq!(a.kind, NativeLibKind::Static);
    assert_eq!(a.name, "foo");
    assert!(!a.verbatim);

    let b = parse_native_lib("static:+bundle,-verbatim=bar").unwrap();
    assert_eq!(b.kind, NativeLibKind::Static);
    assert_eq!(b.name, "bar");
    assert!(!b.verbatim);

    let c = parse_native_lib("static:+verbatim=libqux.a").unwrap();
    assert_eq!(c.kind, NativeLibKind::Static);
    assert_eq!(c.name, "libqux.a");
    assert!(c.verbatim);

    let d = parse_native_lib("dylib=z").unwrap();
    assert_eq!(d.kind, NativeLibKind::Dylib);
    assert_eq!(d.name, "z");

    let e = parse_native_lib("m").unwrap();
    assert_eq!(e.kind, NativeLibKind::Unspecified);
    assert_eq!(e.name, "m");

    assert!(parse_native_lib("foo;rm -rf /").is_err());
    assert!(parse_native_lib("-Wl,--evil").is_err());
    assert!(parse_native_lib("static=../secret").is_err());
    assert!(parse_native_lib("raw-dylib=kernel32").is_err());

    assert_eq!(parse_link_search_path("native=/opt/lib"), Some(PathBuf::from("/opt/lib")));
    assert_eq!(parse_link_search_path("all=/usr/local/lib"), Some(PathBuf::from("/usr/local/lib")));
    assert_eq!(parse_link_search_path("dependency=/tmp/deps"), Some(PathBuf::from("/tmp/deps")));
    assert_eq!(parse_link_search_path("crate=/tmp/crate"), Some(PathBuf::from("/tmp/crate")));
    assert_eq!(parse_link_search_path("framework=/System/Library/Frameworks"), None);
    assert_eq!(parse_link_search_path("/plain/path"), Some(PathBuf::from("/plain/path")));
}

#[test]
fn stages_native_archives_and_writes_native_links_txt() {
    use std::collections::HashMap;
    use std::fs;
    let root = std::env::temp_dir().join(format!("danger-native-links-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let pkg_dir = root.join("clib");
    let work = root.join("work");
    let native_out = root.join("native-out");
    fs::create_dir_all(pkg_dir.join("src")).unwrap();
    fs::create_dir_all(&work).unwrap();
    fs::create_dir_all(&native_out).unwrap();
    fs::write(pkg_dir.join("src/lib.rs"), "pub fn ok() {}\n").unwrap();

    let elf_archive = make_ar_archive("foo.o/", &make_elf_header(0x003e));
    fs::write(native_out.join("libfoo.a"), &elf_archive).unwrap();

    let pkg_id = format!("path+file://{}#clib@0.1.0", pkg_dir.display());
    let (graph, units) = make_test_graph(&pkg_id, &pkg_dir, "clib");
    let mut outputs = HashMap::new();
    outputs.insert(
        pkg_id,
        super::scripts::Output {
            linked_libs: vec![
                "static:+bundle=foo".to_string(),
                "dylib=z".to_string(),
            ],
            linked_paths: vec![format!("native={}", native_out.display())],
            ..Default::default()
        },
    );
    let macros = HashMap::new();

    // Disallowed backend rejects with helpful hint mentioning --backend llvm --unproved.
    let disallowed = super::PrepareOptions {
        release: false,
        model_check: None,
        allow_native_links: false,
        is_local_host: true,
    };
    let err = super::prepare_units(&graph, &work, &units, &outputs, &macros, &disallowed)
        .err()
        .expect("should reject when allow_native_links is false");
    assert!(err.contains("--backend llvm --unproved"), "got: {err}");
    assert!(err.contains("--cargo"), "got: {err}");

    // Allowed backend stages libfoo.a and writes native-links.txt.
    let allowed = super::PrepareOptions {
        release: false,
        model_check: None,
        allow_native_links: true,
        is_local_host: true,
    };
    let (prepared, _) = super::prepare_units(&graph, &work, &units, &outputs, &macros, &allowed).unwrap();
    assert!(prepared.dir.join("native/libfoo.a").is_file());
    let links = fs::read_to_string(prepared.dir.join("native-links.txt")).unwrap();
    assert_eq!(links, "@DIR@/native/libfoo.a\n-lz\n");

    // Archive includes native-links.txt and native/libfoo.a.
    assert!(!super::archive(&prepared).unwrap().is_empty());

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn refuses_cross_host_and_wrong_format_native_archives() {
    use std::fs;
    let root = std::env::temp_dir().join(format!("danger-cross-native-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).unwrap();

    // Mach-O archive built on macOS must be refused for Linux x86_64.
    let mut macho_obj = vec![0u8; 32];
    macho_obj[0..4].copy_from_slice(&[0xcf, 0xfa, 0xed, 0xfe]);
    let macho_a = root.join("libmacho.a");
    fs::write(&macho_a, make_ar_archive("bar.o", &macho_obj)).unwrap();
    let err = super::validate_native_archive(
        "demo",
        &macho_a,
        super::TargetPlatform::X86_64_LINUX,
        "macos",
        "aarch64",
        false,
    )
    .unwrap_err();
    assert!(err.contains("Mach-O"), "got: {err}");

    // Wrong-architecture ELF archive (aarch64 for x86_64) must be refused.
    let arm_elf_a = root.join("libarm.a");
    fs::write(&arm_elf_a, make_ar_archive("arm.o/", &make_elf_header(0x00b7))).unwrap();
    let err = super::validate_native_archive(
        "demo",
        &arm_elf_a,
        super::TargetPlatform::X86_64_LINUX,
        "linux",
        "aarch64",
        false,
    )
    .unwrap_err();
    assert!(err.contains("aarch64") && err.contains("x86_64"), "got: {err}");

    // Unknown-format archive on remote cross-OS host must be refused.
    let unknown_a = root.join("libunknown.a");
    fs::write(&unknown_a, b"not-an-elf").unwrap();
    let err = super::validate_native_archive(
        "demo",
        &unknown_a,
        super::TargetPlatform::X86_64_LINUX,
        "macos",
        "aarch64",
        false,
    )
    .unwrap_err();
    assert!(err.contains("macos/aarch64"), "got: {err}");

    // Matching x86_64 ELF archive is accepted.
    let x86_elf_a = root.join("libok.a");
    fs::write(&x86_elf_a, make_ar_archive("ok.o/", &make_elf_header(0x003e))).unwrap();
    super::validate_native_archive(
        "demo",
        &x86_elf_a,
        super::TargetPlatform::X86_64_LINUX,
        "linux",
        "x86_64",
        true,
    )
    .unwrap();

    let _ = fs::remove_dir_all(&root);
}
