// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every library source file must already be in `antt fmt`'s canonical form: antt's own lib/ and
//! the libraries below it, the native extensions' modules, each port tree's own libraries (the source roots its antt-project.json declares under its own
//! directory). A port's `overrides/` keep the signatures as the translator writes them. This is guarantee (3) of
//! docs/elaborator/s7-report-and-formatter.md §7.5, which also says what is exempt (the
//! fixtures) and why. A failure names the files and the command that fixes them.

use std::path::{Path, PathBuf};

fn surface_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            surface_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("antt")
            && !p.to_string_lossy().ends_with(".core.antt")
        {
            out.push(p);
        }
    }
}

/// The roots held to the canonical form: the native extensions' modules, and for lib/, the libraries below it and every tree under port/ that has a
/// project file, the source roots of the libraries that tree holds itself (a library it lists
/// from another tree, by relative path, is that tree's to check). A port directory with modules but no project file, and a library no tree
/// holds, are port_gate's failures (tests/port_gate.rs, same test run), so not re-checked here.
fn library_roots(antt: &Path) -> Result<Vec<PathBuf>, String> {
    let port = antt.join("port");
    let mut trees: Vec<PathBuf> = std::fs::read_dir(&port)
        .map_err(|e| format!("cannot read {}: {e}", port.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.join(antt_elab::project::PROJECT_FILE).exists())
        .collect();
    trees.sort();
    trees.insert(0, antt.join("lib"));
    trees.insert(1, antt.join("lib/native"));
    trees.insert(2, antt.join("lib/native-text"));
    trees.insert(3, antt.join("lib/reals"));
    trees.insert(4, antt.join("lib/reals-classical"));
    trees.insert(5, antt.join("lib/solver"));
    trees.insert(6, antt.join("lib/solver/examples"));
    trees.push(antt.join("tools/arith"));
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let mut roots = Vec::new();
    for tree in trees {
        let project =
            antt_elab::project::Project::read(&tree.join(antt_elab::project::PROJECT_FILE))?;
        for lib in &project.libraries {
            if canon(lib.src().expect("a library of files")).starts_with(canon(&tree)) {
                roots.push(lib.src().expect("a library of files").to_path_buf());
            }
        }
    }
    roots.push(antt.join("crates/antt-native/modules"));
    Ok(roots)
}

#[test]
fn library_sources_are_formatted() {
    let antt = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let rel = |p: &Path| {
        p.strip_prefix(&antt)
            .map(|r| r.display().to_string())
            .unwrap_or_else(|_| p.display().to_string())
    };
    let roots = library_roots(&antt).unwrap_or_else(|e| panic!("{e}"));
    let mut files = Vec::new();
    for root in &roots {
        assert!(
            root.is_dir(),
            "library source root {} does not exist (a root declared by lib/ or a port's {})",
            rel(root),
            antt_elab::project::PROJECT_FILE
        );
        surface_files(root, &mut files);
    }
    assert!(
        !files.is_empty(),
        "no .antt files under the library source roots {}",
        roots.iter().map(|r| rel(r)).collect::<Vec<_>>().join(", ")
    );
    eprintln!(
        "FMT-CLEAN: {} file(s) under {} root(s): {}",
        files.len(),
        roots.len(),
        roots.iter().map(|r| rel(r)).collect::<Vec<_>>().join(", ")
    );
    let named: Vec<(String, PathBuf)> = files.into_iter().map(|f| (rel(&f), f)).collect();
    // the formatter recurses as deep as the brackets it reads; give it the kernel's stack, as
    // `antt fmt` does
    let (unformatted, unparsed) = antt_terms::with_large_stack(move |stack| {
        let mut unformatted = Vec::new();
        let mut unparsed = Vec::new();
        for (name, path) in named {
            let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{name}: {e}"));
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let natives = antt_terms::native::NativeSet::none_of(registry);
            let brought = antt_elab::session::operators::of_file(&path, &src, natives, stack)
                .unwrap_or_else(|why| panic!("{name}: {why}"));
            let (plugins, width) = (Default::default(), antt_elab::fmt::WIDTH);
            match antt_elab::fmt::format_among(&src, stack, &plugins, &brought, width) {
                Ok(out) if out == src => {}
                Ok(_) => unformatted.push(name),
                Err(e) => unparsed.push(format!("{name}:{}", e.render(&src))),
            }
        }
        (unformatted, unparsed)
    });
    let mut msg = String::new();
    if !unformatted.is_empty() {
        msg.push_str(&format!(
            "{} library file(s) are not in `antt fmt`'s canonical form; from antt's folder run:\n  cargo run -p antt -- fmt {}\n",
            unformatted.len(),
            unformatted.join(" ")
        ));
    }
    if !unparsed.is_empty() {
        msg.push_str(&format!(
            "{} library file(s) do not parse, so their formatting cannot be checked:\n  {}\n",
            unparsed.len(),
            unparsed.join("\n  ")
        ));
    }
    assert!(msg.is_empty(), "{msg}");
}
