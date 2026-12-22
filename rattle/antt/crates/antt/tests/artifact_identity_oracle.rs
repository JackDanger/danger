// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The artifact-identity oracle: a module LOADED from its checked artifact (docs/packaging.md
//! §4.3a; the binary body of format 10) holds, item for item, the kernel items that
//! ELABORATING it installed — the same names in the same order with the same interface, body and
//! declaration hashes (`antt_text::digest::HashedAsStored`: of the term DAG as built, sharing included)
//! — over the library under lib/, every port tree under port/ and the fixture library `axioms`: every definition (the
//! elaborator's auxiliaries, projection functions and derived definitions among them), every
//! data declaration and every record. The binary body carries each item's reachable nodes one
//! for one, so this holds by construction; the text body it replaced could not promise it (the
//! printer wrote a shared node at each occurrence: 140 of lib's 376 definitions re-hashed
//! differently). This test is what makes
//! "a loaded module is the elaborated module" a checked statement over the real libraries rather
//! than over one test module (antt-elab's tests::modules) and the core fixtures (antt-text's).
//! Each tree is checked twice in fresh sessions against a cache directory of its own — cold
//! (everything elaborated, every artifact written, nothing taken on trust) then warm (everything
//! loaded) — on its own kernel thread, so the oracle costs its largest tree. In both runs the list of axioms, which is made from the
//! reports, is held to what the kernel holds with no body.

use antt_text::digest::HashedAsStored as _;
use std::path::{Path, PathBuf};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

type Census = Vec<(String, String)>;

/// Every kernel item of a session by name with what identifies its content: a definition's
/// interface and body hashes and level arity, a data declaration's sorts, constructors and hash,
/// a record's hash — definitions by rank, the rest in installation order.
fn census(g: &antt_terms::Globals) -> (Census, Census, Census) {
    let mut defs = Vec::from_iter(g.defs().iter().flatten());
    defs.sort_by_key(|d| d.unfold_rank);
    let defs = (defs.into_iter())
        .map(|d| {
            (
                d.name.to_string(),
                format!(
                    "iface {} body {} levels {}",
                    g.iface_hash(g.lookup(&d.name).expect("held"))
                        .expect("held")
                        .to_hex(),
                    g.body_hash(g.lookup(&d.name).expect("held"))
                        .expect("held")
                        .to_hex(),
                    d.level_params
                ),
            )
        })
        .collect();
    let datas = g
        .datas()
        .iter()
        .flatten()
        .map(|d| {
            let sorts: Vec<&str> = d.sorts.iter().map(|s| &*s.name).collect();
            let cons: Vec<&str> = d.cons.iter().map(|c| &*c.name).collect();
            (
                sorts.join(" | "),
                format!(
                    "cons {} hash {}",
                    cons.join(" "),
                    g.data_hash(d.id).expect("held").to_hex()
                ),
            )
        })
        .collect();
    let records = g
        .records()
        .iter()
        .flatten()
        .map(|r| {
            (
                r.name.to_string(),
                format!("hash {}", g.record_hash(r.id).expect("held").to_hex()),
            )
        })
        .collect();
    (defs, datas, records)
}

/// One tree: cold then warm against a private cache; (items compared, failures).
fn compare_tree(root: &Path, stack: antt_terms::StackBudget) -> (usize, Vec<String>) {
    let project =
        match antt_elab::project::Project::read(&root.join(antt_elab::project::PROJECT_FILE)) {
            Ok(p) => p,
            Err(e) => return (0, vec![e]),
        };
    let tag = root
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("tree")
        .to_string();
    let dir = std::env::temp_dir().join(format!(
        "antt-artifact-identity-{}-{tag}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let opts = || antt_elab::session::CheckOptions {
        cache: Some(antt_elab::session::Cache {
            dir: dir.clone(),
            threads: 2,
        }),
        ..antt_elab::session::CheckOptions::on(stack)
    };
    let canon = |p: &Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let mut failures = Vec::new();
    let mut compared = 0;
    let mut directory_is_new = true;
    for lib in 0..project.libraries.len() {
        if !canon(project.libraries[lib].src().expect("a library of files"))
            .starts_with(canon(root))
        {
            continue;
        }
        let name = &project.libraries[lib].name;
        let cold = match antt_elab::session::check_library(&project, lib, opts()) {
            Ok(t) => t,
            Err(e) => {
                failures.push(format!("{tag}/{name} cold: {e}"));
                continue;
            }
        };
        // ONE SESSION OVER A NEW DIRECTORY TAKES NOTHING ON TRUST, though it writes its modules' files
        // there as it goes (a host leans on this)
        let on_trust = cold.globals.trust_report().on_trust;
        if std::mem::take(&mut directory_is_new) && !on_trust.is_empty() {
            failures.push(format!(
                "{tag}/{name}: over a new directory the cold run took {} item(s) on trust, {} the first",
                on_trust.len(),
                on_trust[0]
            ));
        }
        let warm = match antt_elab::session::check_library(&project, lib, opts()) {
            Ok(t) => t,
            Err(e) => {
                failures.push(format!("{tag}/{name} warm: {e}"));
                continue;
            }
        };
        failures.extend(internal::in_library(&cold));
        failures.extend(internal::in_library(&warm));
        // the warm run must actually have LOADED what the cold one wrote (a module elaborated
        // both times would agree trivially)
        use antt_elab::session::ModuleOrigin;
        let loaded = warm
            .modules
            .iter()
            .filter(|m| matches!(m.origin, ModuleOrigin::Artifact { .. }))
            .count();
        // (in a tree of two libraries the second one's cold run loads the first one's modules already)
        let cacheable = cold
            .modules
            .iter()
            .filter(|m| {
                matches!(
                    m.origin,
                    ModuleOrigin::SourceCached | ModuleOrigin::Artifact { .. }
                )
            })
            .count();
        if loaded != cacheable || loaded == 0 {
            failures.push(format!(
                "{tag}/{name}: the cold run cached or loaded {cacheable} module(s), the warm run loaded {loaded}"
            ));
        }
        // and the warm run PARSED no module it loaded (format 11: the import graph is built from
        // the artifacts' recorded import lists) — only those it elaborated again, if any, and
        // those the sub-namespace rule must read because the library has a sub-module of them
        let elaborated = warm.modules.len() - loaded;
        let with_submodules = warm
            .modules
            .iter()
            .filter(|m| {
                m.path.as_ref().is_some_and(|p| {
                    std::fs::read_dir(p.with_extension("")).is_ok_and(|rd| {
                        rd.flatten()
                            .any(|e| e.path().extension().and_then(|x| x.to_str()) == Some("antt"))
                    })
                })
            })
            .count();
        if warm.sources_parsed > elaborated + with_submodules {
            failures.push(format!(
                "{tag}/{name}: the warm run parsed {} module source(s) but elaborated only {elaborated} and only {with_submodules} have sub-modules",
                warm.sources_parsed
            ));
        }
        eprintln!(
            "ARTIFACT-IDENTITY-ORACLE: {tag}/{name}: warm run parsed {} of {} module(s) ({with_submodules} with sub-modules)",
            warm.sources_parsed,
            warm.modules.len()
        );
        // the list of axioms is the same loaded as elaborated, and each time it names what the kernel holds with no body, and no more
        let sorted = |mut names: Vec<String>| {
            names.sort();
            names
        };
        let listed = |t: &antt_elab::session::LibraryChecked| {
            // (what the modules declare, and the built-in axioms on which they rest)
            let all = antt_elab::session::axioms_rested_on(&t.modules);
            sorted(all.iter().map(|a| a.whole_name()).collect())
        };
        let held = |t: &antt_elab::session::LibraryChecked| {
            let assumed = antt_elab::session::trust_but_for_idle_axioms(&t.globals).assumed;
            sorted(assumed.iter().map(|name| name.to_string()).collect())
        };
        if listed(&cold) != listed(&warm)
            || listed(&cold) != held(&cold)
            || listed(&warm) != held(&warm)
        {
            failures.push(format!(
                "{tag}/{name}: the axioms listed: {:?} elaborated, {:?} loaded; held by the kernel with no body: {:?} elaborated, {:?} loaded",
                listed(&cold),
                listed(&warm),
                held(&cold),
                held(&warm)
            ));
        }
        let (cd, cx, cr) = census(&cold.globals);
        let (wd, wx, wr) = census(&warm.globals);
        for (kind, c, w) in [("definition", cd, wd), ("data", cx, wx), ("record", cr, wr)] {
            if c.len() != w.len() {
                failures.push(format!(
                    "{tag}/{name}: {} {kind}(s) elaborated, {} loaded",
                    c.len(),
                    w.len()
                ));
            }
            for ((cn, cc), (wn, wc)) in c.iter().zip(&w) {
                compared += 1;
                if cn != wn {
                    failures.push(format!("{tag}/{name}: {kind} order: {cn} vs {wn}"));
                    break;
                }
                if cc != wc {
                    failures.push(format!(
                        "{tag}/{name}: {kind} {cn} differs loaded vs elaborated\n  elaborated: {cc}\n  loaded:     {wc}"
                    ));
                }
            }
        }
        eprintln!(
            "ARTIFACT-IDENTITY-ORACLE: {tag}/{name}: {loaded} module(s) loaded; {} definitions, {} data declarations, {} records identical",
            census(&warm.globals).0.len(),
            census(&warm.globals).1.len(),
            census(&warm.globals).2.len()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    (compared, failures)
}

/// The library under lib/, every port tree under port/, and the fixture library `axioms`, each
/// on its own kernel thread.
#[test]
fn artifact_identity_oracle() {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut roots = vec![
        here.join("../../lib"),
        here.join("../../fixtures/surface/libraries/axioms"),
    ];
    if let Ok(rd) = std::fs::read_dir(here.join("../../port")) {
        let mut trees: Vec<PathBuf> = rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.join(antt_elab::project::PROJECT_FILE).exists())
            .collect();
        trees.sort();
        roots.extend(trees);
    }
    let workers: Vec<_> = roots
        .into_iter()
        .map(|root| {
            std::thread::spawn(move || {
                antt_terms::with_large_stack(move |stack| {
                    let (n, f) = compare_tree(&root, stack);
                    (root, n, f)
                })
            })
        })
        .collect();
    let mut failures = Vec::new();
    let mut compared = 0;
    for w in workers {
        let (root, n, f) = w
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        eprintln!(
            "ARTIFACT-IDENTITY-ORACLE: {n} item(s) compared under {}",
            root.display()
        );
        compared += n;
        failures.extend(f);
    }
    assert!(compared > 0, "no items compared");
    if !failures.is_empty() {
        panic!(
            "ARTIFACT-IDENTITY-ORACLE: {} failure(s):\n{}",
            failures.len(),
            failures.join("\n")
        );
    }
}
