// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The read recorder and group key (antt-elab `incr`), smoke-tested on the library: keys are a
//! function of the scoped group (the same file elaborated twice gives the same keys; every key
//! in a file is distinct), some group has reads, every read holds in the session that made it,
//! and a one-body edit makes exactly that group's key change and its body readers' reads stale;
//! then the reuse rule end to end on the same file: a second check installs every group, the
//! one-body edit re-elaborates exactly that group and its unfolders, and the result equals a
//! fresh `--no-cache` check's.

use antt_elab::session::{CheckOptions, check_path};

#[path = "../../antt-elab/tests/common/internal.rs"]
mod internal;

fn opts() -> CheckOptions {
    // reads are recorded only when a cache is in use (records are consulted through one): a
    // scratch directory, distinct per test process
    let dir = std::env::temp_dir().join(format!("antt-incr-smoke-{}", std::process::id()));
    CheckOptions {
        record_info: false,
        implicits_shown: false,
        no_advice: false,
        for_a_report: false,
        folds: None,
        heads: None,
        parts_of_the_goal: Vec::new(),
        whole_types: None,
        types_within: None,
        computed_types: false,
        normal_form_of: None,
        limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
        allow_holes: false,
        natives: antt_terms::native::NativeSet::default(),
        cache: Some(antt_elab::session::Cache { dir, threads: 0 }),
        cache_below: Vec::new(),
        passes: Vec::new(),
        carry: None,
        item_encoder: Default::default(),
        axioms: Default::default(),
        session_wanted: true,
        by_statement: true,
        keeps_records: |_, _| true,
        keeps_files: |_| true,
        shows_goals: |_, _| true,
        lists_tactics: |_| false,
        interfaces: Default::default(),
        progress: None,
        places: None,
        kernel: None,
    }
}

#[test]
fn keys_are_stable_and_reads_are_recorded() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lib/src")
        .canonicalize()
        .expect("lib/src")
        .join("Int.antt");
    let text = std::fs::read_to_string(&root).expect("lib/src/Int.antt");
    let a = internal::none_in(&root, check_path(&root, &text, opts()));
    let b = check_path(&root, &text, opts());
    assert!(a.stopped.is_none(), "{:?}", a.stopped);
    assert!(!a.group_records.is_empty(), "no groups recorded");
    let ka: Vec<_> = a
        .group_records
        .iter()
        .map(|g| (g.name.clone(), g.key))
        .collect();
    let kb: Vec<_> = b
        .group_records
        .iter()
        .map(|g| (g.name.clone(), g.key))
        .collect();
    assert_eq!(
        ka, kb,
        "keys differ between two elaborations of the same text"
    );
    // printed so that two separate runs (processes) of this test can be compared by eye or by
    // script: a key must not depend on anything of the process (addresses, ids, hash seeds)
    eprintln!("KEYS: {:?}", ka.iter().take(4).collect::<Vec<_>>());
    let mut keys: Vec<_> = ka.iter().map(|(_, k)| *k).collect();
    keys.sort_by_key(|d| d.expect("the module has a pack").0);
    keys.dedup();
    assert_eq!(keys.len(), ka.len(), "two groups of one file share a key");
    // a comment changes no key
    let c = check_path(&root, &format!("-- a leading comment\n{text}"), opts());
    let kc: Vec<_> = c
        .group_records
        .iter()
        .map(|g| (g.name.clone(), g.key))
        .collect();
    assert_eq!(ka, kc, "a leading comment changed a key");
    // most groups read something (the prelude at least); print a census for the log
    let with_reads = a
        .group_records
        .iter()
        .filter(|g| !g.reads.is_empty())
        .count();
    eprintln!(
        "{} groups, {} with reads; e.g. {:?}",
        a.group_records.len(),
        with_reads,
        a.group_records
            .iter()
            .find(|g| !g.reads.is_empty())
            .map(|g| (&g.name, &g.reads[..g.reads.len().min(5)]))
    );
    assert!(with_reads > 0);
    // no group records a read of its OWN declaration (its later tasks read what it just admitted;
    // those are filtered when the group is sealed)
    for gr in &a.group_records {
        // its declaration, its constructors ("Int.ℤ pos"), its derived and auxiliary items
        // ("Int.ℤ.elim", "Int.f.@where.g", …)
        let own = format!("Int.{}", gr.name);
        let is_own = |n: &str| {
            n == own
                || n.strip_prefix(own.as_str())
                    .is_some_and(|rest| rest.starts_with([' ', '.']))
        };
        let leaked: Vec<&str> = gr
            .reads
            .iter()
            .map(|r| &*r.name)
            .filter(|n| is_own(n))
            .collect();
        assert!(
            leaked.is_empty(),
            "group {} records reads of its own items: {leaked:?}",
            gr.name
        );
    }
    // and every recorded read HOLDS against the very session that produced it (the validity
    // check the reuse rule runs; a read that fails here could never let a record be reused)
    let mut by_name = antt_elab::hash::Map::new();
    for i in 0..a.table.len() {
        let g = antt_elab::ast::GlobalId(i as u32);
        let name = antt_elab::incr::stable_name(&a.table, &a.globals, g);
        let was = by_name.insert(name.clone(), g);
        assert!(was.is_none(), "two globals share the stable name {name}");
    }
    for gr in &a.group_records {
        let stale = antt_elab::incr::first_stale_read(
            &gr.reads,
            &|n: &str| by_name.get(n).copied(),
            &a.table,
            &a.globals,
        );
        assert!(
            stale.is_none(),
            "group {}: read {:?} does not hold in its own session",
            gr.name,
            stale
        );
    }
    // the other direction: change ONE declaration's body (sucℤ's last clause, to an equal term
    // written differently — still admitted) and the declarations that READ sucℤ's body must have
    // a stale read against the new session, while the ones that never mention it keep holding
    let text2 = text.replace(
        "suc_ℤ (negsuc (suc n)) = negsuc n",
        "suc_ℤ (negsuc (suc n)) = let r : ℤ = negsuc n in r",
    );
    assert_ne!(
        text2, text,
        "lib/src/Int.antt no longer contains the clause this test edits: suc_ℤ (negsuc (suc n)) = negsuc n"
    );
    let d = check_path(&root, &text2, opts());
    assert!(
        d.stopped.is_none() && d.decls.iter().all(|x| x.errors.is_empty()),
        "{:?}",
        d.decls.iter().find(|x| !x.errors.is_empty())
    );
    let mut by_name2 = antt_elab::hash::Map::new();
    for i in 0..d.table.len() {
        let g = antt_elab::ast::GlobalId(i as u32);
        by_name2.insert(antt_elab::incr::stable_name(&d.table, &d.globals, g), g);
    }
    let stale_after_edit: Vec<&str> = a
        .group_records
        .iter()
        .filter(|gr| {
            antt_elab::incr::first_stale_read(
                &gr.reads,
                &|n: &str| by_name2.get(n).copied(),
                &d.table,
                &d.globals,
            )
            .is_some()
        })
        .map(|gr| gr.name.as_str())
        .collect();
    eprintln!(
        "groups of the ORIGINAL whose reads fail against the EDITED session: {stale_after_edit:?}"
    );
    for gr in &a.group_records {
        if let Some(r) = antt_elab::incr::first_stale_read(
            &gr.reads,
            &|n: &str| by_name2.get(n).copied(),
            &d.table,
            &d.globals,
        ) {
            eprintln!(
                "  {} — first stale read: {:?} {} {:?}",
                gr.name, r.kind, r.name, r.hash
            );
        }
    }
    // exactly the groups whose recorded reads include sucℤ's BODY go stale (the others that
    // mention sucℤ read its interface only); the list is this file's unfolders of sucℤ
    assert_eq!(
        stale_after_edit,
        vec![
            "suc-pred",
            "pred-suc",
            "minus_one_plus_three",
            "+ℤ-suc_ℤ",
            "+ℤ_idl",
            "pos_suc+negsuc",
            "negsuc+pos_suc",
            "+ℤ_comm",
            "ℤ_ind",
            "neg_ℤ-suc_ℤ",
            "neg_ℤ-pred_ℤ",
            "pos-+ℤ-pos",
            "negsuc-eq",
            "suc_ℤ-*ℤ",
            "*ℤ_comm"
        ],
        "the groups invalidated by editing suc_ℤ's body"
    );
    // and the edited group's own key changed while the others' did not
    let kd: Vec<_> = d
        .group_records
        .iter()
        .map(|g| (g.name.clone(), g.key))
        .collect();
    let changed: Vec<&str> = ka
        .iter()
        .zip(&kd)
        .filter(|(x, y)| x != y)
        .map(|(x, _)| x.0.as_str())
        .collect();
    assert_eq!(
        changed,
        vec!["suc_ℤ"],
        "keys that changed under a one-body edit: {changed:?}"
    );
    // the scratch cache directory this test's sessions wrote
    if let Some(c) = opts().cache {
        let _ = std::fs::remove_dir_all(&c.dir);
    }
}

/// The reuse rule end to end on lib/src/Int.antt: a second check of the same text installs every
/// group from the first's records (nothing elaborated, same verdicts); after editing sucℤ's body
/// exactly sucℤ and its eight body-readers are elaborated and the rest installed; and the
/// reports equal a FRESH check's of the edited text apart from the reused marks and wall times.
#[test]
fn groups_are_reused_and_reuse_equals_fresh() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lib/src")
        .canonicalize()
        .expect("lib/src")
        .join("Int.antt");
    let text = std::fs::read_to_string(&root).expect("lib/src/Int.antt");
    // a cache of this test's own (the other test's runs must not feed it)
    let dir = std::env::temp_dir().join(format!("antt-incr-reuse-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let opts = || CheckOptions {
        record_info: false,
        implicits_shown: false,
        no_advice: false,
        for_a_report: false,
        folds: None,
        heads: None,
        parts_of_the_goal: Vec::new(),
        whole_types: None,
        types_within: None,
        computed_types: false,
        normal_form_of: None,
        limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED),
        allow_holes: false,
        natives: antt_terms::native::NativeSet::default(),
        cache: Some(antt_elab::session::Cache {
            dir: dir.clone(),
            threads: 0,
        }),
        cache_below: Vec::new(),
        passes: Vec::new(),
        carry: None,
        item_encoder: Default::default(),
        axioms: Default::default(),
        session_wanted: true,
        by_statement: true,
        keeps_records: |_, _| true,
        keeps_files: |_| true,
        shows_goals: |_, _| true,
        lists_tactics: |_| false,
        interfaces: Default::default(),
        progress: None,
        places: None,
        kernel: None,
    };
    // 1. cold: everything elaborated, records written
    let a = internal::none_in(&root, check_path(&root, &text, opts()));
    assert!(a.stopped.is_none());
    assert!(
        a.decls.iter().all(|d| !d.reused),
        "a cold check reused something"
    );
    let n = a.decls.len();
    // 2. same text again: everything installed
    let b = check_path(&root, &text, opts());
    assert!(b.stopped.is_none(), "{:?}", b.stopped);
    let elaborated: Vec<&str> = b
        .decls
        .iter()
        .filter(|d| !d.reused)
        .map(|d| d.name.as_str())
        .collect();
    assert!(
        elaborated.is_empty(),
        "re-elaborated on an unchanged text: {elaborated:?}"
    );
    assert_eq!(b.decls.len(), n);
    for (x, y) in a.decls.iter().zip(&b.decls) {
        assert_eq!(
            (&x.name, x.status, x.span, x.steps),
            (&y.name, y.status, y.span, y.steps)
        );
    }
    // 3. edit sucℤ's body: it and its body-readers elaborate, the rest install
    let text2 = text.replace(
        "suc_ℤ (negsuc (suc n)) = negsuc n",
        "suc_ℤ (negsuc (suc n)) = let r : ℤ = negsuc n in r",
    );
    let c = check_path(&root, &text2, opts());
    assert!(c.stopped.is_none());
    let elaborated: Vec<&str> = c
        .decls
        .iter()
        .filter(|d| !d.reused)
        .map(|d| d.name.as_str())
        .collect();
    assert_eq!(
        elaborated,
        vec![
            "suc_ℤ",
            "suc-pred",
            "pred-suc",
            "minus_one_plus_three",
            "+ℤ-suc_ℤ",
            "+ℤ_idl",
            "pos_suc+negsuc",
            "negsuc+pos_suc",
            "+ℤ_comm",
            "ℤ_ind",
            "neg_ℤ-suc_ℤ",
            "neg_ℤ-pred_ℤ",
            "pos-+ℤ-pos",
            "negsuc-eq",
            "suc_ℤ-*ℤ",
            "*ℤ_comm"
        ],
        "what a one-body edit re-elaborated"
    );
    // 4. and that equals a FRESH check of the edited text (no cache), reused marks apart
    let mut fresh_opts = opts();
    fresh_opts.cache = None;
    let f = check_path(&root, &text2, fresh_opts);
    assert_eq!(c.decls.len(), f.decls.len());
    for (x, y) in c.decls.iter().zip(&f.decls) {
        assert_eq!(
            (
                &x.name,
                x.status,
                x.span,
                x.steps,
                &x.noted,
                x.auxiliary.len()
            ),
            (
                &y.name,
                y.status,
                y.span,
                y.steps,
                &y.noted,
                y.auxiliary.len()
            ),
            "warm ≠ fresh for {}",
            x.name
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
