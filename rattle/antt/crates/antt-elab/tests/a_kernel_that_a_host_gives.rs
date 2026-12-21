// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `CheckOptions::kernel`: the kernel is asked, its word is not taken for the judge's, and the cache keeps kernels apart.

use antt_elab::session::kernel::{Given, is_clean, judge};
use antt_elab::session::{
    Cache, CheckOptions, MemoryModules, ModuleOrigin, Status, check_modules,
    trust_but_for_idle_axioms,
};
use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;
use antt_text::door::client::Client;

fn behind(g: Globals) -> Globals {
    g.before(TrustedAdmission::granted_by_the_user(), Client::of(judge()))
}

/// Whether anything came from the cache, and whether the session is clean.
fn check(cache: Option<&std::path::Path>, name: Option<&'static str>) -> (bool, bool) {
    let cache = cache.map(|dir| Cache {
        dir: dir.into(),
        threads: 0,
    });
    antt_terms::with_large_stack(move |stack| {
        let text = "data T : Type 0 where\n  t : T\n\nx : T\nx = t\n";
        let text = ("l.M".to_string(), text.to_string());
        let opts = CheckOptions {
            cache,
            kernel: name.map(|name| Given { name, behind }),
            ..CheckOptions::on(stack)
        };
        let mut modules = MemoryModules([text].into_iter().collect());
        let all = check_modules(&["l.M".into()], &mut modules, opts).expect("opens");
        let m = all.module("l.M").expect("its report");
        let trust = trust_but_for_idle_axioms(&all.globals);
        let cached = match &m.origin {
            ModuleOrigin::Source | ModuleOrigin::SourceCached => !trust.on_trust.is_empty(),
            ModuleOrigin::Artifact { .. } => true,
            other => panic!("{other:?}: {:?}", m.decls),
        };
        assert!(m.decls.iter().all(|d| d.status == Status::Admitted));
        (cached, is_clean(&trust))
    })
}

#[test]
fn the_judge_alone_is_clean() {
    assert_eq!(check(None, None), (false, true));
    assert_eq!(check(None, Some("other")), (false, false));
}

#[test]
fn the_cache_keeps_kernels_apart() {
    let dir = std::env::temp_dir().join(format!("antt-given-kernel-{}", std::process::id()));
    let names = [Some("a"), Some("a"), None, None, Some("b")];
    let cached = names.map(|name| check(Some(&dir), name).0);
    std::fs::remove_dir_all(&dir).expect("removed");
    assert_eq!(cached, [false, true, false, true, false]);
}

#[test]
fn a_session_with_no_kernel_says_so() {
    let mut session = antt_text::Session::on_stack(antt_terms::StackBudget::UNLIMITED);
    let refused = session
        .load("x : Type 1\nx = Type 0\n")
        .expect_err("no kernel");
    assert!(
        refused.to_string().contains("kernel::core_session"),
        "{refused}"
    );
}
