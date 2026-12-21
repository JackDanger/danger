// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Globals::trust_report`: what a session admitted other than by its own kernel's check of a
//! body against a type, by name and by door.
use crate::build::*;
use antt_terms::globals::PreparedItem;

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

/// (The third door, a native extension, needs one compiled in: `crates/antt/tests/cli_native_flag.rs`
/// holds `antt report`'s `trust.native_extensions` to the extensions the run enabled.)
#[test]
fn a_fresh_session_is_clean_and_assumed_and_trusted_items_show_by_name() {
    let mut g = globals();
    assert!(
        g.trust_report().is_clean_under::<Decides>(),
        "the prelude is checked: {:?}",
        g.trust_report()
    );
    // an ordinary definition changes nothing
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    g.add_definition("checked", &[], t, b)
        .expect("Type 0 : Type 1");
    assert!(g.trust_report().is_clean_under::<Decides>());
    // a definition admitted by its type alone is an assumption
    let t = ty(&g, 0);
    let oops = g
        .add_assumed_definition("oops", &[], t)
        .expect("Type 0 is a type");
    assert_eq!(
        g.def(oops).expect("installed").admission,
        antt_terms::trust::Admission::Assumed,
        "an assumed definition does not read Checked"
    );
    let r = g.trust_report();
    assert_eq!(r.assumed.iter().map(|s| &**s).collect::<Vec<_>>(), ["oops"]);
    assert!(
        r.on_trust.is_empty() && r.native_extensions.is_empty() && !r.is_clean_under::<Decides>()
    );
    // an item installed without a check shows too, whatever its body
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let item = PreparedItem::Def(g.prepare_definition("unchecked", &[], t, b));
    let checking = g.begin_checking(&[&item]);
    checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            item,
        )
        .expect("scope-checked");
    assert_eq!(g.finish_checking(checking), 1);
    let r = g.trust_report();
    assert_eq!(r.assumed.iter().map(|s| &**s).collect::<Vec<_>>(), ["oops"]);
    assert_eq!(
        r.on_trust.iter().map(|s| &**s).collect::<Vec<_>>(),
        ["unchecked"]
    );
    assert_eq!(g.admitted_on_trust(), 1, "the count agrees with the names");
    let said = antt_text::words::in_words(&r).to_string();
    assert!(
        said.contains("oops") && said.contains("unchecked"),
        "{said}"
    );
}

#[test]
fn the_kernel_that_decides_is_named() {
    let r = globals().trust_report();
    assert!(r.decided_by.is_some_and(|it| it.1.contains("Judge")));
    assert!(!r.is_clean() && !r.is_clean_under::<u8>() && r.is_clean_under::<Decides>());
}
