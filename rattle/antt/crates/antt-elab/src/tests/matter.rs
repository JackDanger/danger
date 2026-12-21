// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A message as data (`crate::matter`): what a Rust caller gets, and the audits that hold the words and the error to it.

use crate::matter::Matter;
use crate::matter::nested_recursion::{Around, Finding as Nested};
use crate::matter::not_strictly_positive::Finding as NotPositive;
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::message::{Door, Since};
use crate::session::{CheckOptions, Checked, check_file_with};

fn check(src: &'static str) -> Checked {
    antt_terms::with_large_stack(move |stack| check_file_with(src, CheckOptions::on(stack)))
}

const ROSE: &str = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ndata T : Type 0 where\n  leaf : T\n  node : List T → T\n";

/// A caller matches on the value and reads no word. EVERY FIELD IS ASSERTED: nothing else reads those that no word prints.
#[test]
fn a_caller_gets_the_finding_as_a_value() {
    let c = check(ROSE);
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let e = &t.errors[0];
    let Some(Matter::NestedRecursion(finding)) = e.message.matter() else {
        panic!("no matter: {}", e.words())
    };
    let Nested::InsideAnotherType {
        declared,
        written,
        around: Around::Data {
            named,
            constructors,
        },
    } = &**finding
    else {
        panic!("{finding:?}")
    };
    assert_eq!(written.text(), Some("List T"));
    assert_eq!(declared.0[0].spelled(), "T");
    assert_eq!(
        (named.spelled(), named.whole(), named.is_out_of_reach()),
        ("List", Some("scratch.T.List"), false)
    );
    let of_each: Vec<_> = (constructors.iter())
        .map(|c| (c.spelled(), c.whole()))
        .collect();
    assert_eq!(
        of_each,
        [
            ("nil", Some("scratch.T.nil")),
            ("cons", Some("scratch.T.cons"))
        ]
    );
    let matter = e.message.matter().expect("above");
    assert_eq!(
        (matter.code(), matter.kind()),
        ("nested-recursion", e.kind.clone())
    );
    assert!(!e.reclassed());
    assert_eq!(e.message.since(), Since::Whole);
    // (and as the report writes it)
    let written = in_the_report(e);
    assert_eq!(written["matter"]["code"], "nested-recursion");
    assert_eq!(written["matter"]["around"]["form"], "data");
    assert_eq!(
        written["matter"]["around"]["named"],
        serde_json::json!({"spelled": "List", "whole": "scratch.T.List", "module": "scratch.T"})
    );
    // (each name of the list has its module too)
    let constructors = written["matter"]["around"]["constructors"]
        .as_array()
        .expect("a list");
    assert!(
        !constructors.is_empty() && constructors.iter().all(|c| c["module"] == "scratch.T"),
        "{constructors:?}"
    );
    assert_eq!(written["matter"]["written"], "List T");
    assert!(written["matter"].get("since").is_none() && written["matter"].get("added").is_none());
}

/// An error's `terms` and `matter` as the report writes them, a place as its two bytes.
fn in_the_report(e: &crate::elab::error::ElabError) -> serde_json::Value {
    let mut o = serde_json::json!({});
    crate::report::terms_json(&mut o, &e.message);
    crate::report::matter_json(&mut o, &e.message, &|at| {
        serde_json::json!([at.start, at.end])
    });
    o
}

/// A value as large as its declaration: the report's `matter` keeps to its budget, ends the list early and says so. The value itself is whole. A name is never cut.
#[test]
fn the_reports_matter_keeps_to_its_budget() {
    let constructors: String = (0..1000).map(|k| format!("  c{k} : W A\n")).collect();
    let text = format!(
        "data W (A : Type 0) : Type 0 where\n{constructors}\ndata T : Type 0 where\n  leaf : T\n  node : W T → T\n"
    );
    let c = check(Box::leak(text.into_boxed_str()));
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let Some(Matter::NestedRecursion(finding)) = t.errors[0].message.matter() else {
        panic!("no matter")
    };
    let Nested::InsideAnotherType {
        around: Around::Data { constructors, .. },
        ..
    } = &**finding
    else {
        panic!("{}", t.errors[0].words())
    };
    assert_eq!(constructors.len(), 1000);
    let written = in_the_report(&t.errors[0]);
    assert_eq!(written["matter"]["cut"], true);
    let listed = written["matter"]["around"]["constructors"]
        .as_array()
        .expect("a list");
    assert!(
        !listed.is_empty() && listed.len() < 1000,
        "{}",
        listed.len()
    );
    // (the budget is of text; the keys and brackets around it are some few times as much)
    assert!(written["matter"].to_string().len() < 8 * crate::report::MATTER_CAP);
    // (and an ordinary one is not cut)
    let c = check(MISMATCH);
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    assert!(in_the_report(&x.errors[0])["matter"].get("cut").is_none());
}

/// The report's `matter`: a term is a place in the error's `terms`; a clause has its form, hyphened; what later code added is told; and a message with no matter has no key.
#[test]
fn the_report_writes_a_matter_with_its_terms_by_their_places() {
    let c = check(MISMATCH);
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let written = in_the_report(&x.errors[0]);
    assert_eq!(
        written["matter"],
        serde_json::json!({
            "code": "type-of-a-term",
            "expected": {"term": 0},
            "actual": {"term": 1},
            "a_cube_and_lines": null,
            "reason": [],
            "quoted_so_far": false,
        })
    );
    assert_eq!(
        (&written["terms"][0]["text"], &written["terms"][1]["text"]),
        (&serde_json::json!("ℕ"), &serde_json::json!("𝔹"))
    );
    // (words that are no data were added: the key says so, and the matter stays)
    let mut more = x.errors[0].clone();
    more.message.append(" and more");
    assert_eq!(in_the_report(&more)["matter"]["since"], "says-more");
    // (a message that was made of words)
    let plain =
        crate::elab::error::ElabError::new(x.errors[0].kind.clone(), x.errors[0].span, "words");
    assert!(in_the_report(&plain).get("matter").is_none());
}

/// What stands around the type, where no word prints its name: a record is named as a data type is, by its whole name, and as an operator by the operator.
#[test]
fn a_record_around_the_type_is_named_as_a_data_type_is() {
    for (field, spelled, whole) in [
        ("R T", "R", "scratch.T.R"),
        ("(T ⊠ T)", "◌⊠◌", "scratch.T.◌⊠◌"),
    ] {
        let text = format!(
            "record R (A : Type 0) : Type 0 where\n  f : A\n\ninfixr 5 ◌⊠◌\nrecord ◌⊠◌ (A B : Type 0) : Type 0 where\n  l : A\n  r : B\n\ndata T : Type 0 where\n  leaf : T\n  node : {field} → T\n"
        );
        let c = check(Box::leak(text.into_boxed_str()));
        let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
        let Some(Matter::NestedRecursion(finding)) = t.errors[0].message.matter() else {
            panic!("no matter: {}", t.errors[0].words())
        };
        let Nested::InsideAnotherType {
            around: Around::Record { named },
            ..
        } = &**finding
        else {
            panic!("{finding:?}")
        };
        assert_eq!(
            (named.spelled(), named.whole()),
            (spelled, Some(whole)),
            "{field}"
        );
    }
}

/// A call that changes a finished message says so, and by which door; the matter stays what was found.
#[test]
fn a_message_that_was_added_to_says_so() {
    let mut m = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    assert_eq!(m.since(), Since::Whole);
    let before = m.to_string();
    m.append(" — and more");
    assert_eq!(
        (m.since(), m.changed_by()),
        (Since::SaysMore, &[Door::Append][..])
    );
    assert_eq!(m.to_string(), format!("{before} — and more"));
    assert!(
        matches!(m.matter(), Some(Matter::NotStrictlyPositive(f)) if **f == NotPositive::LeftOfAnArrow)
    );
    // a message of code that is not converted has none
    let old = crate::message::Message::from(before.clone());
    assert!(old.matter().is_none() && old.since() == Since::Whole);
    // and says the same as the converted one
    assert_eq!(crate::message::Message::of(NotPositive::LeftOfAnArrow), old);
    // the plain reading of a message that shows no call is the reading: nothing has changed, and nothing is marked
    let plain = crate::message::Message::of(NotPositive::LeftOfAnArrow).plain();
    assert_eq!(plain.since(), Since::Whole);
    // nor does a call that was given nothing, or finds nothing to take out, mark anything
    let mut untouched = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    untouched.append(crate::message::Parts::default());
    untouched.drop_the_hints_on_unfolding();
    assert_eq!(untouched.since(), Since::Whole);
}

/// The audit is seen to fire: words that were changed with no word of it are caught where the message is spelled.
#[test]
fn the_audit_catches_words_that_were_changed_unseen() {
    let mut m = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    m.change_unseen();
    let caught = std::panic::catch_unwind(move || m.to_string());
    // (in a build that does not audit, nothing looks, and nothing panics)
    assert_eq!(caught.is_err(), crate::message::AUDITED);
}

/// Old beside new: a converted place whose words differ from what the old expression made is caught, by a second source.
#[test]
fn a_converted_place_that_says_other_than_it_did_is_caught() {
    use crate::elab::error::ElabError;
    let at = crate::span::Span::new(0, 1);
    let same = crate::message::Message::of(NotPositive::LeftOfAnArrow).to_string();
    let e = ElabError::of_checked(at, NotPositive::LeftOfAnArrow, || same.into());
    assert!(e.message.matter().is_some());
    let caught = std::panic::catch_unwind(move || {
        ElabError::of_checked(at, NotPositive::LeftOfAnArrow, || "other words".into())
    });
    assert_eq!(caught.is_err(), crate::message::AUDITED);
}

const MISMATCH: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata 𝔹 : Type 0 where\n  tt : 𝔹\n\nb : 𝔹\nb = tt\n\nx : ℕ\nx = b\n";

/// The commonest error: a typed root.
#[test]
fn a_type_mismatch_has_its_two_types_as_data() {
    let c = check(MISMATCH);
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let e = &x.errors[0];
    let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
        panic!("no matter: {}", e.words())
    };
    let Mismatch::OfATerm {
        expected,
        actual,
        a_cube_and_lines,
        reason,
        quoted_so_far,
    } = &**finding
    else {
        panic!("{finding:?}")
    };
    let print = |t: &crate::matter::ShownTerm| match t {
        crate::matter::ShownTerm::Term(t) => crate::message::antt_syntax::term(t),
        other => panic!("{other:?}"),
    };
    assert_eq!(
        (
            &*print(expected),
            &*print(actual),
            *a_cube_and_lines,
            *quoted_so_far
        ),
        ("ℕ", "𝔹", None, false)
    );
    assert!(reason.0.is_empty(), "{reason:?}");
    assert_eq!(e.message.matter().expect("above").code(), "type-of-a-term");
    assert!(
        e.words()
            .contains("expected type `ℕ`, but this has type `𝔹`"),
        "{}",
        e.words()
    );
    // (of two short types there is nothing to say on where they differ as printed: nothing was added, and nothing is noted)
    assert!(e.message.added().is_empty(), "{:?}", e.message.added());
    assert_eq!(
        e.message.since(),
        Since::Whole,
        "{}: {:?}",
        e.words(),
        e.message.changed_by()
    );
    assert!(!e.reclassed());
}

/// A definition with holes behind a mismatch: the hint names it, and the finding's reason has it as an item, with the whole name that no word prints.
#[test]
fn a_definition_with_holes_behind_a_mismatch_is_an_item_of_the_reason() {
    let c = antt_terms::with_large_stack(move |stack| {
        check_file_with(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nm : ℕ\nm = ?\n\nt : P m → P zero\nt x = x\n",
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            },
        )
    });
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let Some(Matter::TypeMismatch(finding)) = t.errors[0].message.matter() else {
        panic!("no matter: {}", t.errors[0].words())
    };
    let Mismatch::OfATerm { reason, .. } = &**finding else {
        panic!("{finding:?}")
    };
    let holed = (reason.0.iter()).find_map(|clause| match clause {
        crate::matter::reason::Clause::StandBySignature { definitions, .. } => Some(definitions),
        _ => None,
    });
    let [m] = holed.expect("told").as_slice() else {
        panic!("{reason:?}")
    };
    assert_eq!(
        (m.spelled(), m.whole(), m.is_out_of_reach()),
        ("m", Some("scratch.T.m"), false)
    );
    assert!(
        t.errors[0]
            .words()
            .contains("`m` stands by its signature alone"),
        "{}",
        t.errors[0].words()
    );
}

/// A definition that does not unfold behind a mismatch: the hint names it, and the finding's reason has it as an item, with what a trial run adds to the line and where the refusal
/// stands, which no word prints as such.
#[test]
fn a_definition_that_does_not_unfold_is_an_item_of_the_reason() {
    use crate::matter::reason::Clause;
    let c = check(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\ntwo : ℕ\ntwo = suc (suc zero)\n\nwants : P (suc zero) → ℕ\nwants x = zero\n\nt : P two → ℕ\nt x = wants x\n",
    );
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let Some(Matter::TypeMismatch(finding)) = t.errors[0].message.matter() else {
        panic!("no matter: {}", t.errors[0].words())
    };
    let Mismatch::OfATerm { reason, .. } = &**finding else {
        panic!("{finding:?}")
    };
    let [
        Clause::DoNotUnfold {
            may_be_unfolded,
            a_trial_unfolds,
            in_a_body,
            native,
            laws,
            barred,
        },
    ] = reason.0.as_slice()
    else {
        panic!("{reason:?}")
    };
    let [two] = may_be_unfolded.as_slice() else {
        panic!("{may_be_unfolded:?}")
    };
    assert_eq!(
        (two.named.spelled(), two.named.whole(), two.block.len()),
        ("two", Some("scratch.T.two"), 0)
    );
    let tried: Vec<_> = a_trial_unfolds.iter().map(|item| item.whole()).collect();
    assert_eq!(tried, [Some("scratch.T.two")]);
    assert!(*in_a_body && native.is_empty() && laws.is_none() && barred.is_empty());
    assert!(
        t.errors[0].words().contains("`two` does not unfold here"),
        "{}",
        t.errors[0].words()
    );
}

/// Forms of a reason that few texts reach, each through a plain mismatch of the declaration `t`: which clauses the reason has, in which order, and the
/// fields by which the forms differ.
#[test]
fn the_forms_of_a_reason_that_few_texts_reach() {
    use crate::matter::reason::{Clause, Solvers, Unnamed};
    let reason = |text: &'static str| -> Vec<Clause> {
        let c = antt_terms::with_large_stack(move |stack| {
            check_file_with(
                text,
                CheckOptions {
                    allow_holes: true,
                    ..CheckOptions::on(stack)
                },
            )
        });
        let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
        let Some(Matter::TypeMismatch(finding)) = t.errors[0].message.matter() else {
            panic!("no matter: {}", t.errors[0].words())
        };
        let Mismatch::OfATerm { reason, .. } = &**finding else {
            panic!("{finding:?}")
        };
        reason.0.clone()
    };
    let solvers = |clauses: &[Clause]| match clauses.first() {
        Some(Clause::WhyDifferent { why }) => (**why).clone(),
        other => panic!("{other:?}"),
    };
    let forms = |clauses: &[Clause]| -> Vec<&'static str> {
        clauses.iter().map(crate::matter::Shaped::variant).collect()
    };
    // two uses of one metavariable at different arguments had to be equal
    let found = solvers(&reason(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev idP : (n : ℕ) → P n\nidP n = mk n\n\nabbrev both3 : {n : ℕ} → P n → P n → P n → ℕ\nboth3 p q r = zero\n\nabbrev hole : {n : ℕ} → P n\nhole {n} = mk n\n\nabbrev ap2 : (ℕ → ℕ → ℕ) → ℕ\nap2 g = g zero zero\n\nabbrev t : ℕ\nt = let g : (a : ℕ) → P _ = λ a. hole in ap2 (λ u v. both3 (g u) (g v) (idP u))\n",
    ));
    assert!(
        matches!(
            &found,
            Solvers::OutOfScope {
                intersected: true,
                ..
            }
        ),
        "{found:?}"
    );
    // two prunings, each for another metavariable's sake
    let found = solvers(&reason(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\ndata R : ℕ → Type 0 where\n  mkR : (n : ℕ) → R n\n\nabbrev idP : (n : ℕ) → P n\nidP n = mk n\n\nabbrev top : {j : ℕ} → ((x : ℕ) → R j → ℕ) → ℕ\ntop f = zero\n\nabbrev mid : {k : ℕ} → ((y : ℕ) → R k → ℕ) → ℕ\nmid f = zero\n\nabbrev low2 : {n : ℕ} → R (suc n) → R (suc n) → P n → ℕ\nlow2 r s p = zero\n\nabbrev t : ℕ\nt = top (λ x r. mid (λ y s. low2 s r (idP y)))\n",
    ));
    assert!(
        matches!(&found, Solvers::OutOfScope { seen_also_by, intersected: false, .. } if seen_also_by.len() == 2),
        "{found:?}"
    );
    // what a nested action gave; the open place of a section; what the text binds as `_`
    let blank = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nabbrev idP : (n : ℕ) → P n\nidP n = mk n\n\nt : (n : ℕ) → P (suc n)\nt _ = idP zero\n";
    for (text, wanted) in [
        (blank, "BoundAsABlank"),
        (
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\ndata M (A : Type 0) : Type 0 where\n  ret : A → M A\n\nabbrev ◌>>=◌ : {A B : Type 0} → M A → (A → M B) → M B\n◌>>=◌ (ret a) f = f a\n\nabbrev get : ℕ → M ℕ\nget n = ret n\n\nabbrev th : (n : ℕ) → Vec ℕ n → ℕ\nth n v = n\n\nabbrev t : Vec ℕ zero → M ℕ\nt v = do ret (th (← get zero) v)\n",
            "GivenByAnAction",
        ),
        (
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata W : ℕ → Type 0 where\n  w0 : (n : ℕ) → W n\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : (x : ℕ) → W x → ℕ\nx ⊕ w = x\n\nt : W zero → ℕ → ℕ\nt v = (◌⊕ v)\n",
            "PlaceOfASection",
        ),
    ] {
        let clauses = reason(text);
        let variables = (clauses.iter()).find_map(|clause| match clause {
            Clause::NotInScope { variables } => Some(variables),
            _ => None,
        });
        let [one] = variables.expect("told").as_slice() else {
            panic!("{clauses:?}")
        };
        assert_eq!(crate::matter::Shaped::variant(one), wanted);
        if let Unnamed::BoundAsABlank { at, .. } = one {
            let at = at.at();
            assert_eq!(&blank[at.start as usize..at.end as usize], "_");
            assert_eq!(
                at.start as usize,
                blank.find("t _").expect("the clause") + 2
            );
        }
    }
    // a definition with holes, told among other clauses: after two that are text, and before another hint, each of the two a part of its own
    assert_eq!(
        forms(&reason(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\ndata V2 : ℕ → ℕ → Type 0 where\n  v2 : (a b : ℕ) → V2 a b\n\nabbrev m : ℕ\nm = ?\n\nabbrev k : (a b : ℕ) → Vec ℕ a → V2 a m → V2 b zero → ℕ\nk a b v x y = a\n\nabbrev t : {n : ℕ} → Vec ℕ n → V2 zero zero → ℕ\nt v w = k _ _ v w w\n"
        )),
        ["WhatIsShown", "NotInScope", "StandBySignature"]
    );
    assert_eq!(
        forms(&reason(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata V2 : ℕ → ℕ → Type 0 where\n  v2 : (a b : ℕ) → V2 a b\n\nc : ℕ\nc = zero\n\nabbrev m : ℕ\nm = ?\n\nabbrev t : V2 c m → V2 zero zero\nt x = x\n"
        )),
        ["StandBySignature", "DoNotUnfold"]
    );
}

/// [`check`] of `entry` beside other modules, each by its name and its text.
fn check_beside(modules: &[(&str, &str)], entry: &str) -> Checked {
    let modules: crate::hash::Map<String, String> = (modules.iter())
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .collect();
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        crate::session::check_with(
            &entry,
            crate::session::TEXT_MODULE,
            &mut crate::session::MemoryModules(modules),
            CheckOptions::on(stack),
        )
    })
}

/// The elaborator's names say which module declares the item: another module's, or the checked text's own.
#[test]
fn a_name_of_the_elaborators_has_the_module_that_declares_the_item() {
    use crate::matter::constructor_of_wrong_type::Finding as Wrong;
    let c = check_beside(
        &[
            (
                "N",
                "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
            ),
            ("M", "pub data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n"),
        ],
        "from N use ℕ, zero\nfrom M use 𝔹, true\n\ndata Own : Type 0 where\n  own : Own\n\na : 𝔹\na = zero\n\nb : ℕ\nb = true\n\nc : ℕ\nc = own\n",
    );
    assert!(
        c.stopped.is_none(),
        "{:?}",
        c.stopped.as_ref().map(|e| e.words().into_owned())
    );
    fn names(datum: &dyn crate::matter::Datum, out: &mut Vec<(String, Option<String>)>) {
        match datum.data() {
            crate::matter::Data::Name(item) => {
                if let Some(whole) = item.whole() {
                    out.push((whole.to_string(), item.module().map(str::to_string)));
                }
            }
            crate::matter::Data::Many(items) => items.into_iter().for_each(|item| names(item, out)),
            crate::matter::Data::Shaped(shaped) => shaped.fields(&mut |_, field| names(field, out)),
            _ => {}
        }
    }
    let named = |declaration: &str| -> Vec<(String, Option<String>)> {
        let d = (c.decls.iter())
            .find(|d| d.name == declaration)
            .expect("declared");
        let matter =
            (d.errors[0].message.matter()).unwrap_or_else(|| panic!("{}", d.errors[0].words()));
        assert!(
            matches!(matter, Matter::ConstructorOfWrongType(f) if matches!(**f, Wrong::OfAnotherDataType { .. })),
            "{matter:?}"
        );
        let mut out = Vec::new();
        matter.fields(&mut |_, field| names(field, &mut out));
        out
    };
    let of = |module: &str, name: &str| (format!("{module}.{name}"), Some(module.to_string()));
    let (a, b, own) = (named("a"), named("b"), named("c"));
    assert!(a.contains(&of("N", "ℕ")), "{a:?}");
    assert!(b.contains(&of("M", "𝔹")), "{b:?}");
    assert!(
        own.contains(&of(crate::session::TEXT_MODULE, "Own")),
        "{own:?}"
    );
}

/// Of an item of antt's built-in modules the module is told by the name, and by the children that the native extensions list.
#[test]
fn the_module_of_a_built_in_item() {
    for (whole, module) in [
        ("Prim.Dec", Some("Prim")),
        ("Prim.Dec.elim", Some("Prim")),
        ("Prim.Axiom.Lem", Some("Prim.Axiom")),
        ("Prim.Native.Nat.◌+◌", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.R.field", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.zero", Some("Prim.Native.Nat.min")),
        ("Prim.Native.Nat.min.@where.go", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.@unfold-1", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.@1", Some("Prim.Native.Nat")),
        ("Prim.Native.Nat.min.1", Some("Prim.Native.Nat.min")),
        (
            "Prim.Native.Nat.min.zero.@where.go",
            Some("Prim.Native.Nat.min"),
        ),
        ("Prim.Derive.refl", Some("Prim.Derive")),
        ("Prim", None),
    ] {
        let found = crate::session::builtin_module_of(whole, &["Prim.Native.Nat.min"]);
        assert_eq!(found, module, "{whole}");
    }
    // (and on a real text: the data type that declares `yes`)
    let c = check(
        "data Dec (A : Type 0) : Type 0 where\n  ok : Dec A\n\ndata ℕ : Type 0 where\n  zero : ℕ\n\nt : Dec ℕ\nt = yes\n",
    );
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let owners = &in_the_report(&t.errors[0])["matter"]["of"];
    assert_eq!(owners[0]["whole"], "Prim.Dec", "{owners}");
    assert_eq!(owners[0]["module"], "Prim", "{owners}");
}

/// What does not unfold, over several modules, where the words show less than the data: two functions that read alike, from two `mutual` blocks, are told in the order of what is said of
/// them, each with its block's whole names; and what this module may not unfold is told by the module, in the order of the names between their backticks.
#[test]
fn what_does_not_unfold_is_told_by_block_and_by_module() {
    use crate::matter::reason::Clause;
    const N: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data V2 : ℕ → ℕ → Type 0 where\n  v2 : (a b : ℕ) → V2 a b\n\npub data V6 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Type 0 where\n  v6 : (a b c d e f : ℕ) → V6 a b c d e f\n";
    let shut = |c: &Checked| -> Clause {
        let bad = (c.decls.iter())
            .find(|d| d.name == "bad")
            .expect("declared");
        let Some(Matter::TypeMismatch(finding)) = bad.errors[0].message.matter() else {
            panic!("no matter: {}", bad.errors[0].words())
        };
        let Mismatch::OfATerm { reason, .. } = &**finding else {
            panic!("{finding:?}")
        };
        let found = (reason.0.iter()).find(|clause| matches!(clause, Clause::DoNotUnfold { .. }));
        found.expect("told").clone()
    };
    let wholes = |items: &[crate::matter::NamedItem]| -> Vec<String> {
        (items.iter())
            .map(|item| item.whole().expect("known").to_string())
            .collect()
    };
    let c = check_beside(
        &[
            ("N", N),
            (
                "A",
                "from N use ℕ, zero, suc\n\nunfoldable mutual\n  pub f : ℕ → ℕ\n  f zero = zero\n  f (suc m) = a m\n  pub a : ℕ → ℕ\n  a zero = zero\n  a (suc m) = f m\n",
            ),
            (
                "B",
                "from N use ℕ, zero, suc\n\nunfoldable mutual\n  pub f : ℕ → ℕ\n  f zero = zero\n  f (suc m) = a' m\n  pub a' : ℕ → ℕ\n  a' zero = zero\n  a' (suc m) = f m\n",
            ),
        ],
        "from N use ℕ, zero, V2\n\nbad : V2 (A.f zero) (B.f zero) → V2 zero zero\nbad x = x\n",
    );
    let Clause::DoNotUnfold {
        may_be_unfolded,
        a_trial_unfolds,
        barred,
        ..
    } = shut(&c)
    else {
        unreachable!()
    };
    // ("`f` and `a'`" comes before "`f` and `a`": an apostrophe sorts before a backtick)
    let told: Vec<(Option<&str>, Vec<String>)> = (may_be_unfolded.iter())
        .map(|one| (one.named.whole(), wholes(&one.block)))
        .collect();
    assert_eq!(
        told,
        [
            (Some("B.f"), vec!["B.f".to_string(), "B.a'".to_string()]),
            (Some("A.f"), vec!["A.f".to_string(), "A.a".to_string()]),
        ]
    );
    // (what a trial run adds to the line, in the order in which the walk over the terms meets them)
    assert_eq!(wholes(&a_trial_unfolds), ["B.f", "A.f"]);
    assert!(barred.is_empty());
    let plain = |names: &[&str]| -> String {
        let each = (names.iter()).map(|n| format!("pub {n} : ℕ\n{n} = zero\n\n"));
        format!("from N use ℕ, zero\n\n{}", each.collect::<String>())
    };
    let c = check_beside(
        &[
            ("N", N),
            ("A", &plain(&["a", "a'"])),
            ("B", &plain(&["b", "b'"])),
        ],
        "from N use ℕ, zero, V6\nfrom A use a, a'\nfrom B use b, b'\n\nbad : V6 a' a b b' zero zero → V6 zero zero zero zero zero zero\nbad x = x\n",
    );
    let Clause::DoNotUnfold {
        may_be_unfolded,
        a_trial_unfolds,
        native,
        laws,
        barred,
        ..
    } = shut(&c)
    else {
        unreachable!()
    };
    assert!(may_be_unfolded.is_empty() && a_trial_unfolds.is_empty());
    assert!(native.is_empty() && laws.is_none());
    let told: Vec<(Option<&str>, Vec<String>)> = (barred.iter())
        .map(|one| (one.module.whole(), wholes(&one.definitions)))
        .collect();
    assert_eq!(
        told,
        [
            (Some("A"), vec!["A.a'".to_string(), "A.a".to_string()]),
            (Some("B"), vec!["B.b'".to_string(), "B.b".to_string()]),
        ]
    );
}

/// Which laws a native operation that does not compute is to be rewritten by.
#[test]
fn the_laws_of_a_native_operation_go_by_the_operations() {
    use crate::matter::reason::NativeLaws;
    use crate::report::native_laws;
    assert_eq!(
        native_laws(["Prim.Native.Nat.◌+◌", "Prim.Native.Nat.div"]),
        NativeLaws::UnaryClauses
    );
    assert_eq!(
        native_laws(["Prim.Native.Nat.div", "Prim.Native.Text.length"]),
        NativeLaws::OfTheNumbers
    );
    assert_eq!(
        native_laws(["Prim.Native.Text.length"]),
        NativeLaws::OfItsModule
    );
}

/// A constructor's argument lets a call give the expected type: where that is another data type, no index is named.
#[test]
fn another_data_type_that_a_call_gives_late_is_told_as_two_types() {
    let c = check(
        "data Ty : Type 0 where\n  base : Ty\n\ndata List (A : Type 0) : Type 0 where\n  lcons : A → List A → List A\n\n\
         data P : Ty → Type 0 where\n  p : P base\n\ndata Two (A B : Type 0) : Type 0 where\n  two : A → B → Two A B\n\n\
         abbrev at : (A : Type 0) → A → Ty\nat A a = base\n\n\
         fewer : Ty → List Ty → Ty\nfewer B G = (λ (x : _). at (search (Ty)) (lcons B x)) G\n\n\
         more : Ty → List Ty → Ty\nmore B G = (λ (x : _). at (search (Two Ty Ty)) (lcons B x)) G\n\n\
         indexed : Ty → List Ty → Ty\nindexed B G = (λ (x : _). at (search (P base)) (lcons B x)) G\n",
    );
    for (name, given) in [
        ("fewer", "Ty"),
        ("more", "Two Ty Ty"),
        ("indexed", "P base"),
    ] {
        let e = &(c.decls.iter())
            .find(|d| d.name == name)
            .expect("declared")
            .errors[0];
        let code = e.message.matter().map(|matter| matter.code());
        assert_eq!(code, Some("type-of-a-term"), "{}", e.words());
        let both = format!("expected type `{given}`, but this has type `List Ty`");
        assert!(e.words().contains(&both), "{}", e.words());
    }
}

/// What the session says of a constructor's index and the expected type's is data too, as in the test below of two types.
#[test]
fn what_the_two_indices_compute_to_is_an_addition() {
    use crate::matter::{Added, Compared, SideIs};
    let c = check(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev one : ℕ\none = suc zero\n\nabbrev two : ℕ\ntwo = suc one\n\ndata P : ℕ → Type 0 where\n  p : P one\n\nt : P two\nt = p\n",
    );
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let message = &t.errors[0].message;
    assert_eq!(
        message.matter().map(|matter| matter.code()),
        Some("index-of-a-constructor")
    );
    assert_eq!(message.since(), Since::Whole, "{}", t.errors[0].words());
    let Some(Added::WhatTheyCompute {
        compared: Compared::Indices,
        one,
        other,
        ..
    }) = message.added().last()
    else {
        panic!("{:?}: {}", message.added(), t.errors[0].words())
    };
    assert_eq!(
        (&one.is, &other.is),
        (&SideIs::OfTheConstructor, &SideIs::OfTheExpectedType)
    );
}

/// What the session puts before a mismatch's sentence, on what the two types compute to, is data: the message stays whole, and the two normal forms are terms of the addition, which
/// the refusal's own fields do not have.
#[test]
fn what_the_two_types_compute_to_is_an_addition() {
    use crate::matter::{Added, Compared, SideIs, Told};
    let c = check(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nabbrev one : ℕ\none = suc zero\n\nabbrev two : ℕ\ntwo = suc one\n\nt : P one → P two\nt x = x\n",
    );
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let message = &t.errors[0].message;
    assert_eq!(message.since(), Since::Whole, "{}", t.errors[0].words());
    let Some(Added::WhatTheyCompute {
        compared: Compared::Types,
        one,
        other,
        told,
    }) = message.added().last()
    else {
        panic!("{:?}: {}", message.added(), t.errors[0].words())
    };
    assert_eq!((&one.is, &other.is), (&SideIs::Expected, &SideIs::Found));
    assert!(one.computed && other.computed);
    let spelled = |term: &crate::matter::ShownTerm| -> String {
        crate::message::antt_syntax::part(&term.part()).to_string()
    };
    assert_eq!(*told, Told::Whole);
    assert_eq!(
        (&*spelled(&one.term), &*spelled(&other.term)),
        ("P 2", "P 1")
    );
    // (and as the report writes it: the two are among the error's terms)
    let written = in_the_report(&t.errors[0]);
    let added = written["matter"]["added"].as_array().expect("a list");
    let last = added.last().expect("one");
    assert_eq!(last["form"], "what-they-compute");
    assert_eq!(last["compared"]["form"], "types");
    assert!(last["one"]["term"]["term"].is_u64() && last["other"]["term"]["term"].is_u64());
    assert!(written["matter"].get("since").is_none());
    // (a side that holds something undetermined is not computed: it is told as it is quoted, and the datum says so)
    let c = check(
        "data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n\nabbrev T : 𝔹 → Type 0\nT true = 𝔹\nT false = 𝔹 → 𝔹\n\naxiom any : {A : Type 0} → A → A\n\nx : T true\nx = any\n",
    );
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let Some(Added::WhatTheyCompute { one, other, .. }) = x.errors[0].message.added().last() else {
        panic!("{:?}: {}", x.errors[0].message.added(), x.errors[0].words())
    };
    assert_eq!((one.computed, other.computed), (true, false));
    assert_eq!(spelled(&one.term), "𝔹");
    // (replayed, it follows an emptied clause)
    let mut emptied = crate::message::Message::of(NotPositive::LeftOfAnArrow);
    emptied.begin_as_printed(
        format!("{} two: ", crate::report::AS_PRINTED),
        String::new(),
    );
    emptied.begin_otherwise_as_printed(String::new());
    (x.errors[0].message.added().last().expect("above")).apply(&mut emptied);
    let nothing = crate::message::Part::AsPrinted(String::new());
    assert_eq!(emptied.found()[0], nothing);
    // (the other form, the one pair in which two long normal forms differ: `tests::unlike`)
}

/// What the session does afterward to a mismatch's hint on a definition that does not unfold is data too, and the message stays whole: a trial run with the definition unfolded is
/// refused no more, so its line leads; or, computed, the two sides differ whatever unfolds, so the hint is taken out of the words, while the matter still has its clause.
#[test]
fn what_becomes_of_a_hint_on_unfolding_is_an_addition() {
    use crate::matter::reason::Clause;
    use crate::matter::{Added, WhyDropped};
    const HEAD: &str = "data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nT : 𝔹 → Type 0\nT true = 𝔹\nT false = ℕ\n\nabbrev K : Type 0 → Type 0 → Type 0\nK a b = a\n\n";
    let refusal = |rest: &str| {
        let c = check(Box::leak(format!("{HEAD}{rest}").into_boxed_str()));
        let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
        x.errors[0].clone()
    };
    let hinted = |e: &crate::elab::error::ElabError| {
        let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
            panic!("no matter: {}", e.words())
        };
        let Mismatch::OfATerm { reason, .. } = &**finding else {
            panic!("{}", e.words())
        };
        (reason.0.iter()).any(|clause| matches!(clause, Clause::DoNotUnfold { .. }))
    };
    // (with `T` unfolded the declaration is admitted)
    let e = refusal("x : ℕ → T false\nx n = n\n");
    assert!(
        hinted(&e) && e.words().contains("does not unfold here"),
        "{}",
        e.words()
    );
    let borne = (e.message.added().iter()).find_map(|added| match added {
        Added::TheLineOfATrialThatPassed { line } => Some(line),
        _ => None,
    });
    let [t] = borne.expect("noted").as_slice() else {
        panic!("{:?}", e.message.added())
    };
    assert_eq!((t.spelled(), t.whole()), ("T", Some("scratch.T.T")));
    assert_eq!(
        e.message.since(),
        Since::Whole,
        "{:?}",
        e.message.changed_by()
    );
    assert!(
        (e.message.found().iter()).any(|part| matches!(part, crate::message::Part::ToDo(_))),
        "{:?}",
        e.message.found()
    );
    // (the type as it is quoted shows `T`; computed, the two are `𝔹 × 𝔹` and `ℕ × 𝔹`, and no line helps)
    let e = refusal("x : ℕ × 𝔹 → K 𝔹 (T true) × 𝔹\nx n = n\n");
    assert!(
        hinted(&e) && !e.words().contains("does not unfold here"),
        "{}",
        e.words()
    );
    assert!(
        (e.message.added().iter()).any(|added| matches!(
            added,
            Added::HintsOnUnfoldingDropped {
                why: WhyDropped::NothingWaits
            }
        )),
        "{:?}",
        e.message.added()
    );
    assert_eq!(
        e.message.since(),
        Since::Whole,
        "{:?}",
        e.message.changed_by()
    );
    // (In the report the entry that takes the hint back is not what a long field crowds out of the key's budget: here the hint names 120 long names.)
    let name = |k: usize| format!("d{k}{}", "x".repeat(150));
    let sealed: String = (0..120)
        .map(|k| format!("{0} : 𝔹\n{0} = true\n\n", name(k)))
        .collect();
    let all = (0..120).fold("𝔹".to_string(), |rest, k| {
        format!("P {} × ({rest})", name(k))
    });
    let e = refusal(&format!(
        "data P : 𝔹 → Type 0 where\n  mk : (b : 𝔹) → P b\n\n{sealed}x : ℕ × 𝔹 → K 𝔹 ({all}) × 𝔹\nx n = n\n"
    ));
    assert!(hinted(&e), "{}", e.words());
    let written = in_the_report(&e);
    assert_eq!(written["matter"]["cut"], true);
    let added = written["matter"]["added"].as_array().into_iter().flatten();
    assert!(
        { added }.any(|entry| entry["form"] == "hints-on-unfolding-dropped"),
        "{}",
        written["matter"]["added"]
    );
}

/// Two types that the message's cap cuts, and that part beyond it: the clause in front is made of the two printed further, and the entry holds those, which no word prints whole.
#[test]
fn where_two_long_types_part_further_on_is_an_addition() {
    use crate::matter::Added;
    let long = "l".repeat(200);
    let nest = |inmost: &str| {
        format!(
            "{}{inmost}{}",
            format!("({long} ").repeat(40),
            ")".repeat(40)
        )
    };
    let text = format!(
        "data T : Type 0 where\n  a : T\n  b : T\n  {long} : T → T\n\ndata Q : T → Type 0 where\n  q : (x : T) → Q x\n\nt : Q {} → Q {}\nt x = x\n",
        nest("a"),
        nest("b")
    );
    let c = check(Box::leak(text.into_boxed_str()));
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let message = &t.errors[0].message;
    let Some(Added::WhereTheSidesDifferFurtherOn {
        expected,
        actual,
        expected_further,
        actual_further,
    }) = message.added().first()
    else {
        panic!("{:?}", message.changed_by())
    };
    let spelled = |term: &crate::matter::ShownTerm| -> String {
        crate::message::antt_syntax::part(&term.part()).to_string()
    };
    // (as they are quoted the two read alike; printed further they part, at `b` and `a`)
    assert_eq!(spelled(expected), spelled(actual));
    assert!(spelled(expected_further).len() > spelled(expected).len());
    assert_ne!(spelled(expected_further), spelled(actual_further));
    assert_eq!(message.since(), Since::Whole, "{:?}", message.changed_by());
    // (spelled, so that the audit makes the message again of its matter and entries)
    assert!(
        t.errors[0].words().starts_with("as printed, "),
        "{}",
        t.errors[0].words()
    );
    // WHERE THE LONGER PRINTS SAY NOTHING, here for a name with a backtick further on, the clause is made of the two as they are quoted, the expected one first.
    let nest = |inmost: &str| {
        format!(
            "{}{inmost}{}",
            format!("({long} ").repeat(40),
            ")".repeat(40)
        )
    };
    let text = format!(
        "data T : Type 0 where\n  a : T\n  b : T\n  «x`y» : T\n  {long} : T → T\n\ndata W : T → T → Type 0 where\n  w : (x y : T) → W x y\n\nt : W a {0} → W b {0}\nt x = x\n",
        nest("«x`y»")
    );
    let c = check(Box::leak(text.into_boxed_str()));
    let t = (c.decls.iter()).find(|d| d.name == "t").expect("declared");
    let message = &t.errors[0].message;
    assert!(
        matches!(
            message.added().first(),
            Some(Added::WhereTheSidesDifferFurtherOn { .. })
        ),
        "{:?}",
        message.changed_by()
    );
    // (both are long, so the pair at which conversion parts them leads)
    assert_eq!(
        message.since(),
        Since::SaysMore,
        "{:?}",
        message.changed_by()
    );
    let said = t.errors[0].words();
    // (which term stands at which label: the expected type has `b`, the text's has `a`. That the replay has them so too is held by the audit, since the error was spelled)
    assert!(
        said.contains("; as printed, ")
            && said.contains("`b` (expected)")
            && said.contains("`a` (found)"),
        "{}",
        preview_of(&said)
    );
}

/// The first 400 bytes of a long sentence, for a failing assert.
fn preview_of(said: &str) -> &str {
    let mut end = said.len().min(400);
    while !said.is_char_boundary(end) {
        end -= 1;
    }
    &said[..end]
}

/// A refusal that is told anew, as antt's own fault, is a finding that HOLDS the old message, whole: its words stand in the new sentence, all else that it held is the new
/// message's, and its own matter is there to be read. Told anew a second time, the innermost keeps its words alone: two levels and no more.
#[test]
fn a_refusal_told_anew_holds_the_old_message() {
    use crate::matter::internal::Finding as Internal;
    // (a mismatch with a hint that a trial bears out: so the old message has a matter, entries, and a part that leads the lines)
    let c = check(
        "data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nT : 𝔹 → Type 0\nT true = 𝔹\nT false = ℕ\n\nx : ℕ → T false\nx n = n\n",
    );
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let old = x.errors[0].clone();
    let (old_words, old_entries) = (old.words().into_owned(), old.message.added().len());
    assert!(old_entries > 0, "{old_words}");
    let anew = |e: crate::elab::error::ElabError| {
        e.told_anew(|refusal| Internal::ImportedModuleStoppedOnAFaultOfAntt { refusal })
    };
    let told = anew(old.clone());
    assert_eq!(told.kind, crate::elab::error::ElabErrorKind::Internal);
    assert!(!told.reclassed());
    assert_eq!(
        (told.span, &told.related, &told.sides),
        (old.span, &old.related, &old.sides)
    );
    // (spelled: so the audit makes the message again of its matter)
    let said = told.words().into_owned();
    assert_eq!(said, old_words);
    assert_eq!(told.message.since(), Since::Whole);
    assert_eq!(told.message.advice(), old.message.advice());
    let held = |e: &crate::elab::error::ElabError| match e.message.matter() {
        Some(Matter::Internal(finding)) => match &**finding {
            Internal::ImportedModuleStoppedOnAFaultOfAntt { refusal } => refusal.clone(),
            other => panic!("{other:?}"),
        },
        _ => panic!("no matter of Internal's"),
    };
    let inner = held(&told);
    assert_eq!(*inner.message(), old.message);
    assert_eq!(*inner.kind(), old.kind);
    assert_eq!(
        inner.message().matter().map(Matter::code),
        Some("type-of-a-term")
    );
    assert_eq!(inner.message().added().len(), old_entries);
    // (in the report: the old matter under the field, and its terms are among the error's own)
    let written = in_the_report(&told);
    let within = &written["matter"]["refusal"]["matter"];
    assert_eq!(
        written["matter"]["code"],
        "imported-module-stopped-on-a-fault-of-antt"
    );
    assert_eq!(within["code"], "type-of-a-term");
    assert_eq!(written["matter"]["refusal"]["kind"], "TypeMismatch");
    assert!(
        within["expected"]["term"].is_u64() && within["actual"]["term"].is_u64(),
        "{within}"
    );
    assert!(
        within["added"]
            .as_array()
            .is_some_and(|all| all.len() == old_entries),
        "{within}"
    );
    // TWICE: what the second holds has a matter that holds a message, so it is held with its words alone
    let twice = anew(told.clone());
    assert!(twice.words().ends_with(&said), "{}", twice.words());
    assert!(held(&twice).message().matter().is_none());
    assert_eq!(
        in_the_report(&twice)["matter"]["refusal"]["matter"],
        serde_json::Value::Null
    );
}

/// THE TWO SIDES SWAPPED IN THE DATA, while the sentence reads right: the audit of the error catches it, since the error has its own two sides.
#[test]
fn two_types_swapped_in_the_data_are_caught() {
    let c = check(MISMATCH);
    let x = (c.decls.iter()).find(|d| d.name == "x").expect("declared");
    let good = x.errors[0].clone();
    let Some(Matter::TypeMismatch(finding)) = good.message.matter() else {
        panic!("no matter")
    };
    let Mismatch::OfATerm {
        expected,
        actual,
        a_cube_and_lines,
        reason,
        quoted_so_far,
    } = (**finding).clone()
    else {
        panic!("{finding:?}")
    };
    let mut swapped = good.clone();
    swapped.message = crate::message::Message::of(Mismatch::OfATerm {
        expected: actual,
        actual: expected,
        a_cube_and_lines,
        reason,
        quoted_so_far,
    });
    let caught = std::panic::catch_unwind(move || swapped.words().into_owned());
    assert_eq!(caught.is_err(), crate::message::AUDITED);
    let _ = good.words();
}

/// Two long types that differ in one argument: the clause in front is an addition that is data too, and the audit makes it again.
#[test]
fn the_clause_on_where_two_types_differ_is_an_addition_that_is_data() {
    let c = check(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata AFamilyOverTwoNaturalNumbersWithAVeryLongName : ℕ → ℕ → Type 0 where\n  mk : (n m : ℕ) → AFamilyOverTwoNaturalNumbersWithAVeryLongName n m\n\nabbrev takes : (n : ℕ) → AFamilyOverTwoNaturalNumbersWithAVeryLongName (suc (suc n)) (suc n) → ℕ\ntakes n p = zero\n\nabbrev only : (n : ℕ) → AFamilyOverTwoNaturalNumbersWithAVeryLongName (suc (suc n)) n → ℕ\nonly n p = takes n p\n",
    );
    let only = (c.decls.iter())
        .find(|d| d.name == "only")
        .expect("declared");
    let e = &only.errors[0];
    assert!(
        e.words()
            .starts_with("as printed, the two types differ only where"),
        "{}",
        e.words()
    );
    assert!(
        matches!(e.message.matter(), Some(Matter::TypeMismatch(_))),
        "{}",
        e.words()
    );
    assert!(
        matches!(
            e.message.added(),
            [crate::matter::Added::WhereTheSidesDiffer { .. }, ..]
        ),
        "{:?}",
        e.message.added()
    );
    if crate::message::AUDITED && e.message.since() == Since::Whole {
        use std::sync::atomic::Ordering::Relaxed;
        let before = crate::message::LOOKS_WITH_AN_ADDITION.load(Relaxed);
        let _ = e.words();
        assert!(crate::message::LOOKS_WITH_AN_ADDITION.load(Relaxed) > before);
    }
}

/// The other finding of the family, with its fields.
#[test]
fn what_is_headed_by_no_type_is_told_with_its_fields() {
    let c = check("data T : Type 0 where\n  leaf : T\n  node : (T , T) → T\n");
    let t = (c.decls.iter()).find(|d| d.name == "T").expect("declared");
    let e = &t.errors[0];
    let Some(Matter::NotASignature(finding)) = e.message.matter() else {
        panic!("no matter: {}", e.words())
    };
    let crate::matter::not_a_signature::Finding::NotAFieldsForm { declared, written } = &**finding
    else {
        panic!("{finding:?}")
    };
    // (the author's tokens, joined anew on one line: `Elab::source_of`)
    assert_eq!(written.text(), Some("(T, T)"));
    assert_eq!(
        (
            declared.0.len(),
            declared.0[0].spelled(),
            declared.0[0].whole()
        ),
        (1, "T", None)
    );
    assert_eq!(
        e.message.matter().expect("above").code(),
        "field-not-of-the-form"
    );
}
