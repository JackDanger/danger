// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A prepared item belongs to the session that prepared it: its terms are indices into THAT
//! session's arena, so every door that takes one refuses another session's item, in release
//! builds too.
use crate::build::*;
use antt_terms::globals::PreparedItem;

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

/// `thm : Type 1 = Type 0`, prepared honestly by `g`.
fn thm(g: &mut Globals) -> antt_terms::globals::PreparedDef {
    let (t, b) = (ty(g, 1), ty(g, 0));
    g.prepare_definition("thm", &[], t, b)
}

fn unit_record() -> antt_terms::record::RecordSig {
    antt_terms::record::RecordSig {
        name: "Top".into(),
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        fields: vec![],
    }
}

/// What a refusal said (a formatted `assert!` panics with a `String`).
fn words(refusal: &(dyn std::any::Any + Send)) -> &str {
    refusal
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| refusal.downcast_ref::<&str>().copied())
        .unwrap_or("")
}

/// Two fresh sessions hold the same prelude, so an item prepared by `a` names indices that `b`
/// also has (after `b` builds two nodes there, in its OPEN segment).
#[test]
#[should_panic(
    expected = "Globals::begin_checking: the prepared item `thm` was prepared by ANOTHER SESSION"
)]
fn a_definition_prepared_by_another_session_is_refused() {
    let (mut a, mut b) = (globals(), globals());
    let item = PreparedItem::Def(thm(&mut a));
    let _ = (ty(&b, 1), ty(&b, 0));
    let _ = b.begin_checking(&[&item]);
}

/// A data declaration's DERIVED terms (sorts, constructors, eliminators) are built by
/// `prepare_data` in the preparing session's arena and never derived again by the
/// check; in another session they would be whatever sits there.
#[test]
#[should_panic(
    expected = "Globals::begin_checking: the prepared item `ℕ` was prepared by ANOTHER SESSION"
)]
fn a_load_refuses_another_sessions_item_when_it_begins() {
    let (mut a, mut b) = (globals(), globals());
    let item = PreparedItem::Data(a.prepare_data(super::data::nat_sig()));
    let _ = b.begin_checking(&[&item]);
}

#[test]
#[should_panic(expected = "Worker::check: the prepared item `Top` was prepared by ANOTHER SESSION")]
fn a_loads_worker_refuses_another_sessions_item() {
    let (mut a, mut b) = (globals(), globals());
    let foreign = PreparedItem::Record(a.prepare_record(&unit_record()));
    let own = PreparedItem::Def(thm(&mut b));
    let checking = b.begin_checking(&[&own]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(foreign);
}

#[test]
#[should_panic(
    expected = "Worker::admit_trusted: the prepared item `thm` was prepared by ANOTHER SESSION"
)]
fn trusted_admission_refuses_another_sessions_item() {
    let (mut a, mut b) = (globals(), globals());
    let foreign = PreparedItem::Def(thm(&mut a));
    let own = PreparedItem::Def(thm(&mut b));
    let checking = b.begin_checking(&[&own]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            foreign,
        );
}

type Maker = fn(&mut Globals) -> PreparedItem;

/// The seven kinds of prepared item, each made by `g`.
const ITEMS: [(&str, Maker); 7] = [
    ("a definition", |g| PreparedItem::Def(thm(g))),
    ("a definition with no body", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_assumed_definition("hyp", &[], t))
    }),
    ("a sealed constant", |g| {
        let (a, u, top) = (ty(g, 1), ty(g, 0), g.terms().add(Tm::CofTop));
        let t = g.terms().add(Tm::SubTy(a, top, u));
        PreparedItem::Def(g.prepare_sealed_definition("seal", &[], t))
    }),
    ("a proposition symbol", |g| {
        let top = g.terms().add(Tm::CofTop);
        PreparedItem::Def(g.prepare_symbol("sym", top))
    }),
    ("a definition whose body is withheld", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_withheld_definition("later", &[], t, &[]))
    }),
    ("a data declaration", |g| {
        PreparedItem::Data(g.prepare_data(super::data::nat_sig()))
    }),
    ("a record", |g| {
        PreparedItem::Record(g.prepare_record(&unit_record()))
    }),
];

/// What `door` said in refusing (it must panic).
fn refusal(door: impl FnOnce()) -> String {
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(door))
        .expect_err("another session's thing is refused");
    words(&*refused).to_string()
}

/// Each kind of item of a session that is gone, at each door that takes an item, of a
/// later session: refused in the words of the session check. The later session then admits its own.
#[test]
fn a_dead_sessions_item_is_refused_at_every_door() {
    let unlimited = antt_terms::StackBudget::UNLIMITED;
    let grant = antt_terms::trust::TrustedAdmission::granted_by_the_user;
    for (kind, make) in ITEMS {
        for door in [
            "Worker::check",
            "Worker::admit_trusted",
            "Worker::check on another thread",
        ] {
            let item = make(&mut globals());
            let mut b = globals();
            let said = refusal(|| drop(b.begin_checking(&[&item])));
            assert!(said.contains("ANOTHER SESSION"), "{kind}: {said}");
            let own = PreparedItem::Def(thm(&mut b));
            let l = b.begin_checking(&[&own]);
            let said = refusal(|| match door {
                "Worker::check" => drop(l.worker(unlimited).check(item)),
                "Worker::admit_trusted" => drop(l.worker(unlimited).admit_trusted(grant(), item)),
                _ => std::thread::scope(|s| {
                    let on_a_thread = s.spawn(|| drop(l.worker(unlimited).check(item)));
                    std::panic::resume_unwind(on_a_thread.join().expect_err("refused there"))
                }),
            });
            assert!(said.contains("ANOTHER SESSION"), "{kind} at {door}: {said}");
            // the refusal changed nothing: b still admits its own item
            l.worker(unlimited).check(own).verdict.expect("b's own");
            assert_eq!(b.finish_checking(l), 1, "{kind} at {door}");
        }
    }
}

/// A load of a session that is gone: a later session does not finish it, and its worker does not
/// take the later session's item.
#[test]
fn a_dead_sessions_load_is_anothers() {
    let load = {
        let mut a = globals();
        let item = PreparedItem::Def(thm(&mut a));
        a.begin_checking(&[&item])
    };
    let mut b = globals();
    let own = PreparedItem::Def(thm(&mut b));
    let said = refusal(|| drop(load.worker(antt_terms::StackBudget::UNLIMITED).check(own)));
    assert!(said.contains("ANOTHER SESSION"), "{said}");
    let said = refusal(|| {
        let _ = b.finish_checking(load);
    });
    assert!(said.contains("begun on another session"), "{said}");
}

/// The same session's own items go through a load's doors.
#[test]
fn a_sessions_own_items_are_admitted_at_every_door() {
    let mut g = globals();
    let items = [
        PreparedItem::Def(thm(&mut g)),
        PreparedItem::Data(g.prepare_data(super::data::nat_sig())),
        PreparedItem::Record(g.prepare_record(&unit_record())),
    ];
    common::loaded(&mut g, items).expect("thm, ℕ and Top");
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let item = PreparedItem::Def(g.prepare_definition("thm2", &[], t, b));
    let checking = g.begin_checking(&[&item]);
    let out = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(item);
    out.verdict.expect("thm2 checks");
    assert_eq!(g.finish_checking(checking), 1);
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let item = PreparedItem::Def(g.prepare_definition("thm3", &[], t, b));
    let checking = g.begin_checking(&[&item]);
    checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            item,
        )
        .expect("thm3 is admitted on trust");
    assert_eq!(g.finish_checking(checking), 1);
}

/// A load checks exactly the items it was begun with. An item of the SAME session that is not one
/// of them is refused: here a prepared `x` that was kept past `abandon_prepared`. Its id is spent,
/// so it is the id of neither of the load's items, one of which is named `x` too.
#[test]
#[should_panic(
    expected = "Worker::check: the prepared item `x` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH"
)]
fn a_loads_worker_takes_only_the_items_it_was_begun_with() {
    let mut g = globals();
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let stale = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    g.abandon_prepared();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let x = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    assert!(
        stale.item() != a.item() && stale.item() != x.item(),
        "a spent id was issued again"
    );
    let checking = g.begin_checking(&[&a, &x]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(stale);
}

/// The same for an item prepared AFTER the load began: it is not on the board at all.
#[test]
#[should_panic(expected = "NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH")]
fn an_item_prepared_after_the_load_began_is_not_of_it() {
    let mut g = globals();
    let own = PreparedItem::Def(thm(&mut g));
    let checking = g.begin_checking(&[&own]);
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let late = PreparedItem::Def(g.prepare_definition("late", &[], t, b));
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(late);
}

/// And for an item prepared BEFORE the load began but left out of the list handed to
/// `begin_checking`: the same worded refusal, not whatever its unlisted id happens to meet.
#[test]
#[should_panic(expected = "NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH")]
fn an_item_left_out_of_the_loads_list_is_not_of_it() {
    let mut g = globals();
    let own = PreparedItem::Def(thm(&mut g));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let left_out = PreparedItem::Def(g.prepare_definition("left_out", &[], t, b));
    let checking = g.begin_checking(&[&own]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .check(left_out);
}

/// The on-trust door of a load holds the same line: the stale `x` of
/// `a_loads_worker_takes_only_the_items_it_was_begun_with` is refused there too, before its scope pass or anything else runs.
#[test]
#[should_panic(
    expected = "Worker::admit_trusted: the prepared item `x` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS BEGUN WITH"
)]
fn a_loads_on_trust_door_takes_only_the_items_it_was_begun_with() {
    let mut g = globals();
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let stale = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    g.abandon_prepared();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let checking = g.begin_checking(&[&a]);
    let _ = checking
        .worker(antt_terms::StackBudget::UNLIMITED)
        .admit_trusted(
            antt_terms::trust::TrustedAdmission::granted_by_the_user(),
            stale,
        );
}

/// A load's LIST is held to the order the items were prepared in, each once, in release builds
/// too: `finish_checking` installs by position in it. Here the stale `x` of
/// `a_loads_worker_takes_only_the_items_it_was_begun_with` is put IN the list, after the load's
/// own two: every checked item would then be "of the load", two of them named `x`.
#[test]
#[should_panic(
    expected = "begin_checking: the prepared item `x` was prepared before its id was spent"
)]
fn a_stale_item_listed_in_the_load_is_refused_where_the_load_begins() {
    let mut g = globals();
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let stale = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    g.abandon_prepared();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let x = PreparedItem::Def(g.prepare_definition("x", &[], t, b));
    let _ = g.begin_checking(&[&a, &x, &stale]);
}

/// And a list in another order than the `prepare_…` calls: installed by position, `later` would
/// become the definition that terms built against `first`'s id name.
#[test]
#[should_panic(expected = "begin_checking: the definition `later` is LISTED OUT OF ITS PLACE")]
fn a_list_out_of_order_is_refused_where_the_load_begins() {
    let mut g = globals();
    let (t, b) = (ty(&g, 2), ty(&g, 1));
    let first = PreparedItem::Def(g.prepare_definition("first", &[], t, b));
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let later = PreparedItem::Def(g.prepare_definition("later", &[], t, b));
    let _ = g.begin_checking(&[&later, &first]);
}

/// The order is held ACROSS kinds too: an item's names are judged against what was before it
/// when it was prepared, so a definition and a record of one name listed record-first would each
/// find the name free, and both would be installed.
#[test]
#[should_panic(expected = "begin_checking: the record `clash` is LISTED OUT OF ITS PLACE")]
fn kinds_listed_in_another_order_than_prepared_are_refused_where_the_load_begins() {
    let mut g = globals();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let def = PreparedItem::Def(g.prepare_definition("clash", &[], t, b));
    let mut sig = unit_record();
    sig.name = "clash".into();
    let record = PreparedItem::Record(g.prepare_record(&sig));
    let _ = g.begin_checking(&[&record, &def]);
}

/// And a stale item of one kind beside a fresh item of another, in an order that looks right:
/// the stale definition is refused by its serial.
#[test]
#[should_panic(
    expected = "begin_checking: the prepared item `clash` was prepared before its id was spent"
)]
fn a_stale_item_of_another_kind_listed_before_a_fresh_one_is_refused_where_the_load_begins() {
    let mut g = globals();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let stale = PreparedItem::Def(g.prepare_definition("clash", &[], t, b));
    g.abandon_prepared();
    let mut sig = unit_record();
    sig.name = "clash".into();
    let record = PreparedItem::Record(g.prepare_record(&sig));
    let _ = g.begin_checking(&[&stale, &record]);
}

/// A stale item listed alone: `late` is kept across `abandon_prepared`, which spent its id, and is
/// refused by its serial, in the words for what the caller did. (Refusing every stale item keeps
/// "which items is this one built against" from depending on what was prepared and abandoned
/// between.)
#[test]
#[should_panic(
    expected = "begin_checking: the prepared item `late` was prepared before its id was spent"
)]
fn a_stale_item_listed_alone_is_refused_where_the_load_begins() {
    let mut g = globals();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let late = PreparedItem::Def(g.prepare_definition("late", &[], t, b));
    g.abandon_prepared();
    let _ = g.begin_checking(&[&late]);
}

/// One item listed twice: its second place is not where it was prepared.
#[test]
#[should_panic(expected = "begin_checking: the definition `a` is LISTED OUT OF ITS PLACE")]
fn an_item_listed_twice_is_refused_where_the_load_begins() {
    let mut g = globals();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let _ = g.begin_checking(&[&a, &a]);
}

/// The refusal's words for a data declaration: named by its first sort, called what it is.
#[test]
#[should_panic(expected = "begin_checking: the data declaration `ℕ` is LISTED OUT OF ITS PLACE")]
fn a_data_declaration_listed_out_of_its_place_is_named_by_its_first_sort() {
    let mut g = globals();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let nat = PreparedItem::Data(g.prepare_data(super::data::nat_sig()));
    let _ = g.begin_checking(&[&nat, &a]);
}

/// `abandon_prepared` while a load is being checked would hand the load's ids out again.
#[test]
#[should_panic(expected = "abandon_prepared: a load of this session is being checked")]
fn abandoning_while_a_load_is_being_checked_is_refused() {
    let mut g = globals();
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let a = PreparedItem::Def(g.prepare_definition("a", &[], t, b));
    let _checking = g.begin_checking(&[&a]);
    g.abandon_prepared();
}

/// A one-shot door while a load is being checked is refused at its entry, before it writes. The load
/// here was begun with an empty list, so no prepared item is outstanding to refuse it by.
#[test]
#[should_panic(
    expected = "Globals::add_definition: called while a load of this session is being checked"
)]
fn a_one_shot_door_while_a_load_is_being_checked_is_refused_at_entry() {
    let mut g = globals();
    let _checking = g.begin_checking(&[]);
    let (t, b) = (ty(&g, 1), ty(&g, 0));
    let _ = g.add_definition("late", &[], t, b);
}
