// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A promise: definitions that stand by their statements while other threads check their bodies (`Globals::promise`).

use crate::common;
use crate::judged::{Decides, judged};

use antt_terms::globals::{Kept, PreparedItem, Promise, Statement};
use antt_terms::level::Level;
use antt_terms::store::Resource;
use antt_terms::syntax::{DataId, DefId, Terms, Tm, TmId};
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn def(ts: &Terms, d: DefId) -> TmId {
    ts.add(Tm::Def(d, levels(ts, &[])))
}

struct Promised {
    holder: DefId,
    symbol: DefId,
    sealed: DefId,
}

/// `symbol υname`, `δname : ty` owing, `sealed name : ty [Υ υname ↦ δname]`.
fn promise(g: &mut Globals, name: &str, ty: TmId) -> (Promise, Promised) {
    let cost = &mut Default::default();
    g.begin_group();
    let top = g.terms().add(Tm::CofTop);
    let symbol = g.add_symbol(cost, &format!("υ{name}"), top).expect("υ");
    let holder = g.add_owing(cost, &format!("δ{name}"), &[], ty).expect("δ");
    let ts = g.terms();
    let seal = ts.add(Tm::SubTy(ty, ts.add(Tm::CofSym(symbol)), def(ts, holder)));
    let sealed = (g.add_sealed_definition(cost, name, &[], seal)).expect("sealed");
    let promised = Promised {
        holder,
        symbol,
        sealed,
    };
    (g.promise().expect("free names"), promised)
}

/// A session with `data Two = a | b` and `data Empty`.
fn session() -> (Globals, DataId, DataId) {
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let two = plain("Two", vec![constant("a"), constant("b")]);
    let two = g.add_data(&two).expect("Two");
    let empty = g.add_data(&plain("Empty", vec![])).expect("Empty");
    (g, two, empty)
}

fn kept(hand: &mut Globals, promise: Promise, ty: TmId, body: TmId) -> Kept {
    hand.begin(promise);
    (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
    hand.done().expect("nothing is owing")
}

#[test]
fn what_is_promised_is_seen_by_no_door_until_it_is_installed() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let use_f = def(g.terms(), f.sealed);
    let refused = g
        .add_definition("early", &[], ty, use_f)
        .expect_err("hidden");
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert!(g.judge(&[], Statement::Holds { ty, tm: use_f }).is_err());
    assert!(g.lookup("f").is_none() && g.name_taken("f"));
    let mut hand = g.hand();
    let a = point(hand.terms(), two, 0, &[]);
    let k = kept(&mut hand, p, ty, a);
    drop(hand);
    k.install().expect("installed");
    assert!(
        g.trust_report().is_clean_under::<Decides>(),
        "{:?}",
        g.trust_report()
    );
    g.add_definition("late", &[], ty, use_f).expect("seen now");
    g.mentions_cover_traces().expect("whole");
}

#[test]
fn a_body_cannot_name_its_own_statement_by_any_road() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    hand.begin(p);
    for own in [f.holder, f.sealed] {
        let own = def(hand.terms(), own);
        assert!(hand.keep(&mut Default::default(), ty, Some(own)).is_err());
        assert!(hand.add_definition("helper", &[], ty, own).is_err());
    }
    let p = hand.done().expect_err("owing");
    drop(hand);
    drop(p);
    assert!(g.trust_report().is_clean_under::<Decides>() && g.lookup("f").is_none());
    assert!(g.def(f.symbol).is_none());
}

#[test]
fn an_earlier_promise_is_not_kept_by_a_seal_over_it() {
    let (mut g, two, _) = session();
    let (ty, cost) = (sort(g.terms(), two, &[], &[]), &mut Default::default());
    g.begin_group();
    let early = g.add_owing(cost, "x", &[], ty).expect("x");
    let symbol = g.add_symbol(cost, "υf", g.terms().add(Tm::CofTop));
    let holder = g.add_definition("f.@unfolding", &[], ty, def(g.terms(), early));
    let (ts, face) = (g.terms(), g.terms().add(Tm::CofSym(symbol.expect("υ"))));
    let seal = ts.add(Tm::SubTy(ty, face, def(ts, holder.expect("holder"))));
    let sealed = (g.add_sealed_definition(cost, "f", &[], seal)).expect("sealed");
    let p = g.promise().expect("free names");
    let mut hand = g.hand();
    hand.begin(p);
    let by_f = def(hand.terms(), sealed);
    let refused = hand.keep(cost, ty, Some(by_f)).expect_err("a circle");
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    let a = point(hand.terms(), two, 0, &[]);
    hand.keep(cost, ty, Some(a)).expect("kept");
    let kept = hand.done().expect("nothing is owing");
    drop(hand);
    kept.install().expect("installed");
    assert!(g.trust_report().is_clean_under::<Decides>());
}

/// The kernel behind has taken its type, and holds it still.
#[test]
fn a_holder_whose_body_is_refused_is_named_by_nothing() {
    let (mut g, two, empty) = session();
    let (ty, id) = (sort(g.terms(), empty, &[], &[]), g.reserve(0));
    g.next_is(0, id);
    let a = point(g.terms(), two, 0, &[]);
    (g.add_definition("f.@unfolding", &[], ty, a)).expect_err("it is no element");
    let tm = def(g.terms(), DefId(id));
    let refused = g.add_definition("false", &[], ty, tm).expect_err("gone");
    assert_eq!(refused.kind, ErrorKind::UnknownDefinition);
    assert!(g.judge(&[], Statement::Holds { ty, tm }).is_err());
}

#[test]
fn two_promises_that_cite_each_other_both_stay_out() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    let ((p, f), (q, h)) = (promise(&mut g, "f", ty), promise(&mut g, "h", ty));
    let mut hand = g.hand();
    let (by_h, by_f) = (def(hand.terms(), h.sealed), def(hand.terms(), f.sealed));
    let (kp, kq) = (kept(&mut hand, p, ty, by_h), kept(&mut hand, q, ty, by_f));
    drop(hand);
    let p = kp.install().expect_err("h is provisional");
    let q = kq.install().expect_err("f is provisional");
    drop(p);
    drop(q);
    assert!(
        g.trust_report().is_clean_under::<Decides>()
            && g.lookup("f").is_none()
            && g.lookup("h").is_none()
    );
}

#[test]
fn what_stands_on_a_broken_promise_is_not_installed() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    let ((p, f), (q, _)) = (promise(&mut g, "f", ty), promise(&mut g, "h", ty));
    let mut hand = g.hand();
    let by_f = def(hand.terms(), f.sealed);
    let kq = kept(&mut hand, q, ty, by_f);
    drop(hand);
    drop(p);
    let q = kq.install().expect_err("f is gone");
    drop(q);
    assert!(g.trust_report().is_clean_under::<Decides>());
}

#[test]
fn another_type_than_the_promised_one_is_refused_and_an_owing_body_stops() {
    let (mut g, two, empty) = session();
    let (of_two, of_empty) = (
        sort(g.terms(), two, &[], &[]),
        sort(g.terms(), empty, &[], &[]),
    );
    let ((p, _), (q, h)) = (promise(&mut g, "f", of_empty), promise(&mut g, "h", of_two));
    let mut hand = g.hand();
    hand.begin(p);
    let a = point(hand.terms(), two, 0, &[]);
    let other = hand.keep(&mut Default::default(), of_two, Some(a));
    assert_eq!(
        other.expect_err("another type").kind,
        ErrorKind::TypeMismatch
    );
    let (ty, b) = (of_two, def(hand.terms(), h.holder));
    let stopped = hand
        .judge(&[], Statement::Equal { ty, a, b })
        .expect_err("no answer");
    assert_eq!(stopped.limit, Some(Resource::Body));
    drop((hand, q));
}

#[test]
fn the_promised_type_is_wanted_as_it_was_written() {
    let (mut g, two, _) = session();
    let of_two = |g: &Globals| sort(g.terms(), two, &[], &[]);
    let universe = g.terms().add(Tm::Type(g.terms().level(Level::constant(0))));
    let other = (g.add_definition("Other", &[], universe, of_two(&g))).expect("Other");
    let ty = of_two(&g);
    let (p, _) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    hand.begin(p);
    let (a, by_name) = (point(hand.terms(), two, 0, &[]), def(hand.terms(), other));
    let refused = hand.keep(&mut Default::default(), by_name, Some(a));
    assert_eq!(
        refused.expect_err("another term").kind,
        ErrorKind::TypeMismatch
    );
    let again = of_two(&hand);
    (hand.keep(&mut Default::default(), again, Some(a))).expect("the same term");
}

#[test]
fn a_group_that_fails_takes_a_kept_body_back() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    hand.begin(p);
    hand.begin_group();
    let (a, use_f) = (
        point(hand.terms(), two, 0, &[]),
        def(hand.terms(), f.sealed),
    );
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    (hand.add_definition("after", &[], ty, use_f)).expect("f is seen now");
    hand.end_group(false);
    assert!(hand.add_definition("again", &[], ty, use_f).is_err());
    assert_eq!(hand.tail().len(), 0);
    assert!(hand.done().is_err());
}

#[test]
fn tokens_and_hands_are_not_to_be_mixed() {
    let panics = |f: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(f)).is_err();
    let ((mut g, two, _), (mut other, ..)) = (session(), session());
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, _) = promise(&mut g, "f", ty);
    let (mut p, mut foreign) = (Some(p), other.hand());
    assert!(panics(&mut || foreign.begin(p.take().unwrap())));
    let hand = g.hand();
    let a = point(hand.terms(), two, 0, &[]);
    let yes = hand
        .judge(&[], Statement::Holds { ty, tm: a })
        .unwrap()
        .unwrap();
    assert!(!yes.is_of(&g));
}

/// Many hands at once, each writing terms, names and levels into the one arena.
#[test]
fn hands_on_threads_make_what_one_thread_makes() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (promises, ids): (Vec<_>, Vec<_>) = (0..400)
        .map(|k| promise(&mut g, &format!("f{k}"), ty))
        .unzip();
    let queue = std::sync::Mutex::new(promises.into_iter().enumerate());
    let hands: Vec<Globals> = (0..8).map(|_| g.hand()).collect();
    let work = |mut hand: Globals| {
        let mut made = Vec::new();
        let next = || queue.lock().unwrap().next();
        while let Some((k, p)) = next() {
            hand.begin(p);
            let ts = hand.terms();
            let (level, x) = (k as u32 % 7 + 10, ts.name(&format!("x{}", k % 50)));
            let (big, small) = (
                universe(ts, Level::constant(level + 1)),
                universe(ts, Level::constant(level)),
            );
            let helper = hand
                .add_definition(&format!("f{k}.h"), &[], big, small)
                .expect("helper");
            let ts = hand.terms();
            let before = k.checked_sub(1).map(|j: usize| def(ts, ids[j].sealed));
            let value = before.unwrap_or_else(|| point(ts, two, 0, &[]));
            let body = ts.add(Tm::Let(x, big, def(ts, helper), value));
            (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
            made.push((k, hand.done().expect("done")));
        }
        made
    };
    let mut made: Vec<(usize, Kept)> = std::thread::scope(|s| {
        let running: Vec<_> = hands
            .into_iter()
            .map(|hand| s.spawn(|| work(hand)))
            .collect();
        running
            .into_iter()
            .flat_map(|r| r.join().unwrap())
            .collect()
    });
    made.sort_by_key(|(k, _)| *k);
    for (_, kept) in made {
        kept.install().expect("in file order");
    }
    assert!(g.trust_report().is_clean_under::<Decides>());
    g.mentions_cover_traces().expect("whole");
    let last = def(g.terms(), ids[399].sealed);
    g.add_definition("end", &[], ty, last)
        .expect("the session goes on");
}

/// Two walkers and six workers at once: promises are made, kept and installed while others are at work, with data types between.
#[test]
fn one_pool_with_no_rounds() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (send, queue) = std::sync::mpsc::channel();
    let queue = std::sync::Mutex::new(queue);
    let (walkers, hands): (Vec<Globals>, Vec<Globals>) = (
        (0..2).map(|_| g.hand()).collect(),
        (0..6).map(|_| g.hand()).collect(),
    );
    type Job = (
        String,
        Promise,
        Option<DefId>,
        std::sync::mpsc::Sender<Kept>,
    );
    let work = |mut hand: Globals| {
        let next = || queue.lock().unwrap().recv();
        while let Ok(job) = next() {
            let (name, p, before, back): Job = job;
            hand.begin(p);
            let ts = hand.terms();
            let (level, x) = (name.len() as u32 + 10, ts.name(&format!("x{name}")));
            let (big, small) = (
                universe(ts, Level::constant(level + 1)),
                universe(ts, Level::constant(level)),
            );
            let helper = hand
                .add_definition(&format!("{name}.h"), &[], big, small)
                .expect("helper");
            let ts = hand.terms();
            let value = before.map_or_else(|| point(ts, two, 0, &[]), |d| def(ts, d));
            let body = ts.add(Tm::Let(x, big, def(ts, helper), value));
            (hand.keep(&mut Default::default(), ty, Some(body))).expect("kept");
            back.send(hand.done().expect("done")).unwrap();
        }
    };
    let walk = |mut walker: Globals, module: usize, send: std::sync::mpsc::Sender<Job>| {
        let (mut before, mut waiting) = (None, std::collections::VecDeque::new());
        for k in 0..1500 {
            let name = format!("M{module}.f{k}");
            let (p, f) = promise(&mut walker, &name, ty);
            let (back, kept) = std::sync::mpsc::channel();
            send.send((name, p, before, back)).unwrap();
            waiting.push_back(kept);
            before = Some(f.sealed);
            if k % 50 == 49 {
                for kept in waiting.drain(..) {
                    kept.recv().unwrap().install().expect("in file order");
                }
                let use_f = def(walker.terms(), f.sealed);
                (walker.add_definition(&format!("M{module}.g{k}"), &[], ty, use_f))
                    .expect("settled");
                let id = walker.next_data_id();
                let data = plain(&format!("M{module}.D{k}"), vec![]);
                assert_eq!(walker.add_data(&data).expect("data"), id);
            }
        }
    };
    std::thread::scope(|s| {
        for hand in hands {
            s.spawn(|| work(hand));
        }
        for (module, walker) in walkers.into_iter().enumerate() {
            let send = send.clone();
            s.spawn(move || walk(walker, module, send));
        }
        drop(send);
    });
    assert!(g.trust_report().is_clean_under::<Decides>() && g.lookup("M1.g1499").is_some());
    g.mentions_cover_traces().expect("whole");
}

#[test]
fn two_hands_may_hold_one_name_until_one_publishes_it() {
    let (mut g, two, _) = session();
    let (ty, a) = (
        sort(g.terms(), two, &[], &[]),
        point(g.terms(), two, 0, &[]),
    );
    let (mut one, mut other) = (g.hand(), g.hand());
    for hand in [&mut one, &mut other] {
        hand.begin_group();
        let d = hand.add_definition("where.0", &[], ty, a).expect("its own");
        assert_eq!(hand.lookup("where.0"), Some(d));
        assert!(hand.add_definition("where.0", &[], ty, a).is_err());
    }
    assert!(g.lookup("where.0").is_none() && !g.name_taken("where.0"));
    assert!(one.end_group(true) && !other.end_group(true));
    assert_eq!(other.lookup("where.0"), g.lookup("where.0"));
}

/// The name was free when the load's item was checked, and another hand has published it since.
#[test]
fn a_load_installs_nothing_under_a_name_that_another_hand_took_meanwhile() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let [a, b] = [0, 1].map(|k| point(g.terms(), two, k, &[]));
    let mut other = g.hand();
    let item = PreparedItem::Def(g.prepare_definition("x", &[], ty, a));
    let checking = g.begin_checking(&[&item]);
    let checked = checking.worker(StackBudget::UNLIMITED).check(item);
    checked.verdict.expect("the name is free");
    let first = other.add_definition("x", &[], ty, b).expect("still free");
    assert_eq!(g.finish_checking(checking), 0);
    assert_eq!(g.lookup("x"), Some(first));
}

/// A promise is kept by definitions that this hand checks, and by nothing else.
#[test]
fn the_doors_that_a_promise_shuts_refuse_at_their_entry() {
    type Call = fn(&mut Globals);
    let doors: [(&str, Call); 3] = [
        ("prepare_data", |h| _ = h.add_data(&plain("X", vec![]))),
        ("prepare_record", |h| _ = h.add_record(&empty_record("X"))),
        ("begin_checking", |h| _ = h.begin_checking(&[])),
    ];
    for (door, call) in doors {
        let (mut g, two, _) = session();
        let ty = sort(g.terms(), two, &[], &[]);
        let (p, _) = promise(&mut g, "f", ty);
        let mut hand = g.hand();
        hand.begin(p);
        let why = catch_unwind(AssertUnwindSafe(|| call(&mut hand))).expect_err(door);
        let why = why.downcast_ref::<String>().expect("words");
        assert!(why.contains(door) && why.contains("has taken a promise up"));
        assert!(!g.name_taken("X"), "{door}");
    }
}

#[test]
fn a_refused_call_of_promise_changes_nothing() {
    let (mut g, two, _) = session();
    let (ty, a) = (
        sort(g.terms(), two, &[], &[]),
        point(g.terms(), two, 0, &[]),
    );
    g.begin_group();
    let outer = g.add_definition("outer", &[], ty, a).expect("outer");
    g.begin_group();
    assert!(catch_unwind(AssertUnwindSafe(|| g.promise())).is_err());
    assert!(!g.end_group(false) && g.end_group(true));
    assert_eq!(g.lookup("outer"), Some(outer));
    assert!(g.defs().get(1 << 32).is_none());
}

#[test]
fn what_owes_its_body_is_reported_where_it_is_seen_and_never_settles() {
    let (mut g, _, empty) = session();
    let ty = sort(g.terms(), empty, &[], &[]);
    g.begin_group();
    (g.add_owing(&mut Default::default(), "δ", &[], ty)).expect("δ");
    assert_eq!(g.trust_report().assumed.len(), 1);
    assert!(catch_unwind(AssertUnwindSafe(|| g.end_group(true))).is_err());
    assert!(g.trust_report().is_clean_under::<Decides>() && !g.name_taken("δ"));
}

/// A yes that read a kept body is nobody's: the promise may come to be kept with another.
#[test]
fn a_yes_under_a_promise_is_of_no_session() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    let (a, b) = (
        point(hand.terms(), two, 0, &[]),
        point(hand.terms(), two, 1, &[]),
    );
    hand.begin(p);
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    let holder = def(hand.terms(), f.holder);
    let is_a = Statement::Equal { ty, a, b: holder };
    let yes = hand.judge(&[], is_a).unwrap().expect("of the kept body");
    let p = hand.done().expect("done").into_promise();
    assert!(!yes.is_of(&hand));
    assert!(
        kept(&mut hand, p, ty, b).install().is_err(),
        "a second body"
    );
}

#[test]
fn a_body_that_a_group_took_back_leaves_its_id_to_no_other() {
    let (mut g, two, _) = session();
    let ty = sort(g.terms(), two, &[], &[]);
    let (p, f) = promise(&mut g, "f", ty);
    let mut hand = g.hand();
    let [a, b] = [0, 1].map(|k| point(hand.terms(), two, k, &[]));
    hand.begin(p);
    hand.begin_group();
    (hand.keep(&mut Default::default(), ty, Some(a))).expect("kept");
    hand.end_group(false);
    (hand.keep(&mut Default::default(), ty, Some(b))).expect("kept again");
    assert!(hand.done().expect("nothing is owing").install().is_err());
    assert!(g.def(f.holder).is_none());
}
