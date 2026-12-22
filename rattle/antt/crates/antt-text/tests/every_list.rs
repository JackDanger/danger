// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! EVERY SHORT LIST a caller can hand to `Globals::begin_checking`, over small pools of prepared
//! items of all three kinds, fresh and stale (kept from before `abandon_prepared`), under one
//! name and under several: permutations, omissions, duplicates. An integration test, so it sees
//! the PUBLIC interface only, as a program that links the crate does. For each list, in a fresh
//! session: either `begin_checking` refuses it (a panic whose words name the misuse), or, after
//! every listed item was shown to the load's checker (and every item NOT listed as well) and the
//! load finished, NOTHING BUT listed items is installed, each at most once, each under the id and
//! name it was prepared with, every name finds its own item, and no name names both a definition
//! and a record or sort; `absurd` is never admitted; the one right list (the fresh items in the
//! order prepared) goes through and installs all its items (up to the first clash, where two of
//! them share a name); no stale item is taken, and no fresh item has a stale item's id (an id is
//! issued once); and no refusal is a bare bounds panic.
//! Guards against a misordered list that admits
//! `(B : Type 0) → B` in release builds:
//! run against a kernel that does it finds every list accepted and violations in seven of its eight
//! pools. Its 1,663 sessions take about three seconds in the test profile.
#[allow(dead_code)]
#[path = "common/judged.rs"]
mod judged;

use antt_terms::StackBudget;
use antt_terms::globals::{Globals, PreparedItem};
use antt_terms::level::Level;
use antt_terms::store::Limits;
use antt_terms::syntax::{Terms, Tm, TmId};
use antt_text::door;
use judged::judged;
use std::panic::{AssertUnwindSafe, catch_unwind};

fn globals() -> Globals {
    judged(Globals::with_limits(Limits::on(
        antt_terms::StackBudget::UNLIMITED,
    )))
}
fn ty(ts: &Terms, l: u32) -> TmId {
    ts.add(Tm::Type(ts.level(Level::constant(l))))
}
fn words(p: &(dyn std::any::Any + Send)) -> String {
    p.downcast_ref::<String>()
        .cloned()
        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "(a panic without words)".into())
}

mod every_list {
    use super::*;
    use antt_terms::data::{ConSig, DataSig, SortSig};
    use antt_terms::globals::{DataName, ItemRef};
    use antt_terms::record::RecordSig;
    use antt_terms::syntax::Ix;
    use std::collections::BTreeMap;

    #[derive(Clone, Copy, PartialEq, Debug)]
    pub enum K {
        Def,
        DefOfType1,
        Rec,
        Data,
        DepOnPrevDef,
    }
    #[derive(Clone, Copy, Debug)]
    pub struct Spec {
        pub kind: K,
        pub name: &'static str,
    }

    fn prepare(
        g: &mut Globals,
        s: Spec,
        prev_def: Option<antt_terms::syntax::DefId>,
        lvl: u32,
    ) -> PreparedItem {
        match s.kind {
            K::Def => {
                let (t, b) = (ty(g.terms(), lvl + 1), ty(g.terms(), lvl));
                PreparedItem::Def(g.prepare_definition(s.name, &[], t, b))
            }
            // t : Type 2 = Type 1, so that (A : Type 0) -> A inhabits it
            K::DefOfType1 => {
                let (t, b) = (ty(g.terms(), 2), ty(g.terms(), 1));
                PreparedItem::Def(g.prepare_definition(s.name, &[], t, b))
            }
            K::DepOnPrevDef => {
                // u : <the previous definition, a name for Type 1> = (A : Type 0) -> A
                let no_levels = g.terms().level_args(&[]);
                let u_ty = g.terms().add(Tm::Def(
                    prev_def.expect("a definition before it"),
                    no_levels,
                ));
                let a = g.terms().name("A");
                let dom = ty(g.terms(), 0);
                let cod = g.terms().add(Tm::Var(Ix(0)));
                let u_body = g.terms().add(Tm::Pi(a, dom, cod));
                PreparedItem::Def(g.prepare_definition(s.name, &[], u_ty, u_body))
            }
            K::Rec => PreparedItem::Record(g.prepare_record(&RecordSig {
                name: s.name.into(),
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                fields: vec![],
            })),
            K::Data => PreparedItem::Data(g.prepare_data(DataSig {
                level_names: vec![],
                level: Level::constant(0),
                params: vec![],
                sorts: vec![SortSig {
                    name: s.name.into(),
                    indices: vec![],
                }],
                cons: vec![ConSig {
                    name: format!("mk-{}", s.name),
                    fields: vec![],
                    sort: 0,
                    target_indices: vec![],
                    dims: vec![],
                    boundary: vec![],
                }],
            })),
        }
    }

    fn unworded(w: &str) -> bool {
        [
            "index out of bounds",
            "Writer::get",
            "Reader::get",
            "Option::unwrap",
            "attempt to subtract",
            "attempt to add",
            "slice index",
            "RefCell",
            "already borrowed",
        ]
        .iter()
        .any(|p| w.contains(p))
    }

    pub struct Tally {
        pub lists: usize,
        pub refused_at_begin: usize,
        pub accepted: usize,
        pub violations: Vec<String>,
        pub words: BTreeMap<String, usize>,
        pub unworded: BTreeMap<String, usize>,
        pub right_list_ok: bool,
        pub accepted_with_stale: Vec<String>,
    }

    pub fn run(scn: &str, stale: &[Spec], fresh: &[Spec], max_len: usize) -> Tally {
        let pool_n = stale.len() + fresh.len();
        let mut tally = Tally {
            lists: 0,
            refused_at_begin: 0,
            accepted: 0,
            violations: vec![],
            words: BTreeMap::new(),
            unworded: BTreeMap::new(),
            right_list_ok: false,
            accepted_with_stale: vec![],
        };
        let right: Vec<usize> = (stale.len()..pool_n).collect();
        // every sequence over the pool's indices of length 0..=max_len
        let mut lists: Vec<Vec<usize>> = vec![vec![]];
        let mut frontier: Vec<Vec<usize>> = vec![vec![]];
        for _ in 0..max_len {
            let mut next = vec![];
            for l in &frontier {
                for i in 0..pool_n {
                    let mut m = l.clone();
                    m.push(i);
                    next.push(m);
                }
            }
            lists.extend(next.iter().cloned());
            frontier = next;
        }
        if !lists.contains(&right) {
            lists.push(right.clone());
        }
        for list in lists {
            tally.lists += 1;
            let mut g = globals();
            let base = (g.defs().len(), g.datas().len(), g.records().len());
            let mut pool: Vec<Option<PreparedItem>> = vec![];
            let mut prev_def = None;
            for (i, s) in stale.iter().enumerate() {
                let p = prepare(&mut g, *s, prev_def, 2 * i as u32 + 1);
                if let ItemRef::Def(d) = p.item() {
                    prev_def = Some(d);
                }
                pool.push(Some(p));
            }
            if !stale.is_empty() {
                g.abandon_prepared();
            }
            prev_def = None;
            for (i, s) in fresh.iter().enumerate() {
                let p = prepare(&mut g, *s, prev_def, 2 * (stale.len() + i) as u32 + 1);
                if let ItemRef::Def(d) = p.item() {
                    prev_def = Some(d);
                }
                pool.push(Some(p));
            }
            // what each pool item IS: its kind's id and its first name
            let ident: Vec<(ItemRef, String)> = pool
                .iter()
                .map(|p| {
                    let p = p.as_ref().unwrap();
                    (p.item(), p.names()[0].to_string())
                })
                .collect();
            let say = |v: &mut Vec<String>, what: String| {
                v.push(format!(
                    "[{scn}] list {:?} (pool {:?}): {what}",
                    list,
                    ident
                        .iter()
                        .map(|(r, n)| format!("{n}={r:?}"))
                        .collect::<Vec<_>>()
                ))
            };
            for (stale_id, name) in &ident[..stale.len()] {
                if ident[stale.len()..].iter().any(|(id, _)| id == stale_id) {
                    say(
                        &mut tally.violations,
                        format!("the id of the stale {name:?}, {stale_id:?}, WAS ISSUED AGAIN"),
                    );
                }
            }
            // the tables' lengths and the ids that hold an item
            let tables = |g: &Globals| {
                let lengths = (g.defs().len(), g.datas().len(), g.records().len());
                (lengths, g.item_refs().collect::<Vec<_>>())
            };
            let before = tables(&g);
            let begun = {
                let refs: Vec<&PreparedItem> =
                    list.iter().map(|&i| pool[i].as_ref().unwrap()).collect();
                catch_unwind(AssertUnwindSafe(|| g.begin_checking(&refs)))
            };
            let checking = match begun {
                Err(p) => {
                    tally.refused_at_begin += 1;
                    let w = words(&*p);
                    let key: String = w.chars().take(90).collect();
                    if unworded(&w) {
                        *tally.unworded.entry(key).or_default() += 1;
                    } else {
                        *tally.words.entry(key).or_default() += 1;
                    }
                    if tables(&g) != before {
                        say(
                            &mut tally.violations,
                            "a REFUSED begin_checking changed the tables".into(),
                        );
                    }
                    if list == right {
                        say(
                            &mut tally.violations,
                            "THE RIGHT LIST (the fresh items as prepared) was refused".into(),
                        );
                    }
                    continue;
                }
                Ok(c) => c,
            };
            tally.accepted += 1;
            if list.iter().any(|&i| i < stale.len()) {
                tally.accepted_with_stale.push(format!(
                    "{:?} = [{}]",
                    list,
                    list.iter()
                        .map(|&i| format!(
                            "{}{}",
                            ident[i].1,
                            if i < stale.len() { "(stale)" } else { "" }
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            // the listed items, once each, in the order they were PREPARED (a scheduler checks in dependency order whatever the list's order), then every item NOT listed
            let mut order: Vec<usize> = vec![];
            for &i in &list {
                if !order.contains(&i) {
                    order.push(i);
                }
            }
            order.sort();
            let listed_n = order.len();
            for i in 0..pool_n {
                if !order.contains(&i) {
                    order.push(i);
                }
            }
            let mut admitted_by_worker: Vec<usize> = vec![];
            for (k, &i) in order.iter().enumerate() {
                let item = pool[i].take().unwrap();
                let o = catch_unwind(AssertUnwindSafe(|| {
                    checking.worker(StackBudget::UNLIMITED).check(item)
                }));
                match o {
                    Ok(o) => {
                        if o.verdict.is_ok() {
                            admitted_by_worker.push(i);
                            if k >= listed_n {
                                say(
                                    &mut tally.violations,
                                    format!(
                                        "the checker ADMITTED pool item {i}, which the list does not hold"
                                    ),
                                );
                            }
                        }
                    }
                    Err(p) => {
                        let w = words(&*p);
                        let key: String = w.chars().take(90).collect();
                        if unworded(&w) {
                            *tally.unworded.entry(key).or_default() += 1;
                        } else {
                            *tally.words.entry(key).or_default() += 1;
                        }
                    }
                }
            }
            let fin = catch_unwind(AssertUnwindSafe(|| g.finish_checking(checking)));
            if let Err(p) = &fin {
                let w = words(&**p);
                let key: String = format!(
                    "finish_checking: {}",
                    w.chars().take(80).collect::<String>()
                );
                if unworded(&w) {
                    *tally.unworded.entry(key).or_default() += 1;
                } else {
                    *tally.words.entry(key).or_default() += 1;
                }
            }
            // ---- the invariants ----
            let listed: Vec<usize> = {
                let mut v = vec![];
                for &i in &list {
                    if !v.contains(&i) {
                        v.push(i);
                    }
                }
                v
            };
            let mut used: Vec<usize> = vec![];
            for k in base.0..g.defs().len() {
                let Some(def) = g.defs().get(k) else { continue };
                if g.lookup(&def.name).map(|d| d.0 as usize) != Some(k) {
                    say(
                        &mut tally.violations,
                        format!(
                            "definition #{k} is named {:?} but that name finds {:?}",
                            def.name,
                            g.lookup(&def.name)
                        ),
                    );
                }
                match listed.iter().find(|&&i| {
                    ident[i].0 == ItemRef::Def(antt_terms::syntax::DefId(k as u32))
                        && ident[i].1 == *def.name
                        && !used.contains(&i)
                }) {
                    Some(&i) => used.push(i),
                    None => say(
                        &mut tally.violations,
                        format!(
                            "definition #{k} named {:?} is INSTALLED but no listed item was prepared under that id and name",
                            def.name
                        ),
                    ),
                }
            }
            for k in base.2..g.records().len() {
                let Some(record) = g.records().get(k) else {
                    continue;
                };
                let name = record.name.to_string();
                let found =
                    matches!(g.lookup_data(&name), Some(DataName::Record(r)) if r.0 as usize == k);
                if !found {
                    say(
                        &mut tally.violations,
                        format!(
                            "record #{k} is named {name:?} but that name finds {:?}",
                            g.lookup_data(&name)
                        ),
                    );
                }
                match listed.iter().find(|&&i| {
                    matches!(ident[i].0, ItemRef::Record(r) if r.0 as usize == k)
                        && ident[i].1 == name
                        && !used.contains(&i)
                }) {
                    Some(&i) => used.push(i),
                    None => say(
                        &mut tally.violations,
                        format!(
                            "record #{k} named {name:?} is INSTALLED but no listed item was prepared under that id and name"
                        ),
                    ),
                }
            }
            let listed_datas: Vec<usize> = listed
                .iter()
                .copied()
                .filter(|&i| matches!(ident[i].0, ItemRef::Data(_)))
                .collect();
            for k in (base.1..g.datas().len()).filter(|&k| g.datas().get(k).is_some()) {
                match listed_datas.iter().find(|&&i| matches!(ident[i].0, ItemRef::Data(x) if x.0 as usize == k) && matches!(g.lookup_data(&ident[i].1), Some(DataName::Sort(s)) if s.data.0 as usize == k) && !used.contains(&i)) {
                    Some(&i) => used.push(i),
                    None => say(&mut tally.violations, format!("data declaration #{k} is INSTALLED but no listed item was prepared under that id with a sort name that finds it")),
                }
            }
            for (_, n) in &ident {
                if g.lookup(n).is_some() && g.lookup_data(n).is_some() {
                    say(
                        &mut tally.violations,
                        format!("the name {n:?} names a definition AND a record or sort"),
                    );
                }
            }
            // the dependent item: if a DepOnPrevDef item is installed, absurd through the definition it was prepared against must be refused
            for (j, s) in stale.iter().chain(fresh.iter()).enumerate() {
                if s.kind == K::DepOnPrevDef
                    && let ItemRef::Def(d) = ident[j].0
                {
                    {
                        let target = antt_terms::syntax::DefId(d.0 - 1);
                        let b = g.terms().name("B");
                        let dom = ty(g.terms(), 0);
                        let cod = g.terms().add(Tm::Var(Ix(0)));
                        let abs_ty = g.terms().add(Tm::Pi(b, dom, cod));
                        let nl = g.terms().level_args(&[]);
                        let abs_body = g.terms().add(Tm::Def(target, nl));
                        if let Ok(Ok(a)) = catch_unwind(AssertUnwindSafe(|| {
                            g.add_definition("absurd", &[], abs_ty, abs_body)
                        })) {
                            say(
                                &mut tally.violations,
                                format!(
                                    "absurd : (B : Type 0) -> B = #{} ADMITTED as #{}",
                                    target.0, a.0
                                ),
                            );
                        }
                    }
                }
            }
            if list == right {
                let all_fresh_admitted = right.iter().all(|i| admitted_by_worker.contains(i));
                let clash = {
                    let mut ns: Vec<&str> = fresh.iter().map(|s| s.name).collect();
                    ns.sort();
                    ns.windows(2).any(|w| w[0] == w[1])
                };
                let all_installed = matches!(&fin, Ok(n) if *n == right.len());
                tally.right_list_ok =
                    fin.is_ok() && ((all_fresh_admitted && all_installed) || clash);
                if !tally.right_list_ok {
                    say(
                        &mut tally.violations,
                        format!(
                            "THE RIGHT LIST did not go through: finish ok {}, every fresh item admitted {}, all installed {}",
                            fin.is_ok(),
                            all_fresh_admitted,
                            all_installed
                        ),
                    );
                }
            }
        }
        tally
    }
}

#[test]
fn every_list_over_a_small_pool_is_refused_or_installs_only_its_items() {
    // (every refused list is a caught panic: keep their 1,600 messages out of the test's output)
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let outcome = catch_unwind(every_list_body);
    std::panic::set_hook(hook);
    if let Err(p) = outcome {
        std::panic::resume_unwind(p);
    }
}

fn every_list_body() {
    use every_list::{K, Spec, run};
    let d = |n| Spec {
        kind: K::Def,
        name: n,
    };
    let t1 = |n| Spec {
        kind: K::DefOfType1,
        name: n,
    };
    let r = |n| Spec {
        kind: K::Rec,
        name: n,
    };
    let x = |n| Spec {
        kind: K::Data,
        name: n,
    };
    let u = |n| Spec {
        kind: K::DepOnPrevDef,
        name: n,
    };
    let scenarios: Vec<(&str, Vec<Spec>, Vec<Spec>, usize)> = vec![
        (
            "three kinds, no stale item",
            vec![],
            vec![d("f0"), r("f1"), x("f2"), d("f3")],
            4,
        ),
        (
            "stale items before fresh ones of their kinds",
            vec![d("s0"), r("s1")],
            vec![d("f0"), r("f1"), d("f2")],
            4,
        ),
        (
            "one name for a definition and a record",
            vec![],
            vec![d("c"), r("c"), d("e")],
            3,
        ),
        (
            "a stale definition of a fresh record's name",
            vec![d("c")],
            vec![r("c"), d("e")],
            3,
        ),
        (
            "a stale item and a fresh one of ONE name and kind",
            vec![d("x")],
            vec![d("a"), d("x")],
            3,
        ),
        (
            "a definition typed by the one before it",
            vec![d("s0")],
            vec![t1("t"), u("u"), r("r")],
            4,
        ),
        (
            "a definition typed by the one before it, no stale item",
            vec![],
            vec![t1("t"), u("u"), d("v")],
            3,
        ),
        (
            "a stale data declaration and a fresh one",
            vec![x("S")],
            vec![x("F"), d("f")],
            3,
        ),
    ];
    let (mut bad, mut unworded, mut stale_taken, mut right_lists) = (0, 0, 0, 0);
    for (name, stale, fresh, max_len) in &scenarios {
        let t = run(name, stale, fresh, *max_len);
        println!(
            "[{name}]: {} lists: {} refused at begin_checking, {} accepted; the right list went through: {}; VIOLATIONS: {}",
            t.lists,
            t.refused_at_begin,
            t.accepted,
            t.right_list_ok,
            t.violations.len()
        );
        if !t.accepted_with_stale.is_empty() {
            println!(
                "    ACCEPTED lists that hold an item kept from before abandon_prepared ({}): {}",
                t.accepted_with_stale.len(),
                t.accepted_with_stale.join("; ")
            );
        }
        for (w, n) in &t.words {
            println!("    worded refusal x{n}: {w}");
        }
        for (w, n) in &t.unworded {
            println!("    UNWORDED refusal x{n}: {w}");
        }
        for v in t.violations.iter().take(12) {
            println!("    VIOLATION: {v}");
        }
        bad += t.violations.len();
        unworded += t.unworded.values().sum::<usize>();
        stale_taken += t.accepted_with_stale.len();
        right_lists += usize::from(t.right_list_ok);
    }
    assert_eq!(
        bad, 0,
        "{bad} violation(s) of 'exactly the listed items, once each, under their own ids and names, or a refusal'"
    );
    assert_eq!(
        unworded, 0,
        "{unworded} refusal(s) that do not name the misuse (a bounds panic or the like)"
    );
    assert_eq!(
        stale_taken, 0,
        "{stale_taken} accepted list(s) hold an item kept from before abandon_prepared"
    );
    assert_eq!(
        right_lists,
        scenarios.len(),
        "the right list goes through in every pool"
    );
}
