// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's content hash is of what its readers can see of it, and of nothing else ([`crate::artifact::content_hash`]).

use crate::session::{
    Cache, CheckOptions, Fault, FaultAt, MemoryModules, NotUsed, RecordUse, Verdict, check_with,
    check_with_fault,
};

const M: &str = "pub data B : Type 0 where\n  t : B\n\nabbrev pub g : B\ng = t\n\nabbrev pub after : B\nafter = t\n";
const R: &str = "from M use B, after\n\nabbrev r : B\nr = after\n";

/// `R`, which imports `M` with the text `m`, checked over the cache `dir`: the content hash in the file that the run
/// leaves of `M`, and what the run did about the record of `M`'s `g`.
fn content_of_m(dir: &std::path::Path, m: String, fault: Option<Fault>) -> (String, RecordUse) {
    let cache = Cache {
        dir: dir.to_path_buf(),
        threads: 0,
    };
    let path = cache.path_of("M");
    let record = antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            cache: Some(cache),
            ..CheckOptions::on(stack)
        };
        let mut files = MemoryModules([("M".to_string(), m)].into_iter().collect());
        let c = match fault {
            Some(fault) => check_with_fault(R, "R", &mut files, options, fault),
            None => check_with(R, "R", &mut files, options),
        };
        assert_eq!(c.verdict(), Verdict::Accepted);
        let m = c.modules.iter().find(|m| m.name == "M").expect("M");
        let g = m.decls.iter().find(|d| d.name == "g").expect("g");
        g.record.clone()
    });
    let file = std::fs::read(path).expect("M's cached file");
    let header = crate::artifact::Header::parse(&file).expect("a header");
    (header.stated.content, record)
}

/// An id that the kernel spent on an item that was withdrawn is nothing that a reader sees. Here the record of `g` is
/// declined once its items are in. They are withdrawn and `g` is elaborated, so `g` and `after` get higher ids than in
/// the first run. Their places among `M`'s definitions are the same.
#[test]
fn a_definition_s_place_does_not_count_ids_that_were_spent() {
    let dir = std::env::temp_dir().join(format!("antt-content-hash-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let (first, _) = content_of_m(&dir, M.to_string(), None);
    let fault = Fault {
        declaration: "g".to_string(),
        at: FaultAt::InstallLimit,
    };
    // (the comment has `M` elaborated again, from its records)
    let (second, record) = content_of_m(&dir, format!("{M}-- a comment\n"), Some(fault));
    let declined = matches!(
        record,
        RecordUse::NotInstalled {
            why: NotUsed::Declined(_),
            ..
        }
    );
    assert!(declined, "{record:?}");
    assert_eq!(second, first);
    let _ = std::fs::remove_dir_all(&dir);
}

/// [`crate::items::KernelItems::hash_of_all_beneath`] of `R.r`, whose type names `M.g`, after a check of `R` over `M` with the text `m`.
fn beneath_r(m: &str, r: &str, cache: Option<Cache>) -> Option<antt_text::hash::Digest> {
    let texts = [("M", m), ("R", r)].map(|(name, text)| (name.to_string(), text.to_string()));
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            session_wanted: cache.is_none(),
            cache,
            ..CheckOptions::on(stack)
        };
        let mut files = MemoryModules(texts.into_iter().collect());
        let c = crate::session::check_modules(&["R".to_string()], &mut files, options);
        let c = c.expect("the session opens");
        assert!(c.accepted());
        let items = crate::items::KernelItems::of(&c.globals);
        assert_eq!(items.hash_of_all_beneath(&c.table, "R.none"), None);
        items.hash_of_all_beneath(&c.table, "R.r")
    })
}

#[test]
fn the_hash_of_all_beneath_an_item_moves_with_what_it_mentions_and_is_not_made_without_a_body() {
    let m = |g: &str, other: &str| {
        format!(
            "pub data B : Type 0 where\n  t : B\n  f : B\n\npub g : B\ng = {g}\n\npub other : B\nother = {other}\n"
        )
    };
    let r = "from M use B, g\n\nr : Id B g g\nr = refl\n";
    let first = beneath_r(&m("t", "t"), r, None);
    assert!(first.is_some());
    assert_eq!(beneath_r(&m("t", "f"), r, None), first);
    assert_ne!(beneath_r(&m("f", "t"), r, None), first);
    // (over a cache, for a caller that wants no session, the abstract `g` enters by its type alone)
    let dir = std::env::temp_dir().join(format!("antt-all-beneath-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let cache = || {
        let (dir, threads) = (dir.clone(), 0);
        Some(Cache { dir, threads })
    };
    assert_eq!(beneath_r(&m("t", "t"), r, cache()), first);
    let edited = format!("{r}\ns : B\ns = g\n");
    assert_eq!(beneath_r(&m("t", "t"), &edited, cache()), None);
    let _ = std::fs::remove_dir_all(&dir);
}
