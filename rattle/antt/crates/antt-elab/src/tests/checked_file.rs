// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module's report says of its checked artifact in the cache directory
//! ([`crate::session::ModuleReport::checked_file`]).

use crate::artifact::Validity;
use crate::session::{
    Cache, CheckOptions, CheckedFile, MemoryModules, ModuleOrigin, check_modules,
};

const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const TOP: &str = "from Base use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n";

/// `Top`, which imports `Base`, checked over the cache directory `dir`: what the reports of `Base`
/// and of `Top` say of their checked files.
fn checked(dir: &std::path::Path, base: &str, top: &str) -> [CheckedFile; 2] {
    let files = [("Base", base), ("Top", top)]
        .iter()
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .collect();
    let cache = Cache {
        dir: dir.to_path_buf(),
        threads: 0,
    };
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            cache: Some(cache),
            ..CheckOptions::on(stack)
        };
        let c = check_modules(&["Top".to_string()], &mut MemoryModules(files), opts)
            .expect("the session opens");
        assert!(c.accepted(), "{:?}", c.modules);
        ["Base", "Top"].map(|name| {
            let m = c.module(name).expect("reported");
            // (the types do not tie the two fields: `Held` goes with `ModuleOrigin::Artifact` alone)
            assert_eq!(
                matches!(m.checked_file, CheckedFile::Held(_)),
                matches!(m.origin, ModuleOrigin::Artifact { .. }),
                "{name}: {:?}, {:?}",
                m.checked_file,
                m.origin
            );
            m.checked_file.clone()
        })
    })
}

#[test]
fn a_report_says_how_the_checked_file_held_or_why_it_was_passed_over() {
    let dir = std::env::temp_dir().join(format!("antt-checked-file-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let held = |said: &[CheckedFile; 2]| {
        (said.iter())
            .all(|m| matches!(m, CheckedFile::Held(Validity::Loaded { reads }) if *reads > 0))
    };
    let passed_over =
        |said: &CheckedFile| matches!(said, CheckedFile::PassedOver(why) if !why.is_empty());
    assert_eq!(
        checked(&dir, BASE, TOP),
        [CheckedFile::NotFound, CheckedFile::NotFound]
    );
    let first = checked(&dir, BASE, TOP);
    assert!(held(&first), "{first:?}");
    let tops_file = || {
        std::fs::read(
            Cache {
                dir: dir.clone(),
                threads: 0,
            }
            .path_of("Top"),
        )
    };
    let written = tops_file().expect("Top has a file");
    // a comment added to `Base`, and then a private definition: it is elaborated again, and `Top`'s file holds by
    // what it may see of `Base`'s table and by its recorded reads
    let commented = format!("{BASE}-- a comment\n");
    let longer = format!("{commented}\nhelper : ℕ\nhelper = zero\n");
    for base_text in [&commented, &longer] {
        let [base, top] = checked(&dir, base_text, TOP);
        assert!(passed_over(&base), "{base:?}");
        assert_eq!(top, first[1]);
        // (and its bytes are as they were: it states nothing of `Base` but what it read)
        assert!(tops_file().is_ok_and(|now| now == written));
    }
    let commented = longer;
    let again = checked(&dir, &commented, TOP);
    assert!(held(&again), "{again:?}");
    let edited = format!("{TOP}\nabbrev two : ℕ\ntwo = suc one\n");
    let [base, top] = checked(&dir, &commented, &edited);
    assert!(base == first[0] && passed_over(&top), "{base:?}, {top:?}");
    // a file that does not parse is a file all the same
    let cache = Cache {
        dir: dir.clone(),
        threads: 0,
    };
    std::fs::write(cache.path_of("Top"), "no checked file").expect("written");
    let [base, top] = checked(&dir, &commented, &edited);
    assert!(base == first[0] && passed_over(&top), "{base:?}, {top:?}");
    let _ = std::fs::remove_dir_all(&dir);
}
