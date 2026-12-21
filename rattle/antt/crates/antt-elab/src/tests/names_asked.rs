// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! About a name that a print spells with a dot the display asks nothing, unless a binder in view has that very name (`LiveScope::concerns_a_binder`). So a checked
//! file is held to no such name.
//!
//! Here a `search` in the body of an `abbrev` tells in a note the proof that it found. The proof names a rule that the file's header does not bring, which is printed whole: `A.p1`.

use super::axioms::{Room, over, run_over};
use crate::records::ReadKind;
use crate::session::{Cache, CheckedFile, LibraryChecked, ModuleOrigin};

const A: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data P : N → Type 0 where\n  pz : P z\n\npub p1 : P z\np1 = pz\n\npub ruleset rs = (p1)\n";
const B: &str = "from A use N, z, P, rs\n\nabbrev pub b : P z\nb = search rs\n";

fn report_of<'c>(c: &'c LibraryChecked, module: &str) -> &'c crate::session::ModuleReport {
    (c.modules.iter().find(|m| m.name == module)).expect("it is reported")
}

fn left_unopened(c: &LibraryChecked, module: &str) -> bool {
    matches!(&report_of(c, module).checked_file, CheckedFile::Held(how) if how.unopened())
}

/// The bytes of the checked file of `module` in the cache at `dir`.
fn bytes_of(dir: &std::path::Path, module: &str) -> Vec<u8> {
    let cache = Cache {
        dir: dir.to_path_buf(),
        threads: 0,
    };
    std::fs::read(cache.path_of(module)).expect("its checked file")
}

/// The names of the reads "is there a kernel item named exactly …" in the checked file of `module`.
fn asked(dir: &std::path::Path, module: &str) -> Vec<String> {
    let bytes = bytes_of(dir, module);
    let header = crate::artifact::Header::parse(&bytes).expect("a header");
    let reads = header.parsed_reads(&bytes).expect("well formed");
    (reads.expect("all there").iter())
        .filter(|r| r.read.kind == ReadKind::NameTaken)
        .map(|r| r.read.name.to_string())
        .collect()
}

/// `reader`, which stands above `owner`, prints `{owner}.p1` in a note, and its checked file lists no question about a dotted name. So whatever `owner` comes to declare under a name
/// that the display would have tried, the reader is left unopened, and its file is the one that a check from nothing writes.
fn is_held_to_no_dotted_name(tag: &str, (reader, text): (&str, &str), owner: &str) {
    let declares = [
        "pub p1' : P z\np1' = pz\n",
        "pub data D : Type 0 where\n  p1' : D\n",
        "pub p : P z\np = pz\n",
    ];
    for (nth, declaration) in declares.into_iter().enumerate() {
        let room = Room::new(&format!("names-asked-{tag}-{nth}"));
        let [dir, fresh] = ["cache", "fresh"].map(|d| room.0.join(d));
        let roots = [owner, reader];
        let check = |a: &str, dir: &std::path::Path| {
            let texts = [(owner, a), (reader, text)];
            run_over(&texts, &roots, over(dir.to_path_buf(), false))
        };
        let filled = check(A, &dir);
        assert!(filled.accepted());
        // (PREMISE: the whole name is printed)
        let notes: Vec<&str> = (report_of(&filled, reader).decls.iter())
            .flat_map(|d| d.notes.iter().map(|(_, note)| note.as_str()))
            .collect();
        let whole = format!("{owner}.p1");
        assert!(notes.iter().any(|note| note.contains(&whole)), "{notes:?}");
        let dotted: Vec<String> = (asked(&dir, reader).into_iter())
            .filter(|name| name.contains('.'))
            .collect();
        assert_eq!(dotted, Vec::<String>::new());
        let edited = format!("{A}\n{declaration}");
        let after = check(&edited, &dir);
        assert!(after.accepted() && after.first_attempt.is_none());
        assert!(
            !left_unopened(&after, owner) && left_unopened(&after, reader),
            "{declaration}"
        );
        // (what the file kept of the note is told as before)
        let ModuleOrigin::Artifact { notes: kept, .. } = &report_of(&after, reader).origin else {
            panic!("{:?}", report_of(&after, reader).origin);
        };
        assert!(format!("{kept:?}").contains(&whole), "{kept:?}");
        assert!(check(&edited, &fresh).accepted());
        assert!(
            bytes_of(&dir, reader) == bytes_of(&fresh, reader),
            "{declaration}"
        );
    }
}

#[test]
fn a_file_is_held_to_no_dotted_name_that_a_print_of_it_mentions() {
    is_held_to_no_dotted_name("beside", ("B", B), "A");
}

/// Nor is a module held so to the names under a module below it.
#[test]
fn a_parent_is_held_to_no_dotted_name_under_its_child() {
    let parent = "pub mod A\n\nfrom M.A use N, z, P, rs\n\nabbrev pub b : P z\nb = search rs\n";
    is_held_to_no_dotted_name("child", ("M", parent), "M.A");
}
