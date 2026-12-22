// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The file of every accept fixture's session, taken to pieces by a reader written from
//! `docs/export-format.md` (`common/reader.rs`), which shares no code with the writer.

mod common;

use antt_elab::session::kernel::core_session;

/// Every byte of the file is one that the format's description accounts for; each message hashes to
/// the digest before it; and what no digest covers agrees with what one does, as far as
/// `common/reader.rs` lists at its head.
///
/// This fails if the writer and the description part ways anywhere, if a stream cannot be delimited,
/// or if a name, a mention, a count or a scope beside the messages is not the messages'.
#[test]
fn a_reader_written_from_the_description_takes_every_file_to_pieces() {
    let (mut items, mut nodes, mut back) = (0, 0, 0);
    for (path, g) in common::sessions() {
        let file = common::written(&g);
        let read = std::panic::catch_unwind(|| common::reader::read(&file, "a build", "a test"))
            .unwrap_or_else(|_| panic!("{path}: see above"));
        // (every item was checked, but for a text's axioms, which are assumed; then the session is not clean)
        let axioms = g.trust_report().assumed;
        let assumed: Vec<&String> = (read.names.iter().zip(&read.admissions))
            .filter(|(_, admission)| **admission != 1)
            .map(|(name, _)| name)
            .collect();
        assert!(
            read.clean == axioms.is_empty()
                && read.admissions.iter().all(|&a| a == 1 || a == 2)
                && assumed
                    .iter()
                    .map(|n| n.as_str())
                    .eq(axioms.iter().map(|n| &**n)),
            "{path}"
        );
        items += read.names.len();
        nodes += read.nodes;
        back += read.back_references;
    }
    // (so that the test cannot come to hold nothing)
    assert!(
        items > 5000 && nodes > 100_000 && back > 10_000,
        "{items} items, {nodes} nodes, {back} back-references"
    );
}

/// What `antt print` writes of a core session (`Session::print_all`) reads back as what is stored: the
/// same items in the same order, and every root of each the same TREE. (Binder names and sharing are
/// not compared: the stream has no names, a text no sharing.)
///
/// This fails if the printer spells a term by a shorter form that reads back as another term.
#[test]
fn a_printed_session_reads_back_as_the_same_trees() {
    let (mut roots, mut other) = (0, Vec::new());
    for (path, stored) in common::loaded() {
        let mut again = core_session(antt_terms::StackBudget::UNLIMITED);
        again
            .load(
                &stored
                    .print_all(antt_terms::StackBudget::UNLIMITED)
                    .unwrap(),
            )
            .unwrap_or_else(|e| panic!("{path}: the print is refused: {e}"));
        let read = |s: &antt_text::Session| {
            let file = common::written(s.globals());
            common::reader::read_as_trees(&file, "a build", "a test")
        };
        let (stored, again) = (read(&stored), read(&again));
        assert_eq!(
            (&stored.names, &stored.kinds),
            (&again.names, &again.kinds),
            "{path}"
        );
        for ((name, was), is) in stored.names.iter().zip(&stored.trees).zip(&again.trees) {
            roots += was.len();
            if was != is {
                other.push(format!("{path}: {name}"));
            }
        }
    }
    assert!(roots > 10_000, "only {roots} roots");
    assert!(
        other.is_empty(),
        "printed and read again, these are other trees:\n{}",
        other.join("\n")
    );
}

/// The same of a session that the ELABORATOR made: the standard library, `lib/src`, from source. What `antt print --standalone` writes of it
/// (`antt_text::session::print_items` of all that the kernel holds but the built-ins, each item after what it mentions) reads back as what is
/// stored: the same items under the same names, of the same kinds and admitted the same way, and every root of each the same TREE.
#[test]
fn a_printed_library_reads_back_as_the_same_trees() {
    use antt_elab::session::{CheckOptions, check_library};
    use antt_text::session::{after_all_that_they_rest_on, print_items};
    use std::collections::BTreeSet as Set;
    type Items = std::collections::BTreeMap<String, (u8, u8, Vec<Vec<u8>>)>;
    let by_name = |g: &antt_terms::Globals| -> Items {
        let file = common::written(g);
        let read = common::reader::read_as_trees(&file, "a build", "a test");
        let rest = (read.kinds.into_iter().zip(read.admissions)).zip(read.trees);
        (read.names.into_iter().zip(rest))
            .map(|(name, ((kind, admission), trees))| (name, (kind, admission, trees)))
            .collect()
    };
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
    antt_terms::with_large_stack(move |stack| {
        let project = antt_elab::project::Project::read(&file).expect("the project file");
        let checked = check_library(&project, 0, CheckOptions::on(stack)).expect("checked");
        assert!(
            checked.accepted(),
            "the standard library is admitted in full"
        );
        let g = &checked.globals;
        use antt_terms::globals::ItemRef;
        let built_in = |item: &ItemRef| matches!(*item, ItemRef::Def(d) if g.is_prelude(d));
        let all: Vec<_> = g.item_refs().filter(|item| !built_in(item)).collect();
        let mentioned: Set<_> = (all.iter().flat_map(|it| g.mentions_of(*it)).copied()).collect();
        let on_top: Vec<_> = (all.iter().copied().filter(|it| !mentioned.contains(it))).collect();
        let in_order = after_all_that_they_rest_on(g, &on_top);
        let text = print_items(g, &in_order, stack).expect("it is printed");
        let mut again = core_session(stack);
        again
            .load(&text)
            .unwrap_or_else(|e| panic!("the print is refused: {e}"));
        let (stored, again) = (by_name(g), by_name(again.globals()));
        assert!(stored.len() > 1500, "only {} items", stored.len());
        let names = |items: &Items| items.keys().cloned().collect::<Vec<_>>();
        assert_eq!(names(&stored), names(&again));
        let other: Vec<&String> = (stored.iter())
            .filter(|(name, item)| again[*name] != **item)
            .map(|(name, _)| name)
            .collect();
        assert!(
            other.is_empty(),
            "printed and read again, these are other items: {other:?}"
        );
    });
}

/// The reader's comparison of a term with the same term under further variables, by which it holds a
/// path constructor's `sort_tm` to its hashed type, is the kernel's own shift: a variable bound inside
/// the term stays, a free one moves.
///
/// This fails if the reader takes a bound variable for a free one, or loses count of the binders
/// it has passed.
#[test]
fn a_term_put_under_further_variables_is_the_kernels_shift_of_it() {
    use antt_terms::syntax::{Ix, Tm};
    let g = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
    let ts = g.terms();
    let (v0, v1, x) = (ts.add(Tm::Var(Ix(0))), ts.add(Tm::Var(Ix(1))), ts.name("x"));
    // v0 (λ. v0 v1): one node, v0, free outside the λ and bound inside it
    let shared = ts.add(Tm::App(v0, ts.add(Tm::Lam(x, ts.add(Tm::App(v0, v1))))));
    // {a : v0; b : v0; c : v2}: the second field's v0 is the first field, the third's v2 is free
    let v2 = ts.add(Tm::Var(Ix(2)));
    let fields = ts.fields(&[(ts.name("a"), v0), (ts.name("b"), v0), (ts.name("c"), v2)]);
    for t in [shared, ts.add(Tm::RecTy(fields)), ts.add(Tm::Pi(x, v0, v1))] {
        let stream = |t| {
            let mut out = Vec::new();
            antt_export::stream::root(ts, &g, t, &mut out);
            out
        };
        let (term, shifted) = (stream(t), stream(ts.shift(t, 0, 3)));
        for more in 0..6 {
            let is = common::reader::is_put_under(&term, &shifted, more);
            assert_eq!(is, more == 3, "by {more}");
        }
    }
}
