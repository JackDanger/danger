// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::globals::ItemRef;
use crate::syntax::DefId;
use crate::trace::ReadKind;

/// A read gives back its item and its kind, at the ends of the ids too, and two reads are equal only if both are.
#[test]
fn a_read_holds_its_item_and_its_kind_whole() {
    use crate::syntax::{DataId, RecordId};
    use crate::trace::Read;
    use ReadKind::{Answer, Body, Interface, Rank};
    let mut all = Vec::new();
    for id in [0, 1, 255, 256, (1 << 31) - 1, 1 << 31, u32::MAX] {
        for item in [
            ItemRef::Def(DefId(id)),
            ItemRef::Data(DataId(id)),
            ItemRef::Record(RecordId(id)),
        ] {
            all.extend([Interface, Body, Answer, Rank].map(|kind| (item, kind)));
        }
    }
    let mut task = crate::trace::TaskState::default();
    for &(item, kind) in all.iter().chain(&all) {
        task.record(item, kind);
    }
    let kept = &task.trace().reads;
    assert_eq!(Vec::from_iter(kept.iter().map(|r| (r.item(), r.kind))), all);
    assert_eq!(size_of::<Read>(), 6);
}

/// The walk of all that some roots reach calls its function once for each node, on the same nodes and in the same order,
/// wherever the caller says that the item's own block begins: below all of them, among them, at the youngest, or above it.
#[test]
fn the_walk_of_what_is_reachable_does_not_turn_on_where_the_block_is_said_to_begin() {
    let b = B::new();
    // `shared` is reached more than once from each root, and the roots share `pair`
    let shared = b.t().add(Tm::App(b.ty(0), b.ty(1)));
    let pair = b.t().add(Tm::App(shared, shared));
    let (left, right) = (
        b.t().add(Tm::App(pair, shared)),
        b.t().add(Tm::App(b.ty(2), pair)),
    );
    // (200 nodes more, so that the marks of the younger ones fill several words)
    let tall = (0..200).fold(right, |t, _| b.t().add(Tm::App(t, shared)));
    let walk = |low: u32, roots: [TmId; 2]| {
        let mut met = Vec::new();
        (b.t()).for_each_reachable_mostly_from(low, &roots, |t, _| met.push(t));
        met
    };
    let walked = |low: u32| walk(low, [left, tall]);
    let plain = walked(u32::MAX);
    let mut sorted = plain.clone();
    sorted.sort_unstable();
    assert!(sorted.windows(2).all(|w| w[0] != w[1]), "a node met twice");
    assert!(
        [shared, pair, left, right, tall]
            .iter()
            .all(|t| plain.contains(t))
    );
    assert!(plain.len() > 200);
    let (at, from_right) = (|t: TmId| t.index(), [0, 31, 32, 33, 63, 64, 65, 128]);
    let lows = [0, at(shared), at(pair), at(left), at(tall), at(tall) + 1];
    for low in (lows.into_iter()).chain(from_right.map(|n| at(right) + n)) {
        assert_eq!(walked(low), plain, "from {low}");
        // (the youngest root first)
        assert_eq!(
            walk(low, [tall, left]),
            walk(u32::MAX, [tall, left]),
            "from {low}"
        );
    }
}

/// An honest node whose run is cut away under it and filled again, naming a later node (done on the
/// table itself: no public call cuts a run under a node it keeps). Returns the node and the later
/// one.
fn a_node_made_to_name_a_later_term(b: &B) -> (TmId, TmId) {
    let older = b.t().add(Tm::I0);
    let run = b.t().args(&[older, older]);
    let node = b.t().add(Tm::Sys(run));
    let later = b.t().add(Tm::I1);
    b.t().cut_argument_runs_from(run);
    assert_eq!(
        b.t().args(&[older, later]),
        run,
        "the same run is issued again with other contents"
    );
    (node, later)
}

/// A root below the open segment that names a later term is refused when it is prepared.
#[test]
#[should_panic(expected = "which is not an OLDER term")]
fn a_root_below_the_segment_that_names_a_later_term_is_refused() {
    let mut b = B::new();
    let (bad, _) = a_node_made_to_name_a_later_term(&b);
    b.g.discard_open_terms();
    let ty = b.ty(0);
    drop(b.g.prepare_definition("A", &[], ty, bad));
}
