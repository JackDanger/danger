// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that the traversals of what nests as deep as the input visit it in
//! source order, on a stack that does not grow with the depth. A traversal private to one file
//! is tested in that file's own `mod depth`.

use crate::ast::{ArgLabel, ArgPat, GlobalId, Pat, PatHead};
use crate::elab::shows::matches_sem::scan::{ArgSpelling, binders_of, pat_walk};
use crate::span::Span;
use crate::token::TokIx;

/// Far more levels than [`on_a_small_stack`]'s thread has frames for.
pub(crate) const DEEP: usize = 200_000;

/// `f` on a thread with a 256 KiB stack. At [`DEEP`] levels a function that recurses once a level
/// overflows it whatever its frame; the overflow aborts the whole test program.
pub(crate) fn on_a_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    on_a_stack_of(256 << 10, f)
}

/// `f` on a thread with a stack of `bytes`.
pub(crate) fn on_a_stack_of<T: Send + 'static>(
    bytes: usize,
    f: impl FnOnce() -> T + Send + 'static,
) -> T {
    let small = std::thread::Builder::new().stack_size(bytes);
    small.spawn(f).expect("a thread").join().expect("no panic")
}

/// The label `{tok}`.
pub(crate) fn braces(tok: TokIx) -> ArgLabel {
    ArgLabel {
        tok,
        instance: false,
    }
}

pub(crate) fn con_pat(pats: Vec<Pat>) -> Pat {
    Pat::Con {
        con: PatHead::Con(vec![GlobalId(0)]),
        span: Span { start: 0, end: 1 },
        pats: pats.into_iter().map(ArgPat::Explicit).collect(),
    }
}

/// `leaf` under `deep` levels, by turns a constructor's only argument and a tuple's only component.
pub(crate) fn deep_pat(deep: usize, leaf: Pat) -> Pat {
    (0..deep).fold(leaf, |p, k| match k % 2 {
        0 => con_pat(vec![p]),
        _ => Pat::Tuple(vec![p]),
    })
}

/// [`pat_walk`] gives a pattern before what it holds, and what it holds from left to right;
/// [`binders_of`] lists the binders in that order, a hypothesis after its field.
#[test]
fn a_pattern_is_walked_in_source_order() {
    let v = |k| Pat::Var(TokIx(k));
    let mut p = con_pat(vec![
        Pat::Tuple(vec![v(0), con_pat(vec![Pat::Anon(TokIx(1)), v(2)]), v(3)]),
        con_pat(vec![]),
        Pat::Hyp(TokIx(4), TokIx(5)),
    ]);
    if let Pat::Con { pats, .. } = &mut p {
        pats.insert(1, ArgPat::Named(braces(TokIx(9)), v(6)));
    }
    let seen: Vec<String> = pat_walk(&p)
        .map(|p| match p {
            Pat::Var(t) | Pat::Anon(t) | Pat::Hyp(t, _) => t.0.to_string(),
            Pat::Con { .. } => "c".to_string(),
            Pat::Tuple(_) | Pat::Record(..) => ",".to_string(),
        })
        .collect();
    assert_eq!(seen, ["c", ",", "0", "c", "1", "2", "3", "6", "c", "4"]);
    let mut binders = Vec::new();
    binders_of(&p, &mut binders);
    assert_eq!(binders, [0, 1, 2, 3, 6, 4, 5].map(TokIx));
}

/// Each of `all` is equal to itself and to no other.
fn each_differs<T: PartialEq + std::fmt::Debug>(all: &[T]) {
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} and {b:?}");
        }
    }
}

/// `leaf` under `deep` levels, by turns a tuple's component and a constructor's explicit and named argument.
fn deep_spelling(deep: usize, leaf: ArgSpelling) -> ArgSpelling {
    (0..deep).fold(leaf, |a, k| match k % 3 {
        0 => ArgSpelling::Tuple(vec![a], None),
        1 => ArgSpelling::Con {
            cands: Vec::new(),
            explicit: vec![a],
            named: Vec::new(),
        },
        _ => ArgSpelling::Con {
            cands: Vec::new(),
            explicit: Vec::new(),
            named: vec![(braces(TokIx(0)), a)],
        },
    })
}

/// A call's argument as the scan spells it, nested deep, is freed on a small stack.
#[test]
fn a_deep_spelling_is_freed_on_a_small_stack() {
    on_a_small_stack(|| drop(deep_spelling(DEEP, ArgSpelling::Blank)));
}

/// Two of them are compared there, down to what stands at the bottom, and one is printed.
#[test]
fn a_deep_spelling_is_compared_and_printed_on_a_small_stack() {
    on_a_small_stack(|| {
        let a = deep_spelling(DEEP, ArgSpelling::Blank);
        assert!(a == deep_spelling(DEEP, ArgSpelling::Blank));
        assert!(a != deep_spelling(DEEP, ArgSpelling::Other));
        assert_eq!(format!("{a:?}").matches("Tuple(").count(), DEEP.div_ceil(3));
    });
}

/// Two spellings that differ in a variant, a field or a length are not equal, and `Debug` prints what the derived
/// one prints.
#[test]
fn a_spelling_differs_from_what_differs_from_it_in_one_place() {
    use ArgSpelling::{Binder, Blank, Other, Tuple};
    let con = |cand, explicit, named: Vec<(u32, ArgSpelling)>| ArgSpelling::Con {
        cands: vec![GlobalId(cand)],
        explicit,
        named: (named.into_iter().map(|(x, a)| (braces(TokIx(x)), a))).collect(),
    };
    each_differs(&[
        Blank,
        Other,
        Binder(TokIx(0), 0),
        Binder(TokIx(1), 0),
        Binder(TokIx(0), 1),
        con(0, vec![], vec![]),
        con(1, vec![], vec![]),
        con(0, vec![Blank], vec![]),
        con(0, vec![Other], vec![]),
        con(0, vec![Blank, Blank], vec![]),
        con(0, vec![], vec![(8, Blank)]),
        con(0, vec![], vec![(9, Blank)]),
        con(0, vec![], vec![(8, Other)]),
        con(0, vec![], vec![(8, Blank), (8, Blank)]),
        Tuple(vec![], None),
        Tuple(vec![Blank], None),
        Tuple(vec![Blank], Some(vec![TokIx(0)])),
        Tuple(vec![Blank], Some(vec![TokIx(1)])),
        Tuple(vec![Other], None),
        Tuple(vec![Blank, Blank], None),
    ]);
    let a = con(
        1,
        vec![Binder(TokIx(3), 0), Tuple(vec![Blank, Other], None)],
        vec![(8, Other), (9, Blank)],
    );
    assert_eq!(
        format!("{a:?}"),
        "Con { cands: [GlobalId(1)], explicit: [Binder(TokIx(3), 0), Tuple([Blank, Other], None)], \
         named: [(ArgLabel { tok: TokIx(8), instance: false }, Other), \
         (ArgLabel { tok: TokIx(9), instance: false }, Blank)] }"
    );
}

/// The binders of a pattern nested deep are listed on a small stack: the cache's key needs them
/// outside any task, where a refusal for deep recursion would have nowhere to go.
#[test]
fn the_binders_of_a_deep_pattern_are_listed_on_a_small_stack() {
    on_a_small_stack(|| {
        let mut binders = Vec::new();
        binders_of(&deep_pat(DEEP, Pat::Hyp(TokIx(1), TokIx(2))), &mut binders);
        assert_eq!(binders, [TokIx(1), TokIx(2)]);
    });
}
