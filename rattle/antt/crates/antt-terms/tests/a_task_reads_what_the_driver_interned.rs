// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A session has one arena that writes (`Terms::new`: the driver), and tasks that read it (`Terms::over`).
//! The driver keeps each level, name and literal twice: as a value, which it reads itself, and as bytes
//! in the shared tables, which tasks read. Both must read the same.

use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::syntax::{LevelId, Lit, LitId, Name, Terms, Tm};

/// An extension to own the literals. The arena asks it nothing.
#[derive(Debug)]
struct Opaque;

impl NativeExtension for Opaque {
    fn name(&self) -> &'static str {
        "opaque"
    }
    fn summary(&self) -> &'static str {
        "byte strings"
    }
}

static EXTENSIONS: [ExtensionRef; 1] = [&Opaque];

/// `n` bytes that repeat every 251 places. 251 divides no power of two, so bytes read at an offset
/// that has lost its high bits differ from the bytes written.
fn bytes(n: usize) -> Vec<u8> {
    (0..n).map(|i| (i % 251) as u8).collect()
}

/// `max(c, α₀ + c, α₁ + c + 1, …)` over `params` parameters, all of it raised by `more` × (2³² − 1).
fn level(params: u32, c: u32, more: u32) -> Level {
    let l = (0..params).fold(Level::constant(c), |l, k| {
        l.max(&Level::param(LevelParam(k), c + k))
    });
    (0..more).fold(l, |l, _| l.plus(u32::MAX).expect("far below the limit"))
}

/// What `who` reads of each id is what was interned, and interning the same thing again finds the id.
fn reads(
    ts: &Terms,
    who: &str,
    levels: &[(Level, LevelId)],
    names: &[(String, Name)],
    literals: &[(Lit, LitId)],
) {
    for (l, id) in levels {
        assert_eq!(
            &ts.get_level(*id),
            l,
            "{who}: get_level (left) is not the level interned"
        );
        assert_eq!(
            ts.level(l.clone()),
            *id,
            "{who}: level() does not find the driver's id"
        );
    }
    // (not assert_eq!, which would print up to 210,000 bytes twice)
    for (n, id) in names {
        let bytes = n.len();
        let read = ts.name_str(*id);
        assert!(
            &*read == n.as_str(),
            "{who}: name_str of a name of {bytes} bytes is not what was interned"
        );
        assert_eq!(
            ts.name(n),
            *id,
            "{who}: name() does not find the driver's id of a name of {bytes} bytes"
        );
    }
    for (l, id) in literals {
        let bytes = l.bytes.len();
        assert!(
            &ts.get_lit(*id) == l,
            "{who}: get_lit of a literal of {bytes} bytes is not what was interned"
        );
        let found = ts.lit(l.clone());
        assert_eq!(
            found,
            (*id, false),
            "{who}: lit() does not find the driver's id of a literal of {bytes} bytes"
        );
    }
}

#[test]
fn a_task_reads_what_the_driver_interned() {
    let (opaque, _) = NativeRegistry::new(&EXTENSIONS)
        .get("opaque")
        .expect("the extension is registered");
    let ts = &Terms::new();

    // no parameter to six; offsets of one byte, of four, and past 32 bits; then the arithmetic limit,
    // and a parameter past 16 bits
    let mut levels: Vec<Level> = (0..=6)
        .flat_map(|params| {
            [(0, 0), (7, 0), (u32::MAX - 6, 0), (1, 3)].map(|(c, more)| level(params, c, more))
        })
        .collect();
    let far = [(LevelParam(0), Level::LIMIT), (LevelParam(u32::MAX), 1)];
    levels.push(Level::from_summands(Level::LIMIT, &far).expect("at the limit, not past it"));
    let levels: Vec<_> = (levels.into_iter())
        .map(|l| (l.clone(), ts.level(l)))
        .collect();

    // no letter, one, 300 and 70,000, in letters of one, two and three bytes
    let names: Vec<_> = [0, 1, 300, 70_000]
        .into_iter()
        .flat_map(|n| ["a", "λ", "ℕ"].map(|letter| letter.repeat(n)))
        .map(|n| (n.clone(), ts.name(&n)))
        .collect();

    // (the last lies past 2¹⁶ bytes of payload)
    let literals: Vec<_> = [0, 1, 255, 256, 70_000, 257]
        .into_iter()
        .map(|n| Lit {
            ext: opaque,
            bytes: bytes(n).into(),
        })
        .map(|l| (l.clone(), ts.lit(l).0))
        .collect();

    reads(ts, "the driver", &levels, &names, &literals);
    // A task's arena is `Terms::over` the shared tables. (`Globals::in_task` would not do: its
    // evaluator reads the session's own arena, which is the driver's.)
    ts.settle();
    let task = Terms::over(ts.shared());
    assert!(task.is_scratch());
    reads(&task, "a task", &levels, &names, &literals);
}

/// A literal is a leaf to every walk.
#[test]
fn a_literal_has_no_parts() {
    let (opaque, _) = NativeRegistry::new(&EXTENSIONS)
        .get("opaque")
        .expect("the extension is registered");
    let ts = &Terms::new();
    let (id, _) = ts.lit(Lit {
        ext: opaque,
        bytes: bytes(3).into(),
    });
    let t = ts.add(Tm::Lit(id));
    assert!(
        ts.children(t).is_empty(),
        "children lists a part of a literal"
    );
    assert!(
        ts.children_under(t).is_empty(),
        "children_under lists a part of a literal"
    );
    assert!(
        ts.shape(t).is_some_and(|(_, parts)| parts.is_empty()),
        "shape has no arm for a literal, or gives it a part"
    );
    let again = ts.map_shape(t, &mut |_, _| {
        panic!("map_shape hands over a part of a literal")
    });
    assert_eq!(again, Some(t), "map_shape made another node of a literal");
    assert_eq!(ts.shift(t, 0, 5), t, "shift made another node of a literal");
}
