// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function with many slots finds each request again.

use base::ItemId;
use mir::{GenericArg, Generics, List};
use recipes::Slots;

const COUNT: u32 = 100;

fn start(slots: &mut Slots) {
    let generics = Generics {
        parameter_count: 1,
        terms: List::new(&[]),
    };
    assert!(slots.start(&generics).is_ok());
}

/// One request of each kind, which differ only in their kind, arguments or path.
fn ask_all(slots: &mut Slots, term: u32) -> Vec<Option<i32>> {
    let id = ItemId::root("f");
    vec![
        slots.term(term).ok(),
        slots.layout(term).ok(),
        slots.vtable(term).ok(),
        slots.offset(0, &[(0, term)]).ok(),
        slots.offset(0, &[(term, 0)]).ok(),
        slots.field_type(0, &[(0, term)]).ok(),
        slots.callee(id, List::new(&[GenericArg::Known(term)])).ok(),
        slots.method(0, term, List::new(&[])).ok(),
        slots.constant(0, term).ok(),
    ]
}

#[test]
fn each_request_keeps_its_slot() {
    let mut slots = Slots::new();
    // What the first function asked for is nothing to the second.
    for first in [1, 50u8] {
        let first = first as u32;
        start(&mut slots);
        let mut next = -16i32;
        let mut given = Vec::new();
        for term in first..first + COUNT {
            assert_eq!(slots.find_term(term), None);
            let offsets = ask_all(&mut slots, term);
            for offset in &offsets {
                assert_eq!(*offset, Some(next));
                next = next.wrapping_sub(8);
            }
            given.push((term, offsets));
        }
        for (term, offsets) in given {
            assert!(ask_all(&mut slots, term) == offsets);
            assert_eq!(slots.find_term(term), slots.term(term).ok());
        }
    }
}

#[test]
fn a_term_is_required_once() {
    let mut slots = Slots::new();
    for first in [1, 50u8] {
        let first = first as u32;
        start(&mut slots);
        for term in first..first + COUNT {
            assert!(!slots.is_required(term));
            assert!(slots.require(term).is_ok());
            assert!(slots.require(first).is_ok());
        }
        for term in first..first + COUNT {
            assert!(slots.is_required(term));
            assert!(slots.require(term).is_ok());
        }
        assert_eq!(slots.required().len(), COUNT as usize);
    }
}
