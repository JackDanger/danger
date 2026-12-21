// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The reader of the binary item form answers a malformed body with an error in words, never with a
//! panic (`crates/antt-text/src/binary.rs`). A system's run holds a cofibration and a term for each
//! clause, and a box's holds four parts and three for each tube. Each test takes an encoding that
//! loads and gives one run a length that its form does not take.

use antt_elab::session::kernel::core_session;
use antt_terms::globals::ItemRef;
use antt_text::binary::tag;
use antt_text::{Item, Pool, Schedule};

fn encoded(src: &str) -> Vec<u8> {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load(src).expect("admitted");
    let items: Vec<ItemRef> = (s.items().iter())
        .map(|it| match *it {
            Item::Def(d) => ItemRef::Def(d),
            Item::Data(x) => ItemRef::Data(x),
            Item::Record(r) => ItemRef::Record(r),
        })
        .collect();
    antt_text::binary::encode(s.globals(), &items, &|x| s.data_sig(x).cloned()).expect("encodable")
}

/// What a fresh session says of `bytes`: `Ok` if it loads them, else the refusal's words. A panic
/// fails the test.
fn loaded(bytes: &[u8]) -> Result<(), String> {
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    s.load_items(bytes, "", &Pool::new(0), Schedule::Fifo)
        .map(|_| ())
        .map_err(|e| e.to_string())
}

/// Every place in `bytes` where `form`'s tag is followed by the length `len`, altered by `alter`.
fn each_altered(
    bytes: &[u8],
    form: u8,
    len: u8,
    alter: impl Fn(&mut Vec<u8>, usize),
) -> Vec<Vec<u8>> {
    (4..bytes.len() - 6)
        .filter(|&at| bytes[at] & !tag::OWN == form && bytes[at + 1] == len)
        .map(|at| {
            let mut crafted = bytes.to_vec();
            alter(&mut crafted, at);
            crafted
        })
        .collect()
}

#[test]
fn a_systems_run_cut_to_one_part_is_refused() {
    let bytes = encoded(
        "t : (A : Type 0) (x : A) (i : 𝕀) → [ i = 0 ] → A\n\
         t = λ A x (i : 𝕀). λ [ i = 0 ]. [ i = 0 ↦ x ]\n",
    );
    loaded(&bytes).expect("as encoded");
    let crafted = each_altered(&bytes, tag::SYS, 2, |c, at| {
        c[at + 1] = 1;
        c.remove(at + 3);
    });
    assert_eq!(crafted.len(), 1, "the one system");
    let words = loaded(&crafted[0]).expect_err("a system's run of one part");
    assert!(words.contains("a system run of length 1"), "{words}");
}

#[test]
fn a_boxs_run_lengthened_to_five_parts_is_refused() {
    let bytes = encoded(
        "data Two : Type 0 where\n  a : Two\n  b : Two\n\n\
         ok : (j : 𝕀) → hcom 0 j (Type 0) [] Two\nok = λ (j : 𝕀). box 0 j Two [] a\n",
    );
    loaded(&bytes).expect("as encoded");
    let crafted = each_altered(&bytes, tag::BOX, 4, |c, at| {
        c[at + 1] = 5;
        let last = c[at + 5];
        c.insert(at + 6, last);
    });
    assert_eq!(crafted.len(), 1, "the one box");
    let words = loaded(&crafted[0]).expect_err("a box's run of five parts");
    assert!(words.contains("a box run of length 5"), "{words}");
}
