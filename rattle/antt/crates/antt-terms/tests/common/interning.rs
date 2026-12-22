// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the tests of the kernel's interners share: a model, a generator, and different values with
//! one hash.
//!
//! An interner finds candidates by a value's hash and then asks of each whether it IS the value.
//! How much of the hash must agree before it asks differs. The arena's index wants 31 bits and the
//! place in the table, which two values drawn at random never give, so that there the question is
//! only ever answered yes. The pairs that [`colliding`] makes agree in all 64 bits.
//!
//! The kernel's hasher is public (`store::FixedHasher`), and takes a word at a time. Its state
//! after a word is a function of `state.rotate_left(5) ^ word`. So two values that differ in an
//! earlier word can be brought back to one state by the choice of a later word, and equal words
//! after that keep the two states equal. That is all that is assumed of it, and [`colliding`]
//! asserts what comes of it: the two hashes are equal.
//!
//! What such pairs cannot show:
//! - Two values with one hash differ in at least two words. So a comparison that leaves out ONE
//!   word, or takes a shorter value for the whole, passes whatever pairs are made.
//! - If an interner stops hashing with `FixedState`, or hashes another form of the value, the pairs
//!   stop meeting in it, and no test says so. Then plant "the comparison answers yes" again.
// (each file that has this module uses a part of it)
#![allow(dead_code)]

use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::store::{FixedHasher, FixedState};
use antt_terms::syntax::Lit;
use std::collections::HashMap;
use std::fmt::Debug;
use std::hash::{BuildHasher, Hash, Hasher};
use std::sync::Arc;

// ---- the model ----

/// What one interner has been seen to answer. It holds the values themselves, both ways.
#[derive(Clone)]
pub struct Model<V, I> {
    id_of: HashMap<V, I>,
    value_of: HashMap<I, V>,
}

impl<V: Clone + Eq + Hash + Debug, I: Copy + Eq + Hash + Debug> Model<V, I> {
    pub fn new() -> Model<V, I> {
        Model {
            id_of: HashMap::new(),
            value_of: HashMap::new(),
        }
    }

    /// Checks the id that `who` gave `v` against every earlier answer: equal ids if and only if
    /// equal values. Says whether `v` was new to it.
    pub fn answered(&mut self, who: &str, v: &V, id: I) -> bool {
        match self.id_of.get(v) {
            Some(&known) => assert_eq!(id, known, "{who}: one value, two ids: {v:?}"),
            None => {
                if let Some(other) = self.value_of.insert(id, v.clone()) {
                    panic!("{who}: one id, {id:?}, for two values: {other:?} and {v:?}");
                }
            }
        }
        self.id_of.insert(v.clone(), id).is_none()
    }

    /// Every id given so far, with its value.
    pub fn given(&self) -> impl Iterator<Item = (I, &V)> {
        self.value_of.iter().map(|(&id, v)| (id, v))
    }

    pub fn len(&self) -> usize {
        self.id_of.len()
    }
}

// ---- one hash, two values ----

pub fn hash_of<T: Hash + ?Sized>(x: &T) -> u64 {
    FixedState::default().hash_one(x)
}

/// The kernel's hasher, noting each word that it is given and its state before that word.
#[derive(Default)]
struct Noting {
    hasher: FixedHasher,
    words: Vec<(u64, u64)>,
}

impl Hasher for Noting {
    fn finish(&self) -> u64 {
        self.hasher.finish()
    }
    /// Bytes go in as the kernel's hasher takes them: eight to a word, the rest padded with zeros,
    /// then their number. ([`state_before`] asserts that the two end alike.)
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
        self.write_usize(bytes.len());
    }
    fn write_u64(&mut self, word: u64) {
        self.words.push((self.hasher.finish(), word));
        self.hasher.write_u64(word);
    }
    fn write_u8(&mut self, word: u8) {
        self.write_u64(u64::from(word));
    }
    fn write_u32(&mut self, word: u32) {
        self.write_u64(u64::from(word));
    }
    fn write_usize(&mut self, word: usize) {
        self.write_u64(word as u64);
    }
}

/// The hasher's state before the last word of `x` that is `word`.
fn state_before<T: Hash>(x: &T, word: u64) -> u64 {
    let mut noting = Noting::default();
    x.hash(&mut noting);
    assert_eq!(
        noting.finish(),
        hash_of(x),
        "the kernel's hasher no longer takes its words as this file thinks"
    );
    let found = noting.words.iter().rev().find(|&&(_, w)| w == word);
    found
        .expect("a value hashes the word that it was made from")
        .0
}

/// Two different values with one hash. `make(early, late)` makes a value that hashes the word
/// `early` and after it the word `late`, or `None` where those two make no value. The `earlies` are
/// tried in turn against the first of them.
pub fn colliding<T: Hash + Eq + Debug>(
    make: impl Fn(u64, u64) -> Option<T>,
    mut earlies: impl Iterator<Item = u64>,
    late: u64,
) -> [T; 2] {
    let first = earlies.next().expect("a first word");
    let a = make(first, late).expect("the first pair of words makes a value");
    let before_a = state_before(&a, late);
    let b = earlies
        .find_map(|early| {
            let before_b = state_before(&make(early, late)?, late);
            make(
                early,
                late ^ before_a.rotate_left(5) ^ before_b.rotate_left(5),
            )
        })
        .expect("one of the words tried gives a second value");
    assert_ne!(a, b, "the two are to be different values");
    assert_eq!(hash_of(&a), hash_of(&b), "the two are to have one hash");
    [a, b]
}

/// Where the two words in which a pair differs stand among the words that the two share: how many
/// of those come before, and how many after. A comparison that looked at the head only, or at the
/// tail only, would take the two of some pair for one.
const FRAMES: [(usize, usize); 4] = [(0, 0), (2, 2), (2, 0), (0, 2)];

/// A pair with one hash for each of [`FRAMES`]. `make` makes a value that hashes the words given,
/// in that order, or `None` where they make no value. `shared` is the word that the two share.
pub fn pairs<T: Hash + Eq + Debug>(
    make: impl Fn(&[u64]) -> Option<T>,
    earlies: impl Iterator<Item = u64> + Clone,
    late: u64,
    shared: u64,
) -> Vec<[T; 2]> {
    assert_ne!(shared, late, "the late word is found again by its value");
    let framed = |(before, after): (usize, usize)| {
        let words =
            |early, late| [vec![shared; before], vec![early, late], vec![shared; after]].concat();
        colliding(
            |early, late| make(&words(early, late)),
            earlies.clone(),
            late,
        )
    };
    FRAMES.map(framed).into()
}

/// The bytes of some words.
pub fn bytes_of(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

// ---- owners of literals ----

/// An extension to own literals. Neither an arena nor a task's interner asks it anything.
#[derive(Debug)]
struct Opaque(&'static str);

impl NativeExtension for Opaque {
    fn name(&self) -> &'static str {
        self.0
    }
    fn summary(&self) -> &'static str {
        "byte strings"
    }
}

static OWNERS: [ExtensionRef; 2] = [&Opaque("one"), &Opaque("other")];

pub fn two_owners() -> [ExtIx; 2] {
    let registry = NativeRegistry::new(&OWNERS);
    ["one", "other"].map(|name| registry.get(name).expect("registered").0)
}

/// Literals of both owners: short payloads of few values, so that one payload comes up under both,
/// and payloads of up to three words, each under both. No two are equal.
pub fn literals(rng: &mut Rng, owners: [ExtIx; 2]) -> Vec<Lit> {
    let mut payload = |longest: usize, values: usize| -> Arc<[u8]> {
        (0..rng.below(longest + 1))
            .map(|_| rng.below(values) as u8)
            .collect()
    };
    let mut all: Vec<Lit> = Vec::new();
    for k in 0..300 {
        let bytes = if k % 3 == 0 {
            payload(24, 2)
        } else {
            payload(4, 3)
        };
        all.extend(owners.map(|ext| Lit {
            ext,
            bytes: bytes.clone(),
        }));
    }
    all.sort_by_key(|l| (l.ext, l.bytes.clone()));
    all.dedup();
    rng.shuffle(&mut all);
    all
}

/// Pairs of literals of one owner with one hash.
pub fn pairs_of_literals(ext: ExtIx) -> Vec<[Lit; 2]> {
    let of = |words: &[u64]| {
        let bytes = bytes_of(words).into();
        Some(Lit { ext, bytes })
    };
    pairs(of, 1..3, 7, 9)
}

// ---- the generator ----

/// A small generator of its own, so that every run draws the same.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn shuffle<T>(&mut self, xs: &mut [T]) {
        for i in (1..xs.len()).rev() {
            xs.swap(i, self.below(i + 1));
        }
    }
}
