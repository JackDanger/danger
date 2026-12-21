// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The elaborator's hash maps and sets: [`Map`] and [`Set`] of `antt_text::hashed`, which are
//! `std`'s tables behind a type that exposes no iteration; [`TextMap`] and
//! [`TextSet`] where a text chooses the keys.
//!
//! The fixed hasher (Fx-style multiply–rotate, seeded by nothing), for cost: the elaborator keys
//! hundreds of thousands of small maps per library on term ids, metavariable ids, levels and
//! short names, and SipHash-1-3 with a per-process random seed was 5–6 % of all instructions on
//! a math library and the translated cubical library for a guarantee,
//! resistance to adversarial keys, that a type checker's own ids and the names in a source file
//! do not need. No iteration, for reproducibility: what is walked is walked in the order of its
//! keys. What that closes and what it leaves open is said at the head of that module.

pub(crate) use antt_bytes::bytes::fit;
pub use antt_text::hashed::{Map, Set, TextMap, TextSet};

/// One copy of each text, for long lists that repeat the same names.
#[derive(Default)]
pub(crate) struct Texts(TextMap<std::sync::Arc<str>, std::sync::Arc<str>>);

impl Texts {
    /// Puts the equal text that is kept in the place of `text`. The first of a text is kept.
    pub(crate) fn share(&mut self, text: &mut std::sync::Arc<str>) {
        match self.0.get(&**text) {
            Some(kept) => *text = kept.clone(),
            None => _ = self.0.insert(text.clone(), text.clone()),
        }
    }

    /// The copy of `text` that is kept.
    pub(crate) fn of(&mut self, text: &str) -> std::sync::Arc<str> {
        self.0.get(text).cloned().unwrap_or_else(|| {
            let mut made = text.into();
            self.share(&mut made);
            made
        })
    }
}

/// Makes room for one more entry in `m`; call it just before an `insert` or `entry` into a map
/// that one task can grow with every step it takes. If the allocator refuses the larger table
/// this panics with `antt_terms::store::ResourceLimitExceeded` (`Resource::Memory`) where `insert`
/// would abort the process, and `m` is unchanged. Call it inside a kernel task, which catches
/// the payload as the declaration's refusal; outside one the run ends.
#[inline]
pub fn room_in_map<K: Eq + std::hash::Hash, V>(m: &mut Map<K, V>) {
    if m.try_reserve(1).is_err() {
        refuse_growth(m.capacity().saturating_mul(std::mem::size_of::<(K, V)>()));
    }
}

/// The unwind of [`room_in_map`]: as `antt_terms`'s own tables raise it (`store/table.rs`
/// `refuse_growth`), `held` being the bytes the structure had room for.
#[cold]
pub(crate) fn refuse_growth(held: usize) -> ! {
    std::panic::panic_any(antt_terms::store::ResourceLimitExceeded {
        resource: antt_terms::store::Resource::Memory,
        bytes: held as u64,
        limit: 0,
        steps: 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A growth the allocator refuses unwinds with the memory limit's payload and leaves the map as
    /// it was; after one it grants the insert goes through. The refusal is real: a table of four
    /// entries of 2⁴⁶ bytes each is beyond any x86-64 or 48-bit aarch64 user address space, and no
    /// entry is ever built.
    #[test]
    fn a_refused_growth_is_the_memory_limits_unwind_and_the_map_is_as_it_was() {
        let mut huge: Map<u32, [u8; 1 << 46]> = Map::default();
        let refused = antt_terms::store::catch_resource_limit(|| room_in_map(&mut huge));
        let limit = refused.expect_err("no address space holds four entries of 2^46 bytes");
        assert_eq!(limit.resource, antt_terms::store::Resource::Memory);
        assert_eq!((limit.bytes, limit.limit, limit.steps), (0, 0, 0));
        assert!(huge.is_empty());
        let mut small: Map<u32, u32> = Map::default();
        room_in_map(&mut small);
        small.insert(1, 2);
        assert_eq!(small.len(), 1);
    }
}
