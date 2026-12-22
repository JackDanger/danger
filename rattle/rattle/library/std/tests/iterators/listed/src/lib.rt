// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a search or `collect` gives, as a function of the list. The closures capture variables.

ghost { from Rattle.core.specs.Lemmas.Traits.Listing use place_from };
ghost { from Rattle.core.specs.Traits.Iterator.Drained use kept };
ghost { from RattleLanguage.Options use any };
ghost { from native.Bool use eqb, ltb };
ghost { from std.List use map };

pub fn has(items: Vec<u8>, wanted: u8) -> bool
    ensures { result ≡ any (eqb wanted) items }
{
    items.into_iter().any(|it| wanted == it)
}

pub fn place_of(items: &[u8], wanted: u8) -> Option<usize>
    ensures { result ≡ place_from 0 items.now (eqb wanted) }
{
    items.iter().position(|it| wanted == *it)
}

pub fn are_above(items: &[u8], limit: u8) -> Vec<bool>
    ensures { result ≡ map (ltb limit) items.now }
{
    items.iter().map(|it| limit < *it).collect()
}

pub fn above(items: &[u8], limit: u8) -> Vec<&u8>
    ensures { map (λ it. it.now) result ≡ kept (ltb limit) items.now }
{
    items.iter().filter(|it| limit < **it).collect()
}
