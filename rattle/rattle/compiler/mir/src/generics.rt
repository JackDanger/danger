// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads an item's terms.

ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Meaning use term_of };
ghost { from RattleLanguage.Syntax use const_term };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::item::Generics;
use crate::list::List;
use crate::ty::{Term, TermIndex};

/// The number that a term is written as.
pub fn constant_of(generics: &Generics<'_>, term: TermIndex) -> Option<u64>
    ensures {
        let own = generics_of generics.now in
        IfSome result λ n.
          (own.parameter_count ≤ term)
          × (get_elem__ own.terms (term - own.parameter_count) ≡ some (const_term n))
    }
{
    if term < generics.parameter_count {
        return None;
    }
    constant_at(generics.terms.clone(), term - generics.parameter_count)
}

fn constant_at<'a>(mut terms: List<'a, Term<'a>>, mut position: u32) -> Option<u64>
    ensures {
        IfSome result λ n. get_elem__ (map term_of terms) position ≡ some (const_term n)
    }
{
    while let Some(term) = terms.next() {
        if position == 0 {
            return match term {
                Term::Const(n) => Some(n),
                _ => None,
            };
        }
        position -= 1;
    }
    None
}
