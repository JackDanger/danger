// Modified by Anthropic, 2026-12-14

//! What a walk has made of the parts that it has left.

ghost { from Rattle.std_lemmas.specs.Maps use get };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.Bool use eqb as nat_eq };

use crate::Ty;
use limits::UNREMEMBERED_NODES;
use std::collections::HashMap;
use std::marker::Model;

/// Lets a walk that rebuilds a type do a shared part once. A short walk stores nothing.
#[derive(Drop)]
pub struct Copies {
    met: u32,
    /// By the index of the part.
    made: HashMap<u64, Ty>,
    end: u64,
    ghost invariant: {
        (part : ℕ) (copy : _) → get nat_eq made part ≡ Some copy → copy.index < end
    },
}

/// More than the index of any copy.
impl Model for Copies {
    ghost Value = { ℕ };

    ghost Copies = {
        λ met made end. end
    };
}

impl Copies {
    #[inline]
    pub fn new() -> Self
        ensures { result ≡ 0 }
    {
        Copies {
            met: 0,
            made: HashMap::new(),
            end: 0,
        }
    }

    #[inline]
    pub fn find(&self, part: Ty) -> Option<Ty>
        ensures { IfSome result λ copy. copy.index < self.now }
    {
        if self.met < UNREMEMBERED_NODES {
            return None;
        }
        Some(*self.made.get(&u64::from(part.index()))?)
    }

    #[inline]
    pub fn note(&mut self, part: Ty, copy: Ty)
        ensures { self.new ≤ max self.old (copy.index + 1) }
    {
        if self.met < UNREMEMBERED_NODES {
            self.met += 1;
        } else {
            self.remember(part, copy);
        }
    }

    #[cold]
    #[inline(never)]
    fn remember(&mut self, part: Ty, copy: Ty)
        ensures { self.new ≡ max self.old (copy.index + 1) }
    {
        self.end = self.end.max(u64::from(copy.index()) + 1);
        self.made.insert(u64::from(part.index()), copy);
    }
}
