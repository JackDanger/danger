// Modified by Anthropic, 2026-12-14

//! Building a collection from items.

use crate::iter::until::{UntilError, UntilNone};

/// An impl needs only `from_iter`. A generic method's contract can't say what its iterator yields, so an
/// impl that gives `collect` a contract also takes items one at a time.
#[default_in_dyn]
pub trait FromIterator<A> {
    ghost start_gives: { Option Self → Type 0 } = { λ _. ⊤ };
    ghost collect_one_gives: { Self → A → Bool → (after : Self) → Type 0 } = { λ _ _ _ _. ⊤ };

    fn from_iter<I>(items: I) -> Self
    where
        I: IntoIterator<Item = A> + Drop,
        I::IntoIter: Drop;

    /// If this gives a collection, `collect` adds to it, and doesn't call `from_iter`.
    fn start_collecting() -> Option<Self>
        ensures { start_gives result }
    {
        None
    }

    /// With the first item, `_more` is the least that the iterator's hint then gives. With the others it is 0.
    /// Returns whether it wants more.
    #[partial]
    fn collect_one(collected: &mut Self, item: A, _more: usize) -> bool
        ensures { collect_one_gives collected.old item result collected.new }
    {
        abort()
    }
}

/// A function that may be total can't itself call an unmarked generic method.
#[partial]
#[inline]
pub(super) fn collect_whole<A, I: Iterator<Item = A> + Drop, B: FromIterator<A>>(items: I) -> B {
    B::from_iter(items)
}

#[default_in_dyn]
pub trait Extend<A: Drop> {
    ghost extend_gives: { Self → (after : Self) → Type 0 } = { λ _ _. ⊤ };
    ghost extend_one_gives: { Self → A → (after : Self) → Type 0 } = { λ _ _ _. ⊤ };

    /// Its contract can say only what holds for any items.
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = A> + Drop,
        I::IntoIter: Drop,
        ensures { extend_gives self.old self.new };

    #[partial]
    fn extend_one(collection: &mut Self, item: A)
        ensures { extend_one_gives collection.old item collection.new }
    {
        collection.extend(Some(item));
    }

    /// A hint that this many items follow.
    fn make_room(collection: &mut Self, _more: usize)
        ensures { collection.new ≡ collection.old }
    {}
}

/// It stops at the first `None`.
impl<A: Drop, C: FromIterator<A> + Drop> FromIterator<Option<A>> for Option<C> {
    ghost start_gives = { specs.iter.StartsAs (λ (it : C). Some it) C-FromIterator.start_gives };
    ghost collect_one_gives = { specs.iter.AddsSome C-FromIterator.collect_one_gives };

    #[partial]
    fn from_iter<I>(items: I) -> Option<C>
    where
        I: IntoIterator<Item = Option<A>> + Drop,
        I::IntoIter: Drop,
    {
        let mut values = UntilNone::new(items.into_iter());
        let collected: C = values.by_ref().collect();
        values.finish(collected)
    }

    fn start_collecting() -> Option<Option<C>>
        total_if { C-FromIterator.start_collecting-total_if this-call }
        panics_only_if { C-FromIterator.start_collecting-allows this-call panic }
    {
        match C::start_collecting() {
            Some(start) => return Some(Some(start)),
            None => return None,
        }
    }

    #[inline]
    fn collect_one(collected: &mut Option<C>, item: Option<A>, _more: usize) -> bool
        total_if {
            ((c : _) (x : _) (n : _) → C-FromIterator.collect_one-total_if this-call c x n)
            × ((x : _) → A-Drop.drop-total_if this-call x)
            × ((x : _) → C-Drop.drop-total_if this-call x)
        }
        panics_only_if {
            ((c : _) × (x : _) × (n : _) × C-FromIterator.collect_one-allows this-call c x n panic)
            ⊎ ((x : _) × A-Drop.drop-allows this-call x panic)
            ⊎ ((x : _) × C-Drop.drop-allows this-call x panic)
        }
    {
        let Some(value) = item else {
            *collected = None;
            return false;
        };
        match collected {
            Some(values) => return C::collect_one(values, value, 0),
            None => return false,
        }
    }
}

/// It stops at the first error.
impl<A: Drop, E: Drop, C: FromIterator<A> + Drop> FromIterator<Result<A, E>> for Result<C, E> {
    ghost start_gives = { specs.iter.StartsAs (λ (it : C). Ok it) C-FromIterator.start_gives };
    ghost collect_one_gives = { specs.iter.AddsOk C-FromIterator.collect_one_gives };

    #[partial]
    fn from_iter<I>(items: I) -> Result<C, E>
    where
        I: IntoIterator<Item = Result<A, E>> + Drop,
        I::IntoIter: Drop,
    {
        let mut values = UntilError::new(items.into_iter());
        let collected: C = values.by_ref().collect();
        values.finish(collected)
    }

    fn start_collecting() -> Option<Result<C, E>>
        total_if { C-FromIterator.start_collecting-total_if this-call }
        panics_only_if { C-FromIterator.start_collecting-allows this-call panic }
    {
        match C::start_collecting() {
            Some(start) => return Some(Ok(start)),
            None => return None,
        }
    }

    #[inline]
    fn collect_one(collected: &mut Result<C, E>, item: Result<A, E>, _more: usize) -> bool
        total_if {
            ((c : _) (x : _) (n : _) → C-FromIterator.collect_one-total_if this-call c x n)
            × ((x : _) → A-Drop.drop-total_if this-call x)
            × ((x : _) → E-Drop.drop-total_if this-call x)
            × ((x : _) → C-Drop.drop-total_if this-call x)
        }
        panics_only_if {
            ((c : _) × (x : _) × (n : _) × C-FromIterator.collect_one-allows this-call c x n panic)
            ⊎ ((x : _) × A-Drop.drop-allows this-call x panic)
            ⊎ ((x : _) × E-Drop.drop-allows this-call x panic)
            ⊎ ((x : _) × C-Drop.drop-allows this-call x panic)
        }
    {
        match item {
            Ok(value) => match collected {
                Ok(values) => return C::collect_one(values, value, 0),
                Err(_) => return false,
            },
            Err(error) => {
                *collected = Err(error);
                return false;
            }
        }
    }
}

impl FromIterator<()> for () {
    ghost start_gives = { λ it. it ≡ Some tt };
    ghost collect_one_gives = { λ _ _ wants_more _. wants_more ≡ true };

    #[partial]
    fn from_iter<I>(items: I)
    where
        I: IntoIterator<Item = ()> + Drop,
        I::IntoIter: Drop,
    {
        for () in items {}
    }

    fn start_collecting() -> Option<()> {
        Some(())
    }

    fn collect_one(_collected: &mut (), _item: (), _more: usize) -> bool {
        true
    }
}

impl Extend<()> for () {
    #[partial]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = ()> + Drop,
        I::IntoIter: Drop,
    {
        for () in items {}
    }

    fn extend_one(_collection: &mut (), _item: ()) {}

    fn make_room(_collection: &mut (), _more: usize) {}
}

/// Each collection gets its half of every pair.
impl<A: Drop, B: Drop, L: Extend<A>, R: Extend<B>> Extend<(A, B)> for (L, R) {
    ghost extend_one_gives = { specs.accumulate.ExtendsBoth L-Extend.extend_one_gives R-Extend.extend_one_gives };

    #[partial]
    fn extend<I>(&mut self, items: I)
    where
        I: IntoIterator<Item = (A, B)> + Drop,
        I::IntoIter: Drop,
    {
        for pair in items {
            Self::extend_one(self, pair);
        }
    }

    #[inline]
    fn extend_one(collection: &mut (L, R), item: (A, B))
        total_if {
            ((c : _) (x : _) → L-Extend.extend_one-total_if this-call c x)
            × ((c : _) (x : _) → R-Extend.extend_one-total_if this-call c x)
        }
        panics_only_if {
            ((c : _) × (x : _) × L-Extend.extend_one-allows this-call c x panic)
            ⊎ ((c : _) × (x : _) × R-Extend.extend_one-allows this-call c x panic)
        }
    {
        let (left, right) = item;
        L::extend_one(&mut collection.0, left);
        R::extend_one(&mut collection.1, right);
    }

    #[inline]
    fn make_room(collection: &mut (L, R), more: usize)
        total_if {
            ((c : _) (n : _) → L-Extend.make_room-total_if this-call c n)
            × ((c : _) (n : _) → R-Extend.make_room-total_if this-call c n)
        }
        panics_only_if {
            ((c : _) × (n : _) × L-Extend.make_room-allows this-call c n panic)
            ⊎ ((c : _) × (n : _) × R-Extend.make_room-allows this-call c n panic)
        }
    {
        L::make_room(&mut collection.0, more);
        R::make_room(&mut collection.1, more);
    }
}

impl<A: Drop, B: Drop, L: Default + Extend<A>, R: Default + Extend<B>> FromIterator<(A, B)> for (
    L,
    R,
) {
    ghost start_gives = { specs.accumulate.StartsBoth L-Default.is_default R-Default.is_default };
    ghost collect_one_gives = {
        specs.accumulate.AlwaysTakes (specs.accumulate.ExtendsBoth L-Extend.extend_one_gives R-Extend.extend_one_gives)
    };

    #[partial]
    fn from_iter<I>(items: I) -> (L, R)
    where
        I: IntoIterator<Item = (A, B)> + Drop,
        I::IntoIter: Drop,
    {
        let mut collected = (L::default(), R::default());
        collected.extend(items);
        collected
    }

    fn start_collecting() -> Option<(L, R)>
        total_if {
            L-Default.default-total_if this-call
            × R-Default.default-total_if this-call
        }
        panics_only_if {
            L-Default.default-allows this-call panic
            ⊎ R-Default.default-allows this-call panic
        }
    {
        Some((L::default(), R::default()))
    }

    #[inline]
    fn collect_one(collected: &mut (L, R), item: (A, B), more: usize) -> bool
        total_if {
            ((c : _) (n : _) → L-Extend.make_room-total_if this-call c n)
            × ((c : _) (n : _) → R-Extend.make_room-total_if this-call c n)
            × ((c : _) (x : _) → L-Extend.extend_one-total_if this-call c x)
            × ((c : _) (x : _) → R-Extend.extend_one-total_if this-call c x)
        }
        panics_only_if {
            ((c : _) × (n : _) × L-Extend.make_room-allows this-call c n panic)
            ⊎ ((c : _) × (n : _) × R-Extend.make_room-allows this-call c n panic)
            ⊎ ((c : _) × (x : _) × L-Extend.extend_one-allows this-call c x panic)
            ⊎ ((c : _) × (x : _) × R-Extend.extend_one-allows this-call c x panic)
        }
    {
        if more != 0 {
            Extend::<(A, B)>::make_room(collected, more.saturating_add(1));
        }
        Extend::extend_one(collected, item);
        true
    }
}

#[inline]
#[partial]
pub(crate) fn partition<A: Drop, I, B, P>(mut items: I, mut predicate: P) -> (B, B)
where
    I: Iterator<Item = A> + Drop,
    B: Default + Extend<A>,
    P: FnMut(&A) -> bool + Unconditional + Drop,
    ensures {
        specs.accumulate.Partitions (specs.iter.AtRef P-FnMut.post) B-Extend.extend_one_gives
            I-Iterator.next_gives B-Default.is_default items predicate result
    }
    panics_only_if {
        B-Default.default-allows this-call panic
        ⊎ ((c : _) × (x : _) × B-Extend.extend_one-allows this-call c x panic)
        ⊎ ((f : _) × (x : _) × P-FnMut.call_mut-allows this-call f x panic)
        ⊎ ((x : _) × I-Iterator.next-allows this-call x panic)
        ⊎ ((x : _) × I-Drop.drop-allows this-call x panic)
        ⊎ ((x : _) × P-Drop.drop-allows this-call x panic)
    }
{
    let (mut chosen, mut others) = (B::default(), B::default());
    while let Some(item) = items.next() {
        if predicate(&item) {
            B::extend_one(&mut chosen, item);
        } else {
            B::extend_one(&mut others, item);
        }
    }
    (chosen, others)
}
