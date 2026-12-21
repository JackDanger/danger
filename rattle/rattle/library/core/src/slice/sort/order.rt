// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The ways to say how items compare.

use crate::cell::Seen;
use crate::cmp::Ordering;
use crate::lang::rust::LooseOrd;
use crate::marker::PhantomData;

pub trait Order<level l, T> logic l {
    /// Its answers will agree with this order, if that is total.
    ghost goes_by: { Self → (T → T → specs.cmp.Ordering) → Type l };
    /// The items that it can be asked about.
    ghost serving: { specs.sorting.Serving {l} Self T } = { specs.sorting.any_items };

    fn is_less(&mut self, left: &T, right: &T) -> bool
        requires { specs.sorting.Serves serving self.old [ left.now, right.now ] }
        ensures { specs.sorting.Under goes_by self λ cmp. specs.sorting.Answers cmp left.now right.now result }
        ensures stays { specs.sorting.Stays serving self };
}

#[derive(Drop)]
pub struct ByOrd;

impl<level l, T: Ord> Order<l, T> for ByOrd {
    ghost goes_by = { λ _ cmp. Lift {0, l} ((x y : T) → T-Ord.cmp x y ≡ cmp x y) };

    #[inline]
    fn is_less(&mut self, left: &T, right: &T) -> bool {
        left < right
    }
}

/// By an order that has no laws, so a sort promises only a permutation.
#[derive(Drop)]
pub struct ByLooseOrd;

impl<level l, T: LooseOrd> Order<l, T> for ByLooseOrd {
    ghost goes_by = { λ _ _. Lift {0, l} ⊥ };

    #[inline]
    fn is_less(&mut self, left: &T, right: &T) -> bool {
        T::lt(left, right)
    }
}

/// What a slice held when a sort began, for contracts.
type Items<'a, T> = Seen<&'a mut [T]>;

pub struct By<'a, T, F>(pub F, pub Items<'a, T>);

impl<'a, T, F: Drop> Drop for By<'a, T, F> {
    fn drop(&mut self);
}

impl<'a, T, F: FnMut(&T, &T) -> Ordering> Order<T> for By<'a, T, F> {
    ghost goes_by = { λ it. specs.sort.GoesBy F-FnMut.post it.field-0 };
    ghost serving = {
        record {
          is_ready = λ it. specs.sorting.TakesPairs F-FnMut.pre F-FnMut.post it.field-0 it.field-1.1.old;
          items = λ it. Some it.field-1.1.old;
        }
    };

    #[inline]
    fn is_less(&mut self, left: &T, right: &T) -> bool {
        (self.0)(left, right).is_lt()
    }
}

pub struct ByKey<'a, T, F, K>(pub F, pub Items<'a, T>, pub PhantomData<K>);

impl<'a, T, F: Drop, K> Drop for ByKey<'a, T, F, K> {
    fn drop(&mut self);
}

impl<'a, T, K: Ord + Drop, F: FnMut(&T) -> K> Order<T> for ByKey<'a, T, F, K> {
    ghost goes_by = {
        λ it cmp. (part : T → K)
          × specs.search.Computes F-FnMut.post it.field-0 part
          × ((x y : T) → K-Ord.cmp (part x) (part y) ≡ cmp x y)
    };
    ghost serving = {
        record {
          is_ready = λ it. specs.sorting.TakesEach F-FnMut.pre F-FnMut.post it.field-0 it.field-1.1.old;
          items = λ it. Some it.field-1.1.old;
        }
    };

    #[inline]
    fn is_less(&mut self, left: &T, right: &T) -> bool {
        let (left, right) = ((self.0)(left), (self.0)(right));
        K::lt(&left, &right)
    }
}
