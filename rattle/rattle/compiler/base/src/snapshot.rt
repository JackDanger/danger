// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.base.specs.Snapshot use Snapshot as Seen };
ghost { from Rattle.base.specs.Snapshot.Owning use owns_nothing };

use std::marker::{Owns, PhantomData};

/// Lets a proof speak of a value as it once was. It holds nothing at run time.
pub struct Snapshot<T> {
    marker: PhantomData<T>,
}

unsafe impl<level l, T> Owns for Snapshot<T> logic l {
    ghost Value = { Seen T };
    ghost decode = { λ ends model. record { value = T-decode ends model } };
    ghost definition = { owns_nothing {l} };
}

unsafe impl<T> Send for Snapshot<T> {}

unsafe impl<T> Sync for Snapshot<T> {}

impl<T> Drop for Snapshot<T> {
    fn drop(&mut self);
}

impl<T> Snapshot<T> {
    #[inline]
    pub fn of(value: &T) -> Snapshot<T>
        ensures { result.value ≡ value.now }
    {
        Snapshot {
            marker: PhantomData,
        }
    }
}
