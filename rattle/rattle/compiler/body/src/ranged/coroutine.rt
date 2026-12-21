// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a coroutine whose handles are known to be its function's own.

ghost { from Rattle.body.specs.Internal.Readers use AwaitsIn, CanCancel, CanRead };
ghost {
  from Rattle.body.specs.Ranges use CanStart, HasFrame, HasType, HasVariable, IsInRange, SlotIn
};
ghost { from Rattle.body.specs.Typing use IsScoped };
ghost { from Rattle.types.specs.Checks.Kinds use World };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::ranged::test;
use crate::{Await, Body, Coroutine, Ranged, Variable};
use types::Ty;

#[derive(Clone, Copy)]
pub struct RangedCoroutine<'a> {
    coroutine: &'a Coroutine,
    ghost is_in_range: { IsInRange coroutine.now.function },
    ghost has_frame: { HasFrame coroutine.now },
}

impl<'a> RangedCoroutine<'a> {
    /// `None` if `Ranged::new` refuses its function, or the frame names what the function lacks.
    pub fn new(coroutine: &'a Coroutine) -> Option<Self>
        ensures starts {
            IfSome result λ it. (it.coroutine.now ≡ coroutine.now) × CanStart coroutine.now.function
        }
        ensures scoped {
            IfSome result λ _. (world : World) → IsScoped world coroutine.now.function
        }
        ensures exactly {
            (world : World)
            → IsSome result ↔ (CanRead coroutine.now.function world × HasFrame coroutine.now)
        }
    {
        let ranged = Ranged::new(coroutine.function())?;
        Self::over(ranged, coroutine)
    }

    /// The same, where its function has been tested.
    pub fn over(_ranged: Ranged<'a>, coroutine: &'a Coroutine) -> Option<Self>
        requires { _ranged.function.now ≡ coroutine.now.function }
        ensures value { IfSome result λ it. it.coroutine.now ≡ coroutine.now }
        ensures exactly { IsSome result ↔ HasFrame coroutine.now }
    {
        if test::has_frame(coroutine) {
            Some(RangedCoroutine { coroutine })
        } else {
            None
        }
    }

    #[inline]
    pub fn coroutine(self) -> &'a Coroutine
        ensures { result.now ≡ self.coroutine.now }
    {
        self.coroutine
    }

    #[inline]
    pub fn function(self) -> Ranged<'a>
        ensures { result.function.now ≡ self.coroutine.now.function }
    {
        Ranged {
            function: self.coroutine.function(),
        }
    }

    pub fn frame(self) -> Ty
        ensures value { result ≡ self.coroutine.now.frame }
        ensures has { HasType self.coroutine.now.function result }
    {
        self.coroutine.frame()
    }

    pub fn poll(self) -> Ty
        ensures value { result ≡ self.coroutine.now.poll }
        ensures has { HasType self.coroutine.now.function result }
    {
        self.coroutine.poll()
    }

    pub fn shared(self) -> &'a [(Ty, Vec<Variable>)]
        ensures value { result.now ≡ self.coroutine.now.shared }
        ensures each {
            All (λ slot. SlotIn self.coroutine.now.function slot.0 slot.1) result.now
        }
    {
        self.coroutine.shared()
    }

    pub fn fields(self) -> &'a [Variable]
        ensures value { result.now ≡ self.coroutine.now.fields }
        ensures each { All (HasVariable self.coroutine.now.function) result.now }
        ensures parameters { self.coroutine.now.function.parameter_count ≤ length result.now }
    {
        self.coroutine.fields()
    }

    pub fn awaits(self) -> &'a [(Await, Body)]
        ensures value { result.now ≡ self.coroutine.now.awaits }
        ensures each { AwaitsIn self.coroutine.now.function result.now }
        ensures walks {
            CanStart self.coroutine.now.function
            → All (CanCancel self.coroutine.now.function) result.now
        }
        ensures few { length result.now ≤ 4294967295 }
    {
        self.coroutine.awaits()
    }
}
