// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits that describe a type and have no code.

/// A value that is copied by copying its bytes.
#[lang = "copy"]
pub trait Copy {}

/// Every type has a size, so this bound asks nothing. Only the dialect may write it.
pub trait Sized {}

/// A value that may move to another thread.
#[lang = "send"]
pub unsafe trait Send {}

/// A value that threads may share through a `&`.
#[lang = "sync"]
pub unsafe trait Sync {}

/// A value that may move after it has been pinned.
#[lang = "unpin"]
pub trait Unpin {}

/// Takes no space, and keeps its owner from being `Unpin`.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PhantomPinned;

impl !Unpin for PhantomPinned {}

/// A reference to a pinned place. `&pin const T` is a `PinRef<&T>`, and `&pin mut [T]` is a
/// `PinRef<&mut [T]>`.
#[lang = "pin_ref"]
#[derive(Clone, Copy, Drop)]
pub struct PinRef<P> {
    /// Only the library can name this. It is public so that clauses and generated proofs see it.
    pub reference: P,
}

/// `&pin mut elements`, where they aren't pinned.
#[lang = "pin_slice"]
#[inline]
pub fn pin_slice<T: Unpin>(reference: &mut [T]) -> &pin mut [T]
    ensures value { result.reference ≡ reference }
{
    PinRef { reference }
}

impl<'a, T: Drop> &'a pin mut T {
    /// The old value is dropped where it lies.
    #[inline]
    pub fn set(&mut self, value: T)
        ensures updates { self.new.old ≡ value }
        ensures keeps { self.new.new ≡ self.old.new }
        ensures drops { T-Drop.dropped self.old.old }
    {
        let place = &pin mut **self;
        *place = value;
    }
}

/// A closure that has no `requires`, so that any call of it is safe. Write it beside an `Fn` bound.
/// As a bound on a function pointer's type, it means the default contract.
///
/// The prover checks this where a proved caller passes a type for the bound, and the type checker
/// doesn't. Nothing checks it of a returned `impl Trait`. A `dyn Fn() + Unconditional` also hides
/// the closure's `ensures`, which a type parameter with these bounds keeps.
#[lang = "unconditional"]
pub trait Unconditional {}

/// Its other bounds' methods may change their thread's account, as by keeping a promise.
///
/// A contract sees each one's triple, like `F-FnOnce-call_once-rule`. If that rule `is_given`, it
/// takes the place of the method's plain contract, which is all that `#[total]` reads.
#[lang = "on_account"]
pub trait OnAccount {}

impl<T> OnAccount for T {}

/// Takes no space, and counts as a `T` for variance, `Send` and `Sync`.
#[lang = "phantom_data"]
pub struct PhantomData<T>;

impl<T> Copy for PhantomData<T> {}

/// Stands for ghost values that a caller's proof picks, so that a type can depend on a number that is known
/// only at run time.
///
/// Implement a trait for it that has ghost members and no methods. Where a call passes it for that bound, the
/// caller's `Invariants.antt` gives the members, in place of the impl's.
#[derive(Clone, Copy)]
pub struct Brand;

/// What a contract sees of a type that recurs through more than a `Box`. An impl has a ghost member `Value`,
/// and one for each variant, which gives the value of its fields.
#[lang = "model"]
pub trait Model {}

/// What a type means, where that isn't just its fields.
///
/// Its crate proves by hand each function that reaches a field.
#[lang = "owns"]
pub unsafe trait Owns {
    /// What a contract sees, and how that is read off the value's model.
    ghost Value: { Type 0 };
    ghost decode: { specs.Ends → specs.Model → Value };

    /// What an owner, a `&` and a pinned place hold.
    ghost definition: { specs.Definition };
}
