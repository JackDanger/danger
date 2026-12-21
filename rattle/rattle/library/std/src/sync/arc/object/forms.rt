// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The public pointers to a `dyn`, for `Arc` and `Rc`. Each wraps its module's `Owner` or `MaybeObserver`.

macro_rules! counted_pointers {
    ($strong:ident, $weak:ident $(, $cell:ident)*) => {
        impl<D $(, $cell)*> $strong<D $(, $cell)*> {
            pub fn downgrade(this: &Self) -> $weak<D $(, $cell)*> {
                $weak(this.0.downgrade())
            }

            pub fn strong_count(this: &Self) -> usize {
                this.0.strong_count()
            }

            pub fn weak_count(this: &Self) -> usize {
                this.0.weak_count()
            }

            pub fn ptr_eq(this: &Self, other: &Self) -> bool {
                this.0.ptr_eq(&other.0)
            }
        }

        impl<D $(, $cell)*> Clone for $strong<D $(, $cell)*> {
            ghost is_clone = { specs.clone.Equal };
            ghost exact = { specs.clone.always };

            #[inline]
            fn clone(&self) -> Self {
                $strong(self.0.clone())
            }
        }

        impl<D: DynDrop $(, $cell)*> Drop for $strong<D $(, $cell)*> {
            #[inline]
            fn drop(&mut self)
                total_if { (D-is_total ≡ true) × ((value : _) → D-Drop.drop-total_if this-call value) }
                panics_only_if { (value : _) × D-Drop.drop-allows this-call value panic };
        }

        impl<D $(, $cell)*> $weak<D $(, $cell)*> {
            pub const fn new() -> Self {
                $weak(MaybeObserver::none())
            }

            /// A new owner, unless the last has gone.
            #[partial]
            #[never_panics]
            pub fn upgrade(&self) -> Option<$strong<D $(, $cell)*>> {
                Some($strong(self.0.upgrade()?))
            }

            pub fn strong_count(&self) -> usize {
                self.0.strong_count()
            }

            /// It is 0 once the last owner has gone.
            pub fn weak_count(&self) -> usize {
                self.0.weak_count()
            }

            pub fn ptr_eq(&self, other: &Self) -> bool {
                self.0.ptr_eq(&other.0)
            }
        }

        impl<D $(, $cell)*> Clone for $weak<D $(, $cell)*> {
            fn clone(&self) -> Self {
                $weak(self.0.clone())
            }
        }

        impl<D $(, $cell)*> Drop for $weak<D $(, $cell)*> {
            fn drop(&mut self);
        }

        impl<D $(, $cell)*> Debug for $weak<D $(, $cell)*> {
            fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
                f.write_str("(Weak)")
            }
        }
    };
}

macro_rules! pointers_to_dyns {
    ($sized:ident, $plain:ident, $tail:ident) => {
        /// The pointer to a `dyn`.
        pub struct $plain<D>(Owner<D, (), D>);

        pub struct WeakDyn<D>(MaybeObserver<D, (), D>);

        counted_pointers!($plain, WeakDyn);

        impl<T, D: DynDrop> FromSized<$sized<T>> for $plain<D> {
            type Value = T;
            type Bounds = D;

            ghost coerces = { specs.object.Hides };

            #[inline]
            fn from_sized(source: $sized<T>, table: Table<T, D>) -> Self {
                $plain(Owner::new(source, table, Tail::plain()))
            }
        }

        impl<T, D: DynDrop> FromSized<Weak<T>> for WeakDyn<D> {
            type Value = T;
            type Bounds = D;

            ghost coerces = { λ _ _ _. ⊤ };

            fn from_sized(source: Weak<T>, table: Table<T, D>) -> Self {
                match source.into_observer() {
                    Some(observer) => WeakDyn(MaybeObserver::new(observer, table, Tail::plain())),
                    None => WeakDyn(MaybeObserver(None)),
                }
            }
        }

        impl<D> $plain<D> {
            #[inline]
            pub fn as_ref(&self) -> RefDyn<'_, D>
                ensures { result.now ≡ self.now }
            {
                self.0.as_ref()
            }

            /// The value, to write to, if it has no other owner and no weak pointer.
            pub fn get_mut(this: &mut Self) -> Option<MutDyn<'_, D>>
                ensures {
                    elim result [
                        | Some value ↦ (value.old ≡ this.old) × (this.new ≡ value.new)
                        | None ↦ this.new ≡ this.old
                    ]
                }
            {
                this.0.get_mut()
            }
        }

        impl<'a, D> DerefUnsized<'a> for $plain<D> {
            type Ref = RefDyn<'a, D>;

            ghost lends = { λ object lent. lent.now ≡ object };

            #[inline]
            fn deref(&'a self) -> RefDyn<'a, D> {
                self.0.as_ref()
            }
        }

        /// The pointer to a cell of a `dyn`. The counts, the cell and the value share one block.
        pub struct $tail<D, C, O>(Owner<D, C, O>);

        pub struct WeakTail<D, C, O>(MaybeObserver<D, C, O>);

        counted_pointers!($tail, WeakTail, C, O);

        impl<U, D: DynDrop, C: FromSizedCell<U, Bounds = D, Outer = O>, O> FromSized<$sized<U>> for $tail<D, C, O> {
            type Value = C::Value;
            type Bounds = D;

            ghost coerces = { λ _ _ _. ⊤ };

            #[inline]
            fn from_sized(source: $sized<U>, table: Table<C::Value, D>) -> Self {
                $tail(Owner::new(source, table, C::tail()))
            }
        }

        impl<U, D: DynDrop, C: FromSizedCell<U, Bounds = D, Outer = O>, O> FromSized<Weak<U>> for WeakTail<D, C, O> {
            type Value = C::Value;
            type Bounds = D;

            ghost coerces = { λ _ _ _. ⊤ };

            fn from_sized(source: Weak<U>, table: Table<C::Value, D>) -> Self {
                match source.into_observer() {
                    Some(observer) => WeakTail(MaybeObserver::new(observer, table, C::tail())),
                    None => WeakTail(MaybeObserver(None)),
                }
            }
        }

        impl<'a, D, C: LendCell<'a, D>, O> DerefUnsized<'a> for $tail<D, C, O> {
            type Ref = C::Ref;

            #[inline]
            fn deref(&'a self) -> C::Ref {
                C::lend(self.0.cell())
            }
        }
    };
}

/// For the module that can make an `Owner`, and has no proofs.
macro_rules! from_boxed_dyn {
    ($plain:ident) => {
        impl<D: DynDrop> From<BoxDyn<D>> for $plain<D> {
            fn from(boxed: BoxDyn<D>) -> Self {
                unsafe {
                    let (value, table) = object::into_parts(boxed);
                    let (size, align) = (tail::size_from::<(), D>(table), intrinsics::align_from(table));
                    let (offset, word) = (value_offset!(align), size_of::<usize>());

                    let block = allocate_bytes(round_up!(offset + size, word), round_up!(align, word));
                    block.cast::<[usize; 2]>().write([1, 1]);
                    block.add(offset).copy_from_nonoverlapping(value.as_ptr(), size);
                    object::free(value, table);
                    $plain(Owner { inner: intrinsics::retype(block), table })
                }
            }
        }
    };
}

pub(crate) use {counted_pointers, from_boxed_dyn, pointers_to_dyns};
