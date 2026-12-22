// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `RefCell` of a `dyn`.

use crate::intrinsics;
use crate::marker::Owns;
use crate::object::tail::{FromSizedCell, LendCell, RefTail};
use crate::object::{DynDrop, FromSized, MutDyn, RefDyn, Table};
use crate::ops::{DerefUnsized, DerefUnsizedMut};
use super::{BorrowError, BorrowMutError, MAX_READERS, RefCell, UNUSED, WRITING};

/// `&'a RefCell<dyn Trait>`
pub struct RefRefCell<'a, D>(RefTail<'a, D, RefCell<D>>);

impl<D> Copy for RefRefCell<'_, D> {}

impl<'a, 'b: 'a, D> DerefUnsized<'a> for RefRefCell<'b, D> {
    type Ref = Self;

    #[inline]
    fn deref(&'a self) -> Self {
        *self
    }
}

impl<'a, D> LendCell<'a, D> for RefCell<D> {
    type Ref = RefRefCell<'a, D>;

    #[inline]
    fn lend(cell: RefTail<'a, D, Self>) -> RefRefCell<'a, D> {
        RefRefCell(cell)
    }
}

impl<'a, T, D: DynDrop> FromSized<&'a RefCell<T>> for RefRefCell<'a, D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { λ _ _ _. ⊤ };

    #[inline]
    fn from_sized(source: &'a RefCell<T>, table: Table<T, D>) -> RefRefCell<'a, D> {
        RefRefCell(RefTail::new(source, table, <RefCell<D> as FromSizedCell<RefCell<T>>>::tail()))
    }
}

impl<'a, D> RefRefCell<'a, D> {
    #[inline]
    pub fn try_borrow(self) -> Result<CellRefDyn<'a, D>, BorrowError> {
        try_read(self.0)
    }

    #[inline]
    pub fn try_borrow_mut(self) -> Result<CellRefMutDyn<'a, D>, BorrowMutError> {
        try_write(self.0)
    }

    /// It panics while there is a writer.
    pub fn borrow(self) -> CellRefDyn<'a, D>
        panics_only_if { ⊤ }
    {
        try_read(self.0).expect("RefCell already mutably borrowed")
    }

    /// It panics while there is any other borrow.
    pub fn borrow_mut(self) -> CellRefMutDyn<'a, D>
        panics_only_if { ⊤ }
    {
        try_write(self.0).expect("RefCell already borrowed")
    }
}

#[inline]
fn try_read<D>(cell: RefTail<'_, D, RefCell<D>>) -> Result<CellRefDyn<'_, D>, BorrowError> {
    let borrow: *mut u32 = unsafe { intrinsics::retype(cell.data) };
    let readers = unsafe { *borrow };
    if readers >= MAX_READERS {
        return Err(BorrowError);
    }
    unsafe { *borrow = readers + 1 };
    Ok(CellRefDyn { borrow, value: unsafe { cell.value_after::<u32>() } })
}

#[inline]
fn try_write<D>(cell: RefTail<'_, D, RefCell<D>>) -> Result<CellRefMutDyn<'_, D>, BorrowMutError> {
    let borrow: *mut u32 = unsafe { intrinsics::retype(cell.data) };
    if unsafe { *borrow } != UNUSED {
        return Err(BorrowMutError);
    }
    unsafe { *borrow = WRITING };
    Ok(CellRefMutDyn { borrow, value: unsafe { cell.value_after::<u32>() } })
}

// ---- The guards

/// `Ref<'b, dyn Trait>`
pub struct CellRefDyn<'b, D> {
    borrow: *mut u32,
    value: RefDyn<'b, D>,
}

unsafe impl<'b, D> Owns for CellRefDyn<'b, D> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.ref_cell.dyn_reader_definition Self-mir D-name lifetime-b };
}

impl<'a, 'b: 'a, D> DerefUnsized<'a> for CellRefDyn<'b, D> {
    type Ref = RefDyn<'a, D>;

    #[inline]
    fn deref(&'a self) -> RefDyn<'a, D> {
        self.value
    }
}

impl<D> Drop for CellRefDyn<'_, D> {
    #[inline]
    fn drop(&mut self) {
        let borrow = self.borrow;
        unsafe { *borrow = *borrow - 1 };
    }
}

/// `RefMut<'b, dyn Trait>`
pub struct CellRefMutDyn<'b, D> {
    borrow: *mut u32,
    /// It is unique, but it has no destructor.
    value: RefDyn<'b, D>,
}

unsafe impl<'b, D> Owns for CellRefMutDyn<'b, D> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.ref_cell.dyn_writer_definition Self-mir D-name lifetime-b };
}

impl<'a, 'b: 'a, D> DerefUnsized<'a> for CellRefMutDyn<'b, D> {
    type Ref = RefDyn<'a, D>;

    #[inline]
    fn deref(&'a self) -> RefDyn<'a, D> {
        self.value
    }
}

impl<'a, 'b: 'a, D> DerefUnsizedMut<'a> for CellRefMutDyn<'b, D> {
    type Mut = MutDyn<'a, D>;

    #[inline]
    fn deref_mut(&'a mut self) -> MutDyn<'a, D> {
        unsafe { MutDyn::from_ref(self.value) }
    }
}

impl<D> Drop for CellRefMutDyn<'_, D> {
    #[inline]
    fn drop(&mut self) {
        let borrow = self.borrow;
        unsafe { *borrow = intrinsics::wrapping_add(*borrow, 1) };
    }
}
