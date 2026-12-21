// Modified by Anthropic, 2026-12-14

//! A bump arena in one block, which it is given or takes from another allocator.

#![total]

mod given;
pub mod local;

pub use given::NoParent;

use core::alloc::{AllocError, Allocator, write_zeros};
use core::cell::UnsafeCell;
use core::marker::{Owns, PhantomData};
use core::operations::{addr, atomic_load, compare_exchange, copy_nonoverlapping, store, with_addr};
use core::ops::Deref;

/// Allocate through `&*arena`.
pub struct Arena<P: Allocator> {
    cursor: Cursor,
    size: usize,
    parent: P,
}

unsafe impl<P: Allocator> Owns for Arena<P> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.arena_definition Self-mir P-Allocator.heap P-Allocator.Extra P-name };
}

unsafe impl<P: Allocator + Send> Send for Arena<P> {}

impl<P: Allocator + Drop> Arena<P> {
    pub fn new_in(size: usize, parent: P) -> Result<Arena<P>, AllocError> {
        let start = parent.allocate(size, 1)?;
        let top = unsafe { with_addr(start, addr(start) + size) };
        Ok(Arena { cursor: Cursor { start, top: UnsafeCell::new(top), ledger: PhantomData }, size, parent })
    }
}

impl<P: Allocator> Arena<P> {
    /// Takes every block back, freed or not.
    pub fn reset(&mut self) {
        let Cursor { start, top: _, ledger: PhantomData } = self.cursor;
        unsafe { store(&raw mut self.cursor.top as *mut *mut u8, with_addr(start, addr(start) + self.size)) }
    }
}

impl<P: Allocator + Drop> Drop for Arena<P> {
    fn drop(&mut self) {
        let Cursor { start, top: _, ledger: PhantomData } = self.cursor;
        unsafe { self.parent.deallocate(start, self.size, 1) }
    }
}

impl<P: Allocator> Deref for Arena<P> {
    type Target = Bump;

    fn deref(&self) -> &Bump {
        unsafe { &*(&raw const self.cursor as *const Bump) }
    }
}

/// An arena's cursor, seen as an allocator. It is only ever borrowed.
pub struct Bump(UnsafeCell<Cursor>, Ledger);

/// Blocks are cut from the top of the bytes from `start` to `top`.
#[derive(Drop)]
struct Cursor {
    start: *mut u8,
    top: UnsafeCell<*mut u8>,
    ledger: PhantomData<Ledger>,
}

/// It takes no room. Proofs keep the record of live blocks behind this type, which no other crate can name.
/// It names `Bump`, since an arena is `Sync` only because that is.
struct Ledger(PhantomData<Bump>);

unsafe impl Owns for Ledger {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.ledger_definition };
}

unsafe impl Owns for Bump {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.bump_definition };
}

unsafe impl Sync for Bump {}
unsafe impl Sync for Cursor {}

unsafe impl Allocator for &Bump {
    ghost heap = { λ model. model };
    ghost Extra = { specs.Nothing };

    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError>
        spec { λ run. limited_to (λ _ _ _ _. no_effects) this-clauses run }
    {
        if size == 0 {
            return Ok(unsafe { with_addr(0 as *const u8, align) });
        }
        let cursor = *self as *const Bump as *const Cursor;
        unsafe {
            let start = (*cursor).start;
            let top = &raw const (*cursor).top as *mut *mut u8;
            let mut old = atomic_load(top);
            loop {
                if addr(old) < size {
                    return Err(AllocError);
                }
                let latest = addr(old) - size;
                let address = latest - (latest & (align - 1));
                if address < addr(start) {
                    return Err(AllocError);
                }
                let block = with_addr(start, address);
                let found = compare_exchange(top, old, block);
                if addr(found) == addr(old) {
                    return Ok(block);
                }
                old = found;
            }
        }
    }

    unsafe fn deallocate(&self, _block: *mut u8, _size: usize, _align: usize)
        spec { λ run. limited_to (λ _ _ _ _ _. no_effects) this-clauses run }
    {
    }

    fn allocate_zeroed(&self, size: usize, align: usize) -> Result<*mut u8, AllocError>
        spec { λ run. limited_to (λ _ _ _ _. no_effects) this-clauses run }
    {
        let answer = self.allocate(size, align);
        if let Ok(block) = answer {
            unsafe { write_zeros(block, size) };
        }
        answer
    }

    /// As the default does, but an inherited method has no limit.
    unsafe fn reallocate(&self, block: *mut u8, size: usize, new_size: usize, align: usize) -> Result<*mut u8, AllocError>
        spec { λ run. limited_to (λ _ _ _ _ _ _. no_effects) this-clauses run }
    {
        match self.allocate(new_size, align) {
            Ok(new) => {
                let kept = if size < new_size { size } else { new_size };
                unsafe { copy_nonoverlapping(new, block, kept) };
                Ok(new)
            }
            Err(_) => Err(AllocError),
        }
    }
}
