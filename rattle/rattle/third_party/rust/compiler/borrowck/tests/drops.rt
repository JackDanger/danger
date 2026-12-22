// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

use std::sync::Mutex;

struct Guard<'a>(&'a mut u8);

impl Drop for Guard<'_> {
    fn drop(&mut self) { *self.0 = 0; }
}

fn declared_after() { let mut x = 1; let _g = Guard(&mut x); }
fn bad_declared_before() { let _g; let mut x = 1; _g = Guard(&mut x); }
fn bad_declared_before_return() { let _g; let mut x = 1; _g = Guard(&mut x); return; }

fn moved_away(c: bool) { let mut x = 1; let g = Guard(&mut x); if c { drop(g); x = 2; } }
fn bad_maybe_moved_away(c: bool) { let mut x = 1; let g = Guard(&mut x); if c { drop(g); } x = 2; }

fn bad_outlives_drop<'a>(g: Guard<'a>) -> &'a mut u8 { &mut *g.0 }
fn outlives_derived_drop<'a>(t: (Box<u8>, &'a mut u8)) -> &'a mut u8 { &mut *t.1 }

fn reference_may_dangle(b: Box<u8>) { let _o; let x = 1u8; _o = Some((b, &x)); }
// A `Box` lets its content dangle, unless dropping that uses the loan.
fn boxed_reference_may_dangle() { let _b; let x = 1u8; _b = Box::new(&x); }
fn bad_boxed_guard() { let _b; let m = Mutex::new(0u8); _b = Box::new(m.lock()); }

fn bad_outlives_lock(m: &Mutex<u8>) -> &mut u8 { let mut g = m.lock(); &mut *g }

struct Both<'a, 'b>(&'a u8, &'b u8);
unsafe impl<'b, #[may_dangle] 'a> Drop for Both<'a, 'b> { fn drop(&mut self) {} }
fn lifetime_may_dangle(k: &u8) { let _b; let x = 1u8; _b = Both(&x, k); }
fn bad_other_lifetime(k: &u8) { let _b; let x = 1u8; _b = Both(k, &x); }

// A destructor may read what a binding names, so a mark on that doesn't count.
trait Visit { type Item; }
impl Visit for u8 { type Item = u8; }
impl<'a> Visit for &'a u8 { type Item = &'a u8; }

struct Visited<T, U, V>(T, U, V);
unsafe impl<#[may_dangle] T: Drop, #[may_dangle] U: Drop, V: Visit<Item = T> + Drop> Drop for Visited<T, U, V> { fn drop(&mut self) {} }
fn beside_a_binding() { let _v; let x = 1u8; _v = Visited(1u8, &x, 1u8); }
fn bad_type_in_a_binding() { let _v; let x = 1u8; _v = Visited(&x, 1u8, &1u8); }

struct Lent<'a, V>(&'a u8, V);
unsafe impl<#[may_dangle] 'a, V: Visit<Item = &'a u8> + Drop> Drop for Lent<'a, V> { fn drop(&mut self) {} }
fn bad_lifetime_in_a_binding() { let _v; let x = 1u8; _v = Lent(&x, &1u8); }

struct Passed<S, V>(S, V);
unsafe impl<#[may_dangle] S: Visit + Drop, V: Visit<Item = S::Item> + Drop> Drop for Passed<S, V> { fn drop(&mut self) {} }
fn bad_item_in_a_binding() { let _v; let x = 1u8; _v = Passed(&x, &1u8); }

trait Inherits<T>: Visit<Item = T> {}
impl<'a> Inherits<&'a u8> for &'a u8 {}

struct Hidden<T, V>(T, V);
unsafe impl<#[may_dangle] T: Drop, V: Inherits<T> + Drop> Drop for Hidden<T, V> { fn drop(&mut self) {} }
fn bad_supertraits_binding() { let _v; let x = 1u8; _v = Hidden(&x, &1u8); }

// A field's drop may keep a marked parameter alive, so a bound on one counts too.
struct Live<V>(V);
impl<V: Drop> Drop for Live<V> { fn drop(&mut self) {} }

struct Marked<T, V>(T, Live<V>);
unsafe impl<#[may_dangle] T: Drop, #[may_dangle] V: Visit<Item = T> + Drop> Drop for Marked<T, V> { fn drop(&mut self) {} }
fn bad_marked_subject() { let _v; let x = 1u8; _v = Marked(&x, Live(&1u8)); }

struct Subject<V>(V);
unsafe impl<#[may_dangle] V: Visit + Drop> Drop for Subject<V> { fn drop(&mut self) {} }
fn subject_may_dangle() { let _v; let x = 1u8; _v = Subject(&x); }

// A drop with no body does to a marked parameter only what its fields' drops do.
struct Lender<'a, T, U>(&'a mut T, U);
unsafe impl<#[may_dangle] 'a, #[may_dangle] T, #[may_dangle] U: Drop> Drop for Lender<'a, T, U> { fn drop(&mut self); }
fn only_lent() { let mut x = 1; let mut g = Guard(&mut x); let _l = Lender(&mut g, 1u8); drop(g); x = 2; }
fn spent_iterator() { let mut x = 1; let mut all = vec![Guard(&mut x)]; let _each = all.iter_mut(); drop(all); x = 2; }
fn bad_owned() { let (mut x, mut y) = (1, 1u8); let _l = Lender(&mut y, Guard(&mut x)); x = 2; }
