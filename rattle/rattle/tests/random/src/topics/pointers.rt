// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unsafe code whose behavior is defined, and safe code that tries to do the same.
//!
//! Each step leaves every element and field initialized, so any step can follow any other.

pub const RULES: &str = "
part:
    pub use std::{cell::UnsafeCell, mem::{self, align_of, size_of}, ptr::{self, NonNull}}; $nothing*0 pub use core::slice::{from_raw_parts, from_raw_parts_mut}; $nothing*0 $part_@favorite_feature
run: $run_@favorite_feature
favorite_feature: elements elements fields fields layout layout checked checked
small: 0 1 2
capture: $nothing move

part_elements:
    pub type T = $type_@favorite_item; pub fn steps<X: Show + Clone>(p: *mut X, item: impl Fn() -> X + Copy) { $element_step*4 }
favorite_item: loud loud byte wide empty mixed optional text
type_loud: Loud
item_loud: loud($small)
type_byte: u8
item_byte: loud(0).id.to_le_bytes()[0]
type_wide: [u128;3]
item_wide: [sample(loud(0).id.into());3]
type_empty: Guard<()>
item_empty: Guard(())
type_mixed: (u8,Loud,u16)
item_mixed: (1,loud($small),2)
type_optional: Option<Box<Loud>>
item_optional: Some(Box::new(loud($small)))
type_text: String
item_text: loud(0).to_string()
run_elements:
    let item = || -> T { $item_@favorite_item }; $storage $element_step*4 steps(p, item); $nothing*0 for i in 0..4 { show(unsafe { &*p.add(i) }); }
storage:
    let mut a = [item(), item(), item(), item()]; let p = $start;
    let mut a = vec![item(), item(), item(), item()]; let p = a.as_mut_ptr();
    let a = UnsafeCell::new([item(), item(), item(), item()]); let p = a.get() as *mut T;
    let p: *mut T = Box::into_raw(Box::new([item(), item(), item(), item()])).cast();
start: a.as_mut_ptr()
    &raw mut a as *mut T
    &mut a as *mut [T; 4] as *mut T
at: p p.add($small) p.add(note($N,$small+1)) note($N,p) NonNull::new_unchecked($at).as_ptr()
    ({ let q: *mut _ = $at; let mut r = q; r = q as usize as _; r })
    ({ let mut q = $at; q = q.cast::<u8>().cast(); q })
element_step:
    unsafe { $element_action }
    unsafe { $element_action };
    ($capture|| unsafe { $element_action })();
    let _v = unsafe { &*$at }.clone();
element_action: *$at=item(); show(&*$at); show(&(*$at).clone()); show(&($at$comparison$at)); show(&from_raw_parts($at,1)); from_raw_parts_mut(p,$small+2).reverse(); show(&$at.is_null());
    let _ = *$at;
    let q = $at; let v = ptr::read(q); say($N); ptr::write(q, item()); show(&v);
    let q = $at; ptr::drop_in_place(q); ptr::write(note($N, q), item());
    let q = $at; mem::forget(ptr::read(q));
    let v = ptr::read(p); ptr::copy(p.add(1), p, 3); ptr::write(p.add(3), v);
    let v = ptr::read(p.add(@small)); ptr::copy(p, p.add(1), @small); ptr::write(p, v);
    let v = [item(), item()]; ptr::drop_in_place(p.cast::<[T; 2]>()); ptr::copy_nonoverlapping(v.as_ptr(), p, 2); mem::forget(v);
    show(&mem::replace(&mut *$at, item()));
    mem::swap(&mut *p.add($small), &mut *p.add(3));
    let mut q = p; *q = { q = p.add(1); item() };
    let b = Box::into_raw(Box::new(ptr::read(p))); ptr::write(p, item()); show(&Box::from_raw(b));
    match *$at { ref v if key($N, v) > 0 => show(v), ref mut v => *v = item() }

part_fields:
    pub struct S { pub n: u8, pub l: Loud, pub a: [u32; 2], pub o: Option<Loud>, pub b: Box<(u8, Loud)>, pub v: Vec<u8>, pub g: Guard<Loud>, pub next: *mut S } pub fn new() -> S { S { n: 1, l: loud(1), a: [2, 3], o: Some(loud(2)), b: Box::new((4, loud(3))), v: vec![5, 6], g: Guard(loud(4)), next: ptr::null_mut() } } pub fn look(s: &S) { show(&((s.n, &s.l, s.a), (&s.o, &s.b, &s.v), &s.g.0)) }
run_fields:
    let (mut s, mut t) = (new(), new()); let (mut p, q) = (&raw mut s, &raw mut t); unsafe { (*p).next = q; (*q).next = p; } $field_step*5 look(&s); look(&t);
field_step:
    unsafe { $field_action }
    { let mut f = $capture|| unsafe { $field_action }; say($N); f(); }
    { let w = (p, loud(5)); let f = move || unsafe { show(&(*w.0).n) }; let _v = loud(6); f(); }
    let _v = unsafe { &Guard(note($N, $whole.n)) };
whole: (*p) (*p) (*q) (*$whole.next) (*note($N,p)) (*{p=q;p})
byte: $whole.n $whole.b.0 $loud.key
    (&mut $whole.v)[1]
    (*(&raw mut $byte))
loud: $whole.l $whole.b.1 $whole.g.0
    (*(&raw mut $loud))
field_action: $byte=9; $byte^=$byte; $byte^={p=q;8}; $whole.a[$small]+=1; $whole.a[{p=q;1}]=7; $loud=loud(0); $loud+=loud(0); show(&$loud); $whole.o=None; $whole.o.take(); $whole.v.push(7); *$whole.b=(9,loud(0));
    let _ = $loud;
    let _ = (*ptr::null_mut::<S>()).n;
    let r = &raw const $whole.a[$small]; show(&*r);
    if let Some(v) = &mut $whole.o { v.key = 8; }
    match $whole { S { n: 1, a: [x, _], o: Some(_), .. } => show(&x), S { ref l, .. } => show(l) }
    ($byte, $byte) = ($byte, 3);

part_layout:
    #[repr(C)] pub struct Q<X>(pub $field, pub X); $nothing*0 #[repr(C)] pub struct R { pub a: $field, pub b: $field, pub c: Q<$field>, pub d: $field } $nothing*0 #[derive(Clone, Copy)] #[repr(@integer)] pub enum E { A = 1, B = 100, C } pub type I = @integer; $nothing*0 pub fn offset<X>(p: *const Q<X>) -> (usize, usize) { (unsafe { &raw const (*p).1 } as usize - p as usize, size_of::<Q<X>>()) }
integer: u8 i8 u16 i16 u32 i32 u64 i64 usize u128
field: $integer $integer $integer bool char f32 f64 () E [$field;$small] [$field;3] UnsafeCell<$field> NonNull<u8> Option<NonNull<u8>> Option<Box<u8>> fn() Option<fn()> std::marker::PhantomData<$field>
    *const u8
    &'static str
    Option<&'static [u8]>
run_layout:
    let mut room = [sample::<u128>($N); 99]; let p = &raw mut room as *mut R; let b = p as *mut u8; show(&(size_of::<R>(), align_of::<R>())); $layout_step*7
layout_step:
    show(&(unsafe { &raw const (*p).$member } as usize - p as usize));
    show(&offset(unsafe { &raw const (*p).c }));
    show(&unsafe { *(b as *mut $integer).add($small) });
    show(&unsafe { *(b.add(16) as *const [$integer; 2]) });
    unsafe { *(b as *mut $integer).add($small) $operator= sample::<u8>($N) as _ };
    unsafe { *b.cast() = -1.5$float; show(&*b.cast::<u64>()); }
    unsafe { *b.cast() = E::C; show(&*b.cast::<I>()); *b.cast::<I>() = 100; show(&matches!(*b.cast::<E>(), E::B)); }
    unsafe { let (x, y) = (b as *mut $integer, b as *mut $integer); let old = *x; *y = 1; show(&(old, *x)); }
    unsafe { ptr::copy(b.add($offset), b.add($offset), $offset); show(&from_raw_parts(b, 48)); }
    show(&(b.is_null(), ptr::null_mut::<R>() as $integer, -1i8 as *const u8 as $integer));
    show(&(sample::<$integer>($N) as *const u8 as usize));
    show(&((sample::<usize>($N) as *const u8) $comparison (sample::<usize>($N) as *const u8)));
    { let v = $aligned([0@integer; $small]); show(&(v.as_ptr() as usize % align_of::<@integer>())); }
member: a b c c.0 c.1 d
operator: $nothing ^ | &
float: f32 f64
offset: 0 1 3 8 17 33
comparison: == != < >=
aligned: Box::new std::sync::Arc::new Guard

part_checked:
    pub unsafe fn u() -> u8 { 1 } pub const unsafe fn c() -> u8 { 2 } pub struct S(pub u8); impl S { pub unsafe fn m(&self) -> u8 { 3 } } pub fn call(f: impl Fn() -> u8) -> u8 { f() } pub fn get() -> *mut S { leak(S(4)) } $nothing*0 pub $unsafety trait A { $unsafety fn a(&self) -> u8 { 5 } } $nothing*0 $unsafety impl A for S { $unsafety fn a(&self) -> u8 { 6 } } $nothing*0 macro_rules! pass { (`x:expr) => { `x }; } macro_rules! after { (`x:expr) => {{ unsafe { u() }; `x }}; } $nothing*0 pub fn all() { let p = get(); $attempt*6 } $attempting_item*2
unsafety: unsafe $nothing
run_checked: all();
danger: u() c() (*get()).0 S(1).m() S::m(&S(1)) S(1).a() A::a(&S(1)) [u][0]() (&u)() Box::new(u)() call(u) Some(&S(1)).map(S::m).unwrap() ptr::read(get()).0 std::str::from_utf8_unchecked(b\"a\").len() $surround
    (u as fn() -> u8)()
    (&S(1) as &dyn A).a()
    { let f: $unsafety fn() -> u8 = $function; f() }
    { let f = if true { $function } else { $function }; f() }
    { let _ = *get(); 0 }
    { let S(_) = *get(); 0 }
    { (*get()).0 += 1; 0 }
    { ((*get()).0,) = (1,); 0 }
    { &raw const (*get()).0; 0 }
    { &raw const **get().cast::<*const u8>(); 0 }
    { match *get() { _ => 0 } }
function: u c ||1
surround: pass!($danger) after!($danger) (||$danger)() format!(\"{}\",$danger).len()
    [0; c() as usize].len()
    { unsafe {} $danger }
    unsafe { fn inner() { $danger; } 0 }
    unsafe { const K: u8 = c(); K }
    (unsafe { 1 }, $danger).1
    match 0 { _ if $danger > 0 => 1, _ => 2 }
attempt:
    if false { let _v = $danger; }
    if false { return; let _v = $danger; }
attempting_item:
    pub const K$N: u8 = c();
    pub static K$N: u8 = c();
    pub enum E$N { A = c() as isize }
    pub async fn f$N() { $danger; }
    pub fn f$N<X: A>(x: X) -> u8 { x.a() }
";
