// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Borrows that escape or conflict, through signatures, `std`, `impl Trait` and generic associated types.
//!
//! Most cases are wrong, and what matters is that we refuse them too.

pub const RULES: &str = "
part:
    pub use std::{cell::{Cell, OnceCell, Ref, RefCell, RefMut, UnsafeCell}, collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque, hash_map}, ops::{Add, Deref, DerefMut, Index, IndexMut}, slice::{Iter, IterMut}, sync::Arc}; $nothing*0 $part_@favorite_feature
run: $run_@favorite_feature
favorite_feature: library library library signature signature variance variance family family launder launder launder operator promotion

part_library:
run_library: $scenario-@favorite_owner
scenario:
    let mut r; { $declare-~*1 r = $held-~; $nothing*0 } $use*1
    let mut r; $declare-~*1 r = $held-~; $use*1
    $declare-~*1 let mut r = $held-~; $disturb-~*1 $use
    $declare-~*1 let mut r = $held-~; $disturb-~*1 $use
    let mut r = $favorite_container::new(); { $declare-~*1 r.$put($held-~); $nothing*0 } $use*1
    $declare-~*1 let mut r = Vec::new(); $nothing*0 for _ in 0..2 { $nothing*0 r.push($held-~); $disturb-~*1 }
    $declare-~*1 for mut r in $held-~ { $disturb-~*1 $use*1 $leave*1 }
    $declare-~*1 if let Some(mut r) = Some($held-~) { $disturb-~*1 $use*1 }
    $declare-~*1 let mut g = $capture|| $held-~; $nothing*0 let mut r = g(); $nothing*0 g(); $use*1
    let mut r = (|| { $declare-~*1 $held-~ })(); $use*1
leave: $nothing break;
capture: $nothing move
declare:
    let mut o = $new_~;
    let mut o = $new_~;
    let o = $new_~;
use: same(&r,&r); same(&r,&r); $nothing
disturb: drop(o); o=$new_~; same(&o,&o); $borrow_~; $borrow_~;
    &mut o;
favorite_container: Vec VecDeque OnceCell
put: push push_back extend
held: $borrow_~ $borrow_~ $wrapper($held-~) $wrapper($held-~) vec![$held-~] ($held-~,1) $carried-~ $carried-~
    { let v = $held-~; move || same(&v, &v) }
    (Box::new($held-~) as Box<dyn Any>)
    { let mut m = $map::new(); m.insert(1u8, Guard($held-~)); m }
wrapper: Some Box::new Guard Arc::new Cell::new RefCell::new std::iter::once std::convert::identity Ok::<_,u8> Box::leak
map: HashMap BTreeMap
carried: ($held-~).clone() ($held-~).into_iter() ($held-~).into_iter().$adapter ($held-~).into_iter().$consumer ($held-~).unwrap() vec![$held-~].into_iter().$adapter vec![$held-~].into_iter().$consumer Some($held-~).map(|v|v) [$held-~].map(|v|v)[0] [$held-~].to_vec() (0..1).map(|_|$held-~)
adapter: rev() enumerate() peekable() skip(1) map(|v|v) filter(|_|true) zip(0..2) chain(None) flat_map(Some) cloned()
consumer: next() last() collect::<Vec<_>>() fold(None,|_,v|Some(v)) find(|_|true) min_by_key(|_|1)

favorite_owner: vector vector string map cell once shared table array
new_vector: vec![loud(1),loud(2)]
borrow_vector: $borrow_array $borrow_array $borrow_array $borrow_array o.as_slice() o.as_mut_slice() o.drain(..1) o.drain(..1).next()
new_array: [loud(1),loud(2)]
borrow_array: (&o) (&o[0]) (&o[..1]) (&o[0].key) o.iter() o.iter_mut() o.first() o.last_mut() o.get(1..) o.get_mut(..1) o.get_mut(0) o.split_at(1) o.split_at_mut(1) o.split_first() o.split_last_mut() o.chunks_mut(1) o.chunks_exact(1).remainder() o.split(|_|true) o.chunks(1) o.windows(1) o.iter().as_slice()
    (&mut o)
    (&mut o[0])
    (&mut o[1..])
    (match &mut o[..] { [_, rest @ ..] => rest, all => all })
new_string: String::from(\"a,b\")
borrow_string: o.as_str() (&*o) (&o[1..]) o.as_bytes() o.chars() o.bytes() o.char_indices() o.chars().as_str() o.trim() o.lines() o.split(',') \"a\".split(&o) \"a\".matches(o.as_str()) o.split_once(',') o.strip_prefix('a') o.get(1..) o.drain(..) o.rsplit(',') o.splitn(2,',') std::str::from_utf8(o.as_bytes()).ok() o.push('c')
new_map:
    { let mut m = $favorite_map::new(); m.insert(1u8, loud(1)); m }
favorite_map: HashMap BTreeMap
borrow_map: o.get(&1) o.get_mut(&1) o.iter() o.keys() o.values() o.range(..2) o.entry(1) o.iter_mut() o.values_mut() o.drain() o.first_key_value() o.entry(1).or_default()
new_cell: RefCell::new(loud(1))
borrow_cell: o.borrow() o.borrow_mut() o.try_borrow().ok() o.try_borrow_mut().ok() (&*o.try_borrow().ok().unwrap())
new_once: OnceCell::<Loud>::new()
borrow_once: o.get_or_init(||loud(1))
new_shared: Arc::new(loud(1))
borrow_shared: (&*o) (&o.key)
    Arc::make_mut(&mut o)
    (&mut o.key)
new_table: Table(Guard(loud(1)),Guard(loud(2)))
borrow_table: (&o[0]) (&o[0].key) o[0].0
    (&mut *o[1])
    (&mut o.1)

life: 'a 'a 'b 'b 'static
outlives: $nothing $nothing 'a:'b 'a:'b 'b:'a 'a:'static
hidden_bound: $nothing $nothing +$life +$life
part_signature:
    pub fn f<'a, 'b>(x: $parameter, y: &$life Loud) -> $returned where $outlives { $returning*4 panic!() }
    pub fn f<'a, 'b>(x: $parameter, y: &$life Loud) -> $opaque where $outlives { $result }
    pub fn f<'a, 'b, X: $parameter_bound>(x: X, y: &$life Loud) -> $opaque where $outlives { $result }
    pub fn f<'a, 'b>(x: impl $parameter_bound, y: &$life Loud) -> $opaque { $result }
parameter:
    &$life Vec<Loud>
    &$life mut Vec<Loud>
    &$life [Loud]
    &mut [Loud]
parameter_bound: Any Any+$life IntoIterator
    IntoIterator<Item = &$life mut Loud>
returned: Iter<$life,Loud> IterMut<$life,Loud>
    &$life Loud
    &$life [Loud]
    Vec<&$life Loud>
    Result<(), &$life Loud>
    Box<dyn Any$hidden_bound>
opaque:
    impl Any$hidden_bound
    impl Any$hidden_bound
    impl Iterator$hidden_bound
    impl Iterator<Item = &$life Loud>$hidden_bound
    impl Copy$hidden_bound
    impl FnOnce() -> &$life Loud
    Box<dyn Any$hidden_bound>
    Option<impl Any$hidden_bound>
returning:
    if true { return $result; }
    Err($result)?;
result: x y 1u8 &x[0] &x[1..] x.iter() x.iter_mut() x.into_iter() x.into_iter().next() x.iter().collect() x.iter().chain([y]) x.iter().map(move|_|y) vec![y] Guard($result) Box::new($result) Box::new($result) Some($result) move||$result
run_signature: $scenario-called
new_called: $new_vector
borrow_called:
    f(&mut o, leak(loud(3)))
    f(leak($new_vector), &o[0])

part_variance:
    pub trait G { type Of<X>; } impl G for u8 { type Of<X> = $around; } $nothing*0 pub struct W<X>(pub $around); $nothing*0 $conversion*4
conversion:
    mod m$N { use super::*; type A<'c, X> = $around_or_borrow; type B<'c> = $inner; fn f<'a: 'c, 'b: 'c, 'c>(x: A<'c, B<'a>>) -> A<'c, B<'b>> where $outlives { $converted } }
    mod m$N { use super::*; type A<'c, X> = $around_or_borrow; fn f<'c>(x: A<'c, $unshared>) -> impl $marker { x } }
marker: Send Sync Copy
unshared: u8 Cell<u8> RefCell<u8> Arc<Cell<u8>> std::sync::MutexGuard<'c,u8>
    *mut u8
converted: x x x x x.into() x.clone()
around: X Option<X> Vec<X> Box<X> Arc<X> Cell<X> RefCell<X> OnceCell<X> UnsafeCell<X> std::sync::Mutex<X> VecDeque<X> BinaryHeap<X> HashMap<u8,X> BTreeMap<X,u8> HashSet<X> [X;2] fn(X) fn()->X std::vec::IntoIter<X> std::array::IntoIter<X,2> std::ops::Range<X> std::marker::PhantomData<X> std::ptr::NonNull<X> std::thread::JoinHandle<X>
    *mut X
    *const X
    Box<dyn Fn(X)>
    Box<dyn Iterator<Item = X>>
around_or_borrow: $around $around $around $around $around W<X> W<X> Iter<'c,X> IterMut<'c,X> Ref<'c,X> RefMut<'c,X> std::sync::MutexGuard<'c,X> hash_map::Entry<'c,u8,X> hash_map::OccupiedEntry<'c,u8,X> hash_map::VacantEntry<'c,X,u8> std::slice::Chunks<'c,X> std::slice::ChunksMut<'c,X> std::vec::Drain<'c,X> hash_map::IterMut<'c,u8,X> std::collections::btree_map::Entry<'c,u8,X>
    <u8 as G>::Of<X>
    &'c [X]
    &'c mut [X]
    &'c mut X
inner: Iter<'c,u8> std::str::Chars<'c>
    &'c u8
    &'c u8
    &'c str
    &'c mut [u8]
    Box<dyn Any + 'c>
    fn(&'c u8)
run_variance:

part_family:
    pub trait L { type Of<'a>$family_bound $family_where; fn lend<'a>(&'a mut self) -> Self::Of<$own_life>; } $nothing*0 impl<X: $content_bound> L for Vec<X> { type Of<'a> = $lent $family_where; fn lend<'a>(&'a mut self) -> $lent_result { $lending_@favorite_loan } } $nothing*0 $family_user*2
family_bound: $nothing $nothing :Copy :'a :'static :IntoIterator
family_where: $nothing
    where Self: 'a
    where Self: 'a
    where Self: 'static
own_life: 'a 'a 'a 'static
content_bound: Any Any 'static
favorite_loan: shared unique guarded iterator
lent: $lent_@favorite_loan
lent_iterator: IterMut<$own_life,X>
lent_shared:
    &$own_life X
lent_unique:
    &$own_life mut X
lent_guarded:
    Guard<&$own_life X>
lent_result: Self::Of<'a> Self::Of<$own_life> $lent
lending_iterator: self.iter_mut()
lending_shared: &self[0]
lending_guarded: Guard(&self[0])
lending_unique:
    &mut self[0]
family_user:
    pub fn g<'a, 'b, T: L>(x: &'a mut T) -> T::Of<$life> where $outlives { x.lend() }
    pub fn g<'a, 'b, T: L + $content_bound>(x: &'a mut T) -> $opaque where $outlives { $family_result }
    pub fn g<'a, 'b, T: L<Of<$life> = &$life Loud> + $content_bound>(x: &'a mut T) -> &$life Loud { x.lend() }
    pub fn g<'a, 'b, T: 'static + for<'c> L<Of<'c> = &'c Loud>>(x: &'a mut T) -> &$life Loud { x.lend() }
    pub fn h$N<T: L>(make: fn() -> T) { $scenario-generic*1 }
    pub fn h$N<'a, 'b, T: L + 'static>(x: T::Of<$life>) -> T::Of<$life> where $outlives { x }
family_result: x.lend() Box::new(x.lend()) Some(x.lend())
new_generic: make()
borrow_generic: o.lend()
run_family: $scenario-lender
new_lender: $new_vector
borrow_lender: o.lend()
    g(&mut o)

part_launder:
    pub trait Lasting: 'static {} impl<X: 'static> Lasting for X {} $nothing*0 $launderer
run_launder:
launderer:
    pub trait L { type Of<X>: @promise $condition-X; fn get<X>(x: X) -> Self::Of<X> $condition-X; } $nothing*0 impl L for u8 { type Of<X> = X $condition-X; fn get<X>(x: X) -> $named_or-X $condition-X { x } } $nothing*0 pub fn f<'a, T: L>(_: T, x: &'a Loud) -> $lasting { Box::new(T::get(x)) }
    pub trait L { type Of<'c>: @promise $condition-Self; fn get<'c>(self) -> Self::Of<'c> $condition-Self; } $nothing*0 impl<X> L for X { type Of<'c> = X $condition-X; fn get<'c>(self) -> $lent_or-X $condition-X { self } } $nothing*0 pub fn f<T: L>(x: T) -> $lasting { Box::new(x.get()) }
    pub trait L { type Of<'c>: @promise $life_condition; fn get<'c>(x: &'c Loud) -> Self::Of<'c> $life_condition; } $nothing*0 impl L for u8 { type Of<'c> = B<'c> $life_condition; fn get<'c>(x: &'c Loud) -> $lent_or-B $life_condition { x } } $nothing*0 type B<'c> = &'c Loud; $nothing*0 pub fn f<'a, T: L>(_: T, x: &'a Loud) -> $lasting { Box::new(T::get(x)) }
    pub trait L { type Of<X>: @promise $condition-X; } $nothing*0 impl L for u8 { type Of<X> = X $condition-X; } $nothing*0 $receiver*1 pub fn f<'a>(x: &'a Loud) -> $lasting { $passing }
    pub fn hide<X>(x: X) -> impl Any + $promise $condition-X { x } $nothing*0 pub fn f<'a>(x: &'a Loud) -> $lasting { Box::new($hiding) }
favorite_promise: 'static 'static Lasting
promise: $favorite_promise $favorite_promise 'static
condition: $nothing
    where ~: $favorite_promise
    where ~: $favorite_promise
    where Vec<~>: $favorite_promise
life_condition: $nothing
    where 'c: 'static
    where &'c Loud: $favorite_promise
named_or: Self::Of<X> ~
lent_or: Self::Of<'c> ~
lasting:
    Box<dyn Any>
    impl Any + 'static
receiver:
    fn g<T: L, X>(x: T::Of<X>) -> Box<dyn Any> $condition-X { Box::new(x) }
    fn g<T: L, X>(x: impl Into<T::Of<X>>) -> Box<dyn Any> $condition-X { let y: T::Of<X> = x.into(); Box::new(y) }
    fn g<T: L<Of<X> = X>, X>(x: X) -> Box<dyn Any> $condition-X { let y: T::Of<X> = x; Box::new(y) }
    struct H<T: L, X>(T::Of<X>) $condition-X; fn g<T: L, X>(x: H<T, X>) -> Box<dyn Any> $condition-X { Box::new(x.0) }
passing: g::<u8,&Loud>(x) g::<u8,&Loud>(x) g::<u8,&Loud>(H(x)) Some(x).map(g::<u8,&Loud>).unwrap() (|v|g::<u8,&Loud>(v))(x)
hiding: hide(x) Some(x).map(hide) (|v|hide(v))(x) hide(hide(x)) hide(move||x)

part_operator:
    pub struct R<'a>(pub &'a Loud); pub struct Q<'a>(pub &'a Loud); $operator_@favorite_operator*1
favorite_operator: add index deref from iterate
operator_add:
    impl<'a, 'b> Add<&$life Loud> for R<$life> { type Output = &$life Loud; fn add(self, y: &$life Loud) -> $output { $operand } }
output: Self::Output
    &$life Loud
operand: y self.0 leak(loud(3))
using_add: (R(&o)+leak(loud(3))) (R(leak(loud(3)))+&o)
operator_index:
    impl<'a, 'b> Index<&$life Loud> for R<$life> { type Output = Loud; fn index(&self, y: &$life Loud) -> &Loud { $operand } }
using_index: (&R(&o)[leak(loud(3))]) (&leak(R(leak(loud(3))))[&o])
operator_deref:
    impl<'a> Deref for R<$own_life> { type Target = &$own_life Loud; fn deref(&self) -> &&$own_life Loud { &self.0 } }
using_deref: (*R(&o)) (&R(&o).key)
operator_from:
    impl<'a, 'b> From<R<$life>> for Q<$life> { fn from(y: R<$life>) -> Q<$life> { Q(y.0) } }
    impl std::fmt::Debug for R<'_> { $formatting } impl std::fmt::Display for R<'_> { $formatting } impl<'a> std::error::Error for R<$own_life> {}
formatting:
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { Ok(()) }
using_from: Q::from(R(&o))
    (|| -> Result<(), Q> { Err(R(&o))? })()
    Box::<dyn std::error::Error>::from(R(&o))
operator_iterate:
    impl<'a> Iterator for R<$own_life> { type Item = &$own_life Loud; fn next(&mut self) -> Option<&$own_life Loud> { Some(self.0) } }
using_iterate: R(&o).next() R(&o).take(1)
    'b: { for v in R(&o) { break 'b v; } panic!() }
run_operator: $scenario-operand
new_operand: loud(1)
borrow_operand: $using_@favorite_operator

part_promotion:
    pub const fn one() -> u8 { 1 } pub const N: u8 = 1; pub const L: Loud = Loud { key: 1, id: 77 }; pub const O: Option<Loud> = None; pub const P: Option<Loud> = Some(L); $nothing*0 pub trait K { const C: Self; } impl K for Loud { const C: Loud = L; } $nothing*0 pub fn k<X: K + 'static>() -> &'static X { &X::C }
run_promotion: $promotion*4
promotion:
    { let r: &'static _ = &$constant; same(&r, &r); }
    { let r: &'static mut _ = &mut $constant; same(&r, &r); }
constant: 1u8 N one() L O P L.key Loud::C ($constant+$constant) (1/$constant) [$constant] [$constant;2] [$constant][0] [$constant][..] ($constant,1) ($constant,1).1 Some($constant) Guard($constant) Cell::new($constant) (0..$constant) (0..=$constant) &$constant *&$constant {$constant} String::new() \"a\"[..] const{$constant}
    if true { $constant } else { $constant }
";
