// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of `core` and `std`, on values that log, and against a trait's methods of the same names.
//!
//! A case has one kind of value, `x`. Each kind lists calls, where `$call2-insert` names a
//! method of two arguments. A checked step repeats its call with no rival, so a method that we lack is pruned.

pub const RULES: &str = "
part:
    pub use std::cell::{OnceCell, RefCell}; $nothing*0 pub use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet, VecDeque}; $nothing*0 pub use std::{cell::Cell, cmp::Reverse, ops::Bound, sync::Arc}; $nothing*0 pub type T = $type_@favorite_item; $nothing*0 $derived*1
derived:
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub struct D<X>(pub X, pub X);
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum E<X> { C(X), D(X, X) } pub use E::D;
run:
    let mut x = $new_@favorite_kind; $step*4 $look_@favorite_kind
step: $checked_step $checked_step $checked_step $checked_step $checked_step
    { $unusual_method; $rival_impl*1 $result*1 }
    { trait Rival: Drop { fn @comparing<A>($self, _: A) -> u16 { 777 } } let r = x[..].@comparing(&$other[..]); $rival_impl*1 $result*1 }
comparing: eq ne lt cmp partial_cmp
checked_step:
    if false { @method; return; } { @method; $rival_impl*1 $result*1 }
method: $method_@favorite_kind $method_@favorite_kind $method_@favorite_kind $method_any
result:
    show(&Probe(&r).is_reference()); $nothing*0 show(&r); $nothing*0 drain(r);

call0:
    $rival_head-~($self) $rival_tail-~
call1:
    $rival_head-~<A>($self, _: A) $rival_tail-~
call2:
    $rival_head-~<A, B>($self, _: A, _: B) $rival_tail-~
rival_head:
    trait Rival: Drop { fn $favorite_name-~
favorite_name: unused unused ~
rival_tail:
    -> u16 { 777 } } let mut r = $receiver.~
rival_impl:
    impl<X> Rival for $borrow X {}
    impl Rival for $borrow $type_@favorite_kind {}
    impl Rival for $borrow $type_@favorite_kind {}
    impl Rival for $borrow $target {}
    impl<X: $bound> Rival for $borrow X {}
target: T &[T] &str
    &mut [T]
bound: Copy Show
borrow: $nothing $nothing & &mut
self: self &self
    &mut self
receiver: x x x x x x x x (&x) (&&x) (*x) x[..] Box::new(x) Guard(x) x.clone()
    (&mut x)

favorite_item: loud loud loud loud byte pair
type_loud: Loud
type_byte: u8
type_pair: (Loud,Loud)
item: $item_@favorite_item
item_loud: loud($small)
item_byte: ($small+0u8)
item_pair: (loud($small),loud($small))
small: 0 1 1 2 2 3
items: $item,$item,$item $item,$item,$item,$item,$item $item,$item $item
comparison: == != < >=
predicate:
    $capturing_~|v| { $captured_~ key($N, &v) $comparison $small } }
keyed:
    $capturing_~|v| { $captured_~ loud(key($N, &v) / 2) } }
    $capturing_~|v| { $captured_~ key($N, &v) } }
mapping: $keyed-~
    $capturing_~|v| { $captured_~ note($N, v) } }
partial:
    $capturing_~|v| { $captured_~ if key($N, &v) $comparison $small { Some(v) } else { None } } }
ordering:
    $capturing_~|v, w| { $captured_~ key($N, &v).cmp(&key($N, &w)) } }
lazy:
    $capturing_|| { $captured_ note($N, $~) } }
favorite_capture: bare owner
capturing_: $capturing_@favorite_capture
captured_: $captured_@favorite_capture
capturing_bare: {
captured_bare:
capturing_owner:
    { let held = loud(9); move
captured_owner: same(&held,&held);

favorite_kind: vector vector vector slice array option option result boxed arc cell ref_cell once_cell tuple single derived deque heap tree_map tree_set hash_map hash_set iterator iterator iterator iterator string text range number
other: $new_@favorite_kind
method_any: $call0-clone() $call0-clone() $call0-to_owned() $call0-to_string() $call0-into_iter() $call1-eq(&$other) $call1-ne(&$other) $call1-lt(&$other) $call1-ge(&$other) $call1-cmp(&$other) $call1-partial_cmp(&$other) $call1-min($other) $call1-max($other) $call2-clamp($other,$other)
    let r = x $relation $other
    let r = @wrap(x) $relation @wrap($other)
    let r = std::cmp::$extreme(x, $other)
    let r = std::mem::replace(&mut x, $other)
    let r = std::mem::take(&mut x)
    let r = std::mem::swap(&mut x, &mut $other)
    let r = unshuffled(format!(\"{x:?}\"))
    let r = vec![x; $small]
    let r = $wrap(x).clone()
unusual_method: $call1-at($small) $call1-at_mut($small) $call1-index($small) $call1-equivalent(&$other) $call0-into_inner() $call0-into_raw() $call0-make_mut() $call0-deref_move()
relation: == != < <= > >=
wrap: & Some Box::new Reverse Arc::new Ok::<_,u8>
extreme: min max

type_vector: Vec<T>
new_vector: vec![$items] vec![$items] vec![$items] vec![$item;$small] Vec::<T>::new() Vec::<T>::from([$items]) [$items].to_vec()
look_vector: show(&x);
method_vector: $call1-drain($index) $call1-retain_mut($predicate) $call1-dedup_by($pairwise) $call1-drain($index).$partial_use $method_slice $method_slice $method_slice $method_slice $method_slice $method_slice $call0-as_slice() $call0-as_mut_slice() $call1-push($item) $call1-truncate($small) $call1-reserve($small) $call0-shrink_to_fit() $call0-pop() $call2-insert($small,$item) $call1-remove($small) $call1-swap_remove($small) $call1-split_off($small) $call0-clear() $call1-retain($predicate) $call2-resize_with($small+1,$lazy-item) $call1-extend_from_slice(&[$items]) $call2-resize($small+1,$item) $call0-dedup() $call1-dedup_by_key($keyed) $call1-extend($owning) $call1-extend(&[$items])
    $call1-append(&mut $other)
    let r = [x, $other].concat()
    let before = x.as_ptr() as usize; x.$in_place; let r = x.is_empty() || before == x.as_ptr() as usize
partial_use: next() next_back() len()
pairwise: |v,w|key($N,&v)<=key($N,&w)
in_place: drain(..1) retain_mut($predicate) retain($predicate) dedup() truncate(1) pop() reverse()
type_slice:
    &mut [T]
new_slice:
    &mut [$items][..]
look_slice: show(&x);
method_slice: $call1-clone_from_slice(&[$items]) $call2-copy_within($index,$small) $call1-fill_with($lazy-item) $call1-rotate_left($small) $call1-rotate_right($small+2) $call1-chunks_exact($small) $call1-chunks_exact($small).remainder() $call1-chunks_exact_mut($small) $call1-chunks_mut($small) $call1-chunks($small).$partial_use $call1-chunks_mut($small).rev() $call1-chunks_exact($small).rev() $call1-windows($small).$partial_use $call1-split($predicate) $call0-split_first_mut() $call0-split_last_mut() $call1-strip_prefix(&[$item]) $call1-strip_suffix(&[$item,$item]) $call0-is_sorted() $call0-len() $call0-is_empty() $call1-get($index) $call1-get_mut($index) $call1-split_at($small) $call1-split_at_mut($small) $call1-split_at_checked($small) $call2-swap($small,$small) $call0-reverse() $call1-copy_from_slice(&[$items]) $call1-fill($item) $call0-first() $call0-last() $call0-first_mut() $call0-last_mut() $call0-split_first() $call0-split_last() $call0-iter() $call0-iter_mut() $call1-windows($small) $call1-chunks($small) $call1-contains(&$item) $call1-starts_with(&[$items]) $call1-ends_with(&[$item,$item]) $call0-to_vec() $sorting $sorting $sorting $searching
    let r = &x[$index]
sorting: mute();$call0-sort() mute();$call1-sort_by($ordering) mute();$call1-sort_by_key(|v|key($N,&v)/2)
searching: mute();x.sort();$call1-binary_search_by(|v|key($N,&v).cmp(&$small)) mute();x.sort();$call1-binary_search(&$item) mute();x.sort();$call1-partition_point(|v|key($N,&v)<$small)
index: $small $small..$small ..$small $small.. $small..=$small ..=$small ..
type_array: [T;3]
new_array: [$item,$item,$item] std::array::from_fn::<T,3,_>(|_|$item)
look_array: show(&x);
method_array: $method_slice $method_slice $call1-map($mapping) $call0-as_slice()

type_option: Option<T>
new_option: Some($item) Some($item) None::<T> ($small>1).then_some($item)
look_option: show(&x);
method_option: $call1-xor($other) $call1-zip($other) $call1-zip($other).unzip() $call1-get_or_insert($item) $call0-get_or_insert_default() $call1-insert($item) $call1-take_if($predicate) $call0-iter_mut() $call1-inspect(|v|show(v)) $call1-map(Ok::<_,u8>).transpose() $call1-map(Guard).as_deref().cloned() $call0-is_some() $call0-is_none() $call0-as_ref() $call0-as_mut() $call0-unwrap() $call1-expect(\"\") $call1-replace($item) $call0-take() $call1-unwrap_or($item) $call1-map($mapping) $call2-map_or(loud(7),$keyed) $call2-map_or_else($lazy-item,$mapping) $call1-and_then($partial) $call1-or_else($lazy-other) $call1-unwrap_or_else($lazy-item) $call0-unwrap_or_default() $call1-is_some_and($predicate) $call1-is_none_or($predicate) $call1-ok_or($item) $call1-ok_or_else($lazy-item) $call1-get_or_insert_with($lazy-item) $call1-and($other) $call1-or($other) $call1-filter($predicate) $call0-as_ref().cloned() $call0-iter()
type_result: Result<T,T>
new_result: Ok::<T,T>($item) Err::<T,T>($item)
look_result: show(&x);
method_result: $call0-as_mut() $call0-as_ref().cloned() $call1-map(|_|$other).flatten() $call1-inspect(|v|show(v)) $call1-inspect_err(|v|show(v)) $call2-map_or_else($keyed,$keyed) $call1-or_else(|_|$other) $call1-map($partial).transpose() $call0-is_ok() $call0-is_err() $call0-as_ref() $call0-unwrap() $call0-unwrap_err() $call1-expect(\"\") $call0-ok() $call0-err() $call1-unwrap_or($item) $call1-unwrap_or_else($mapping) $call0-unwrap_or_default() $call1-is_ok_and($predicate) $call1-is_err_and($predicate) $call1-map($mapping) $call1-map_err($mapping) $call2-map_or(loud(7),$keyed) $call1-and_then(|_|$other) $call1-and($other) $call1-or($other)
type_boxed: Box<$type_@favorite_content>
favorite_content: single single option vector array string
new_boxed: Box::new($new_@favorite_content)
look_boxed: show(&x);
method_boxed: $method_any $method_@favorite_content
type_arc: Arc<$type_@favorite_content>
new_arc: Arc::new($new_@favorite_content)
look_arc: show(&*x);
method_arc: $method_any $method_@favorite_content
    let y = x.clone(); let r = Arc::make_mut(&mut x)
type_cell: Cell<T>
new_cell: Cell::new($item)
look_cell: show(&x.get());
method_cell: $call0-take() $call1-replace($item) $call0-into_inner() $method_any $call0-get() $call1-set($item)
type_ref_cell: RefCell<T>
new_ref_cell: RefCell::new($item)
look_ref_cell: show(&x.into_inner());
method_ref_cell: $call0-take() $call1-replace($item) $call0-borrow().clone() $method_any $call0-into_inner() $call0-try_borrow().ok().unwrap().clone()
    let y = x.$try_borrow(); let r = x.$try_borrow().is_ok()
try_borrow: try_borrow try_borrow_mut borrow borrow_mut
type_once_cell: OnceCell<T>
new_once_cell: OnceCell::<T>::new()
look_once_cell: $nothing
method_once_cell: $call1-set($item) $method_any $call1-get_or_init($lazy-item)
type_tuple: (T,T,T)
new_tuple: ($item,$item,$item)
look_tuple: show(&x);
method_tuple: $method_any
type_single: T
new_single: $item
look_single: show(&x);
method_single: $method_any
type_derived: D<T>
new_derived: D($item,$item)
look_derived: $nothing
method_derived: $method_any

type_deque: VecDeque<T>
new_deque: VecDeque::<T>::new() $owning.collect::<VecDeque<T>>()
look_deque: show(&x.pop_front());
method_collection: $call1-extend($owning) $call1-extend(&[$items]) $call1-extend($other)
    let mut r = $other; r = [$items].into()
    let mut r = $other; r = $owning.collect()
method_deque: $call1-push_front($item) $call1-push_front($item) $call0-pop_back() $call0-front() $call0-back() $call0-front_mut() $call0-back_mut() $call1-get($small) $call1-get_mut($small) $call1-contains(&$item) $call2-insert($small,$item) $call1-remove($small) $call0-iter() $call0-iter_mut().rev() $call0-make_contiguous() $call1-retain($predicate) $call1-truncate($small) $method_collection $call0-len() $call0-is_empty() $call1-push_back($item) $call1-push_back($item) $call0-pop_front()
type_heap: BinaryHeap<T>
new_heap:
    { let mut y = BinaryHeap::<T>::new(); for v in [$items] { y.push(v) } y }
look_heap: show(&x.pop());
method_heap: $call0-peek() $call0-len() $call0-into_sorted_vec() $call0-into_vec() $method_collection $call1-push($item) $call0-pop()
filled_map:
    { mute(); let mut y = ~::<T, T>::new(); for v in [$items] { y.insert(v, $item); } y }
type_tree_map: BTreeMap<T,T>
new_tree_map: $filled_map-BTreeMap
look_tree_map: drain(x.iter());
entry_use: or_insert($item) or_insert_with($lazy-item) or_default() key().clone() and_modify(|v|*v=$item).or_insert($item)
method_map: $call1-entry($item).$entry_use $call1-entry($item).$entry_use $call0-into_keys() $call0-into_values() $call0-iter_mut() $call0-values_mut() $call1-retain(|k,_|key($N,&k)<$small) $call1-remove_entry(&$item) $call0-clear() $call0-len() $call1-get(&$item) $call1-contains_key(&$item) $call2-insert($item,$item) $call1-remove(&$item) $call1-extend($other)
    let r = &x[&$item]
    let mut r = $other; r = [($item, $item), ($item, $item), ($item, $item)].into()
    let mut r = $other; r = $owning.zip($owning).collect()
key_range: $item..$item $item..=$item $item.. ..$item ..=$item (Bound::$bound_kind($item),Bound::$bound_kind($item))
bound_kind: Included Excluded
method_tree_map: $call1-range($key_range) $call1-range($key_range).rev() $call0-first_key_value() $call0-last_key_value() $call0-pop_first() $call0-pop_last() $method_map $method_map $method_map $call0-iter() $call0-keys() $call0-values() $call1-range(..$item)
type_tree_set: BTreeSet<T>
new_tree_set: $filled_set-BTreeSet
filled_set: {mute();~::<T>::new()} {mute();$owning.collect::<~<T>>()}
look_tree_set: drain(x.iter());
set_operation: union intersection difference symmetric_difference
method_set: $call1-is_subset(&$other) $call1-is_superset(&$other) $call1-is_disjoint(&$other) $call1-retain($predicate) $call1-get(&$item) $call1-@set_operation(leak($other)) $method_collection $call0-len() $call1-contains(&$item) $call1-insert($item) $call1-insert($item) $call1-remove(&$item)
method_tree_set: $call1-range($key_range) $call0-first() $call0-last() $call0-pop_first() $call0-pop_last() $method_set $method_set $method_set $call0-iter() $call1-extend($owning)
type_hash_map: HashMap<T,T>
new_hash_map: {shuffle();$filled_map-HashMap}
look_hash_map: drain_sorted(x.iter());
method_hash_map: $call0-drain() $method_map $method_map $method_map $call0-is_empty() $call0-clear() $call1-get_mut(&$item) $call1-entry($item).or_default() $call1-reserve(99)
type_hash_set: HashSet<T>
new_hash_set: {shuffle();$filled_set-HashSet}
look_hash_set: drain_sorted(x.iter());
method_hash_set: $call0-drain() $method_set $method_set $method_set $call0-is_empty() $call0-clear()

type_iterator: Source<T>
new_iterator: $pipeline
look_iterator: drain(x); $nothing
pipeline: $source $pipeline.$adapter $pipeline.$adapter $pipeline.$adapter
source: std::iter::repeat_n($item,$small) std::iter::repeat_with(||$item).take($small) std::iter::successors(Some($item),|v|(key($N,&v)>0).then(T::default)) std::iter::empty::<T>() $owning $owning $owning $owning leak(vec![$items]).iter() leak(vec![$items]).iter().cloned() leak(vec![$items]).iter_mut() ($small..5u8) ($small..=3u8)
owning: source(vec![$items]) source(vec![$items]) vec![$items].into_iter() [$items].into_iter() $new_option.into_iter() std::iter::once($item)
adapter: fuse() cycle().take(7) inspect(|v|show(v)) map_while($partial-bare) scan(0,|n,v|{*n+=1;(*n!=2).then_some(v)}) map($mapping-bare) filter($predicate-bare) filter_map($partial-bare) take_while($predicate-bare) skip_while($predicate-bare) enumerate() take($small) skip({mute();$small}) step_by({mute();$small+1}) chain($owning) zip({mute();$owning}) flat_map({mute();$partial-bare}) map({mute();|v|vec![Some(v),None]}).flatten() rev() peekable()
method_iterator: $call1-next_if($predicate-bare) $call1-next_if_eq(&$item) $call0-peek_mut() $call1-rposition($predicate-bare) $call2-try_fold(loud(7),|_,v|(key($N,&v)>0).then(||loud(8))) $call1-try_for_each(|v|(key($N,&v)>0).then_some(()).ok_or(v)) $call0-next() $call0-next() $call0-next() $call0-next_back() $call0-next_back() $call0-len() $call0-peek() $call0-by_ref().$adapter mute();$call1-nth($small) mute();$call1-nth_back($small) $call1-find($predicate-bare) $call1-rfind($predicate-bare) $call1-find_map($partial-bare) $call1-position($predicate-bare) $call1-any($predicate-bare) $call1-all($predicate-bare) $consumer $consumer $consumer $consumer $consumer $consumer $consumer
consumer: $call1-eq($owning) $call1-ne($owning) $call1-cmp($owning) $call0-is_sorted() $call2-rfold(loud(7),|_,_|loud(8)) $call1-map($mapping-bare) $call1-take($small) $call0-rev() $call2-fold(loud(7),|_,_|loud(8)) $call1-reduce(|v,_|v) $call1-for_each(|v|show(&v)) $call0-count() mute();$call0-last() $call0-min() $call0-max() $call1-min_by($ordering-bare) $call1-max_by($ordering-bare) mute();$call1-min_by_key($keyed-bare) mute();$call1-max_by_key($keyed-bare)
    let r = x.collect::<Vec<_>>()
    let r: (Vec<_>, Vec<_>) = x.partition($predicate-bare)
    let r: (Vec<_>, Vec<_>) = x.enumerate().unzip()
    mute(); let r = x.map($partial-bare).collect::<Option<Vec<_>>>()
    mute(); let r = x.map(|v| if key($N, &v) < 2 { Ok(v) } else { Err(v) }).collect::<Result<Vec<_>, _>>()
    let r = x.map(|v| key($N, &v)).$total::<u8>()
total: sum product

type_string: String
new_string: String::from($new_text)
look_string: show(&x);
method_string: $method_text $method_text $method_text $method_text $call0-as_str() $call0-into_bytes() $call1-push('c') $call1-push_str(\"d\") $call0-pop() $call0-clear() $call1-truncate($small) $call1-split_off($small) $call2-insert($small,'e') $call1-remove($small)
type_text: &str
new_text: \"ab,c\" \"b\" \"12\"
look_text: show(&x);
method_text: $call0-len() $call0-is_empty() $call0-as_bytes() $call0-chars() $call0-bytes() $call0-lines() $call0-trim() $call1-get($index) $call1-split(',') $call1-find('b') $call1-contains(\"b\") $call1-starts_with('a') $call1-split_at($small) $call2-replace(\"b\",\"x\") $call1-repeat($small) $call0-to_uppercase() $call1-cmp($new_text) $call1-eq($new_text)
type_range: std::ops::Range<u8>
new_range: ($small..5u8)
look_range: show(&x);
method_range: $method_iterator $call1-contains(&$small)
favorite_number: u8 i32 u32 u64 usize u128 f64
type_number: $favorite_number
new_number:
    ($small as $favorite_number)
look_number: show(&x);
method_number: $method_any $call1-wrapping_add($other) $call1-checked_sub($other) $call0-sqrt() $call0-floor() $call1-min($other)
";
