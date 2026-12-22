// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Threads, locks, atomics and shared ownership, in cases whose logs don't depend on the schedule.
//!
//! A case either runs one thread at a time, or mutes the log and shows only totals.

pub const RULES: &str = "
part:
    pub use std::{cell::{Cell, RefCell}, sync::{Arc, Mutex, MutexGuard, atomic::{AtomicU32, AtomicUsize, Ordering}}, thread::{self, Builder, JoinHandle}}; $lock*1 $join*1 $part_@favorite_feature
lock:
    pub fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> { m.lock().unwrap() }
join:
    pub fn join<T>(h: JoinHandle<T>) -> T { h.join().unwrap() }
run: $run_@favorite_feature
favorite_feature: owners owners relay relay race race turns atomic local crossing crossing
small: 0 1 2 3
item: loud($small)
capture: $nothing move

part_owners:
    pub struct Here(pub usize); impl Drop for Here { fn drop(&mut self) { show(&(self.0 == self as *mut Here as usize)) } }
run_owners:
    let mut a = Arc::new($content); let mut b = a.clone(); let mut c = Arc::new($content); let m = Mutex::new($content); $owning*10 show(&*a); $nothing*0 show(&*b);
favorite_content: $item ($item,$item) vec![$item,$item] Some(Box::new($item)) () 7u8 [9u128;3] (1u8,$item,2u128)
content: $favorite_content
owner: a b c
owning: $owner=$owner.clone(); $owner=Arc::clone(&$owner); $owner=Arc::new($content); drop($owner); show(&Arc::ptr_eq(&$owner,&$owner)); show(&Arc::into_inner($owner)); show(&Arc::into_inner($owner.clone())); show(&(*$owner).clone()); show($owner.as_ref()); *lock(&m)=$content; show(&*lock(&m)); show(&lock(&m).clone()); show(&($owner==$owner));
    *Arc::make_mut(&mut $owner) = $content;
    show(&Arc::make_mut(&mut $owner));
    std::mem::swap(Arc::make_mut(&mut $owner), &mut lock(&m));
    let _v = vec![$owner.clone(); $small];
    let _v = Arc::new($owner.clone());
    { let _ = lock(&m); let g = lock(&m); show(&*g); drop(g); lock(&m); }
    { let v = $owner.clone(); $owner = join(thread::spawn(move || { let mut v = v; *Arc::make_mut(&mut v) = $content; v })); }
    thread::scope(|s| { s.spawn($capture|| { $owning*2 }); });
    let v = $shelter(Mutex::new(Here(0))); { let mut g = lock(&v); g.0 = &raw const *g as usize; }
shelter: $nothing Arc::new Box::new

part_relay:
run_relay:
    let (mut a, mut b, mut n) = ($item, ($item, $item), 0u8); let m = Arc::new(Mutex::new(vec![$item])); $relaying*4 show(&(&a, n)); $nothing*0 show(&b); $nothing*0 show(&*lock(&m));
relaying:
    show(&join(thread::spawn($work)));
    { let m = m.clone(); let h = thread::spawn($work); let _v = join(h); say($N); }
    { let m = m.clone(); join($builder.spawn($work).unwrap()); }
    show(&thread::scope(|s| { let v = $result; s.spawn($capture|| { $action*3 }); v }));
    thread::scope(|s| { $builder.spawn_scoped(s, $capture|| { $action*3 }).unwrap(); });
    thread::scope(|s| { let g = lock(&m); s.spawn(|| { lock(&m); $action*2 }); say($N); show(&*g); });
    { let w: Box<dyn FnOnce() -> Loud + Send> = Box::new(move || { $action*2 $item }); show(&join(thread::spawn(move || w()))); }
    for _ in 0..2 { $relaying*1 }
builder: Builder::new() Builder::new().stack_size($stack)
stack: 300000 1<<20 (1<<24)+1
work:
    move || { $action*3 $result }
    $capture|| { $action*2 $result }
action: say($N); n+=1; a=$item; b.0=$item; b.1.key+=1; show(&a); show(&b.1); show(&n); drop(a); drop(b.0); lock(&m).push($item); show(&lock(&m).pop()); $relaying
    let _v = $item;
    show(&[n; 20000].iter().count());
    assert!(n < 2);
result: () n $item a b.1 ($item,1u128) vec![$item] [n;40] 1.5f32 String::from(\"s\")

part_race:
run_race:
    mute(); let (m, o) = (Arc::new(Mutex::new((0u64, 0u64, Vec::new()))), Arc::new(Mutex::new(Arc::new($item)))); let (x, y) = (Arc::new(AtomicU32::new(0)), Arc::new(AtomicUsize::new(0))); $racing*2 let g = lock(&m); let v: &Vec<Loud> = &g.2; show(&(g.0, g.1, v.len())); show(&(x.load(Ordering::SeqCst), y.load(Ordering::SeqCst)));
racing:
    thread::scope(|s| { let last = Arc::new($item); for t in 0..$threads { let (m, o, x, y, last) = (&m, &o, &x, &y, last.clone()); s.spawn(move || { $rounds }); } if Arc::into_inner(last).is_some() { x.fetch_add(1, $order); } });
    { let last = Arc::new($item); let start = |t: u64| { let (m, o, x, y, last) = (m.clone(), o.clone(), x.clone(), y.clone(), last.clone()); thread::spawn(move || { $rounds }) }; let (g, h, k) = (start(0), start(1), start(2)); join(h); join(k); join(g); }
threads: 2u64 3u64 8u64 40u64
rounds:
    for r in 0..$count { $racing_step*3 } if Arc::into_inner(last).is_some() { x.fetch_add(1, $order); }
count: 1u64 20u64 300u64
racing_step: x.fetch_add(3,$order); y.fetch_add(usize::MAX,$order); lock(&m).2.push($item); *lock(&o)=Arc::new($item); drop(last.clone());
    { let mut g = lock(&m); assert!(g.0 == g.1); g.0 += t + r; g.1 = g.0; }
    { let mut g = lock(&m); let v = lock(&o).clone(); g.2.push((*v).clone()); }
    { lock(&m).2.push($item); let v = lock(&m).2.pop(); assert!(v.is_some()); }
    { let mut v = lock(&o).clone(); Arc::make_mut(&mut v).key = 1; *lock(&o) = v; }
    y.fetch_update($order, $reading, |v| Some(v.wrapping_add(7))).ok();
    loop { let v = y.load($reading); if y.compare_exchange(v, v.wrapping_add(2), $order, $reading).is_ok() { break; } }
    { let v = vec![t; (r * r % 5000) as usize]; assert!(v.iter().all(|w| *w == t)); }
    if r == 0 { let x = Arc::clone(&x); join(thread::spawn(move || x.fetch_add(5, $order))); }
order: $reading Ordering::Release Ordering::AcqRel
reading: Ordering::Relaxed Ordering::Acquire Ordering::SeqCst

part_turns:
    pub use std::sync::Condvar; $waiting*1
waiting:
    pub fn wait<'a, T>(c: &Condvar, g: MutexGuard<'a, T>) -> MutexGuard<'a, T> { c.wait(g).unwrap() }
run_turns:
    let (m, c, n) = (&Mutex::new(0u64), &Condvar::new(), $threads); thread::scope(|s| { for t in 0..n { s.spawn(move || { for _ in 0..$small * 5 { let mut g = lock(m); while *g % n != t { g = wait(c, g); } show(&t); *g += 1; $notifying } }); } }); show(&*lock(m));
notifying: c.notify_all(); drop(g);c.notify_all();

part_atomic:
run_atomic:
    let x = $favorite_atomic::new($number); $atomic_step*8 show(&x.load($reading));
favorite_atomic: AtomicU32 AtomicUsize
number: 0 1 2 !0 !1 1<<31
atomic_step: show(&x.load($reading)); x.store($number,$writing); show(&x.swap($number,$order)); show(&x.$fetching($number,$order)); show(&x.compare_exchange($number,$number,$order,$reading)); show(&x.fetch_update($order,$reading,|v|seen(v).checked_sub($number))); show(&x.into_inner());
writing: Ordering::Relaxed Ordering::Release Ordering::SeqCst
fetching: fetch_add fetch_add fetch_add fetch_sub

part_local:
    access::thread_local! { #[uses(std::alloc::Global)] static A: Loud = loud(1); static N: u32 = note(9, 5); } // twin: thread_local! { static A: Cell<Loud> = Cell::new(loud(1)); static N: Cell<u32> = Cell::new(note(9, 5)); } $nothing*0 $accessor
accessor:
    pub fn a(v: Loud) -> Loud { A.replace(v) } pub fn n(v: u32) -> u32 { N.replace(v) }
run_local:
    show(&n($N)); $local_thread*3 show(&n($N));
local_thread:
    show(&join(thread::spawn({ let v = $item; move || { show(&v); $local_step*3 $item } })));
local_step: show(&n($N)); show(&a($item)); a(a($item)); $local_thread

part_crossing:
    pub struct W<X>(pub X); pub struct U<X>(pub X); $nothing*0 $promise*2 pub trait Hidden {} impl<X> Hidden for W<X> {} pub fn hide<X>(x: X) -> impl Hidden { W(x) }
promise:
    $unsafety impl<X: $marker> $marker for U<X> {}
unsafety: unsafe unsafe unsafe $nothing
marker: Send Sync Send Sync Copy
run_crossing: $crossing*4
crossing:
    { let o = $item; let v = $crosser; if false { join(thread::spawn($capture|| { $crossing_use; })); } }
    { let o = $item; let mut v = $crosser; if false { thread::scope(|s| { s.spawn($capture|| { $crossing_use; }); $crossing_use; }); } }
    { let o = $item; if false { thread::scope(|s| { let mut v = $crosser; s.spawn($capture|| { $crossing_use; }); }); } }
    { let o = $item; if false { join(thread::spawn($capture|| $crosser)); } }
    { let o = $item; if false { thread::scope(|s| { s.spawn(|| $crosser); }); } }
crossing_use: same(&v,&v) same(&v,&v) drop(v) same(&v.0,&v.0) drop(v.0) same(&*v,&*v) v=$crosser
crosser: $item &o Cell::new(1u8) RefCell::new(1u8) std::ptr::null_mut::<u8>() lock(leak(Mutex::new($crosser))) $carrier($crosser) $carrier($crosser) $carrier($crosser) $carrier($crosser) &*leak($crosser) ($crosser,1u8) vec![$crosser] vec![$crosser].into_iter() leak(vec![$crosser]).iter() leak(vec![$crosser]).iter_mut() leak(RefCell::new($crosser)).try_borrow().ok()
    (Box::new($crosser) as Box<dyn Any$object_marker>)
    { let w = $crosser; move || same(&w, &w) }
object_marker: $nothing +Send +Sync +Send+Sync
carrier: Arc::new Arc::new Mutex::new Box::new W U U Some leak hide
";
