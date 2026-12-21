// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls of foreign functions with random signatures.
//!
//! A part closes its own module early, and opens a third that defines the functions. Arguments are samples
//! of whatever types the signature has.

pub const RULES: &str = "
part:
    $favorite_feature-~
favorite_feature: $scalars-~ $scalars-~ $scalars-~ $records-~ $records-~ $shimmed-~ $shimmed-~ $opaque-~ $values-~ $values-~ $values-~ $callback-~ $callback-~ $callback-~
run: $caller*3
caller: all(); all(); std::thread::scope(|s|{s.spawn(all);});
    { let (a, x, l) = (sample::<u64>($N), sample::<f64>($N), loud(1)); for i in 0..2 { all(); show(&(a, x, i)); } }
defining:
    $nothing*0 } $nothing*0 pub mod foreign~ { $nothing*0

scalar: $favorite_scalar $any_scalar $any_scalar
favorite_scalar: i8 u8 i16 u16 i32 u32 i64 bool f32 f64 f64
any_scalar: i8 u8 i16 u16 i32 u32 i64 u64 isize usize bool f32 f64
favorite_arity: 2 2 7 7 14
parameters_2:
    a: $~, b: $~
parameters_7:
    $parameters_2-~, c: $~, d: $~, e: $~, f: $~, g: $~
parameters_14:
    $parameters_7-~, h: $~, i: $~, j: $~, k: $~, l: $~, m: $~, n: $~
printed_2: {a:?},{b:?}
printed_7: $printed_2,{c:?},{d:?},{e:?},{f:?},{g:?}
printed_14: $printed_7,{h:?},{i:?},{j:?},{k:?},{l:?},{m:?},{n:?}
widened_2:
    a as i64, b as i64
widened_7:
    $widened_2, c as i64, d as i64, e as i64, f as i64, g as i64
widened_14: $widened_7
arguments_2: $argument,$argument
arguments_7: $arguments_2,$arguments_2,$arguments_2,$argument
arguments_14: $arguments_7,$arguments_7
argument: sample($N) sample($N) sample($N) note($N,sample($N))
arguments: $arguments_@favorite_arity
printing:
    println!(\"$printed_@favorite_arity\");
signature:
    ($scalars_@favorite_arity, z: u64) -> $result_type
scalars_2: $parameters_2-scalar
borrows_2: $parameters_2-borrowed
scalars_7: $parameters_7-scalar
borrows_7: $parameters_7-borrowed
scalars_14: $parameters_14-scalar
borrows_14: $parameters_14-borrowed

scalars:
    unsafe extern \"C\" { $declaration-~@signature; } $nothing*0 pub fn all() { $scalar_call*3 } $defining-~ #[unsafe(no_mangle)] pub extern \"C\" fn f~@signature { $printing println!(\"{:?}\", [$widened_@favorite_arity]); $answer_@favorite_result }
declaration:
    #[link_name = \"f~\"] $safety fn f
safety: safe safe $nothing
favorite_result: number number number number flag unit
result_type: $result_@favorite_result
result_number: i8 u8 i16 u16 i32 u32 u64 f32 f64
result_flag: bool
result_unit: ()
answer_flag: z&256!=0
answer_unit:
answer_number:
    z as _
scalar_call:
    show(&$unsafety { $callee($arguments, sample($N)) });
    show(&($unsafety { $callee($arguments, sample($N)) } as i64));
    show(&($unsafety { $callee($arguments, 0x7700) == $callee($arguments, 0x7700_0000_7700) }));
    show(&(sample::<f64>($N), $unsafety { $callee($arguments, sample($N)) }, sample::<u8>($N)));
unsafety: unsafe unsafe unsafe $nothing
callee: f f f [f][0] note($N,f) Box::new(f)

records:
    @structs $nothing*0 unsafe extern \"C\" { #[link_name = \"f~\"] safe fn g(x: &R, y: &mut R, z: *mut [R; 2], size: usize, align: usize) -> *const Q; } $nothing*0 pub fn all() { $record_call } $defining-~ @structs #[unsafe(no_mangle)] pub unsafe extern \"C\" fn f~(x: &R, y: &mut R, z: *mut [R; 2], size: usize, align: usize) -> *const Q { assert!((size, align) == (size_of::<R>(), align_of::<R>())); println!(\"{x:?}\"); std::mem::swap(y, &mut (*z)[1]); &raw const (*z)[0].q }
structs:
    #[repr($tag)] #[derive(Clone, Copy, Debug)] pub enum E { A = $discriminant, B } #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct Q($field, $field); #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct R { a: $field, b: $field, e: E, q: Q, c: [$field; 3], d: $field }
tag: C u8 i8 i16 u32 i64
discriminant: 0 5 126
field: $scalar $scalar $scalar $scalar $scalar u128 ()
record:
    R { a: sample($N), b: sample($N), e: E::B, q: Q(sample($N), sample($N)), c: [sample($N), sample($N), sample($N)], d: sample($N) }
record_call:
    let (mut y, mut z) = ($record, [$record, $record]); let q = g(&$record, &mut y, &raw mut z, std::mem::size_of::<R>(), std::mem::align_of::<R>()); println!(\"{:?} {y:?} {z:?}\", unsafe { *q });

values:
    @value_types $nothing*0 unsafe extern \"C\" { #[link_name = \"f~\"] safe fn f@passing; } $nothing*0 pub fn all() { $value_call*2 } $defining-~ $sampling @value_types #[unsafe(no_mangle)] pub extern \"C\" fn f~@passing { $printing sample(z) }
callback:
    @value_types $pointer_macro type F = pointer!(@passing); $nothing*0 unsafe extern \"C\" { #[link_name = \"f~\"] safe fn give(f: F); } $nothing*0 extern \"C\" fn f@passing { $printing let _v = vec![loud(1)]; sample(z) } $nothing*0 pub fn all() { $giving*1 $value_call*1 } $defining-~ $sampling @value_types #[unsafe(no_mangle)] pub extern \"C\" fn f~(f: extern \"C\" fn@passing) { $calling_back }
pointer_macro:
    macro_rules! pointer { ((`(`name:ident: `t:ty),*) -> `r:ty) => { extern \"C\" fn(`(`t),*) -> `r }; }
giving: give(f); give([f,f][1]); give(*Box::new(f));
calling_back: $value_call
    let kept: [u64; 6] = std::array::from_fn(|i| sample(std::hint::black_box(i as u64))); for _ in 0..2 { $value_call println!(\"{}\", kept.iter().fold(0, |a, b| a ^ b)); }
sampling:
    extern crate support; use support::{Sample, note, sample};
value_types: $value_type-V$value_type-W
value_type:
    #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct ~($scalar); impl Sample for ~ { fn from_sample(n: u64) -> ~ { ~(sample(n)) } }
    #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct ~($scalar, $member_~); impl Sample for ~ { fn from_sample(n: u64) -> ~ { ~(sample(n), sample(!n)) } }
    #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct ~($member_~, $scalar, $scalar); impl Sample for ~ { fn from_sample(n: u64) -> ~ { ~(sample(n), sample(!n), sample(n / 3)) } }
    #[repr(C)] #[derive(Clone, Copy, Debug)] pub struct ~([$scalar; 3], $scalar); impl Sample for ~ { fn from_sample(n: u64) -> ~ { ~([sample(n), sample(!n), sample(n / 3)], sample(n / 5)) } }
member_V: $scalar
member_W: $scalar $scalar V
passed: $scalar $scalar V V W
passing:
    ($passes_@favorite_arity, z: u64) -> $passed
passes_2: $parameters_2-passed
passes_7: $parameters_7-passed
passes_14: $parameters_14-passed
value_call:
    println!(\"{:?}\", f($arguments, sample($N)));

shimmed:
    #[rust_path = \"foreign::foreign~\"] extern \"Rust\" { fn f@borrowing; } // twin: use foreign::foreign~::f; $nothing*0 pub fn all() { $shimmed_call*2 } $defining-~ pub fn f@borrowing { $printing x.reverse(); *y = !*y; assert!(z % 16 != 0); $shimmed_answer_@favorite_lent }
borrowing:
    <'a>($borrows_@favorite_arity, s: &'a str, t: &'a [u16], x: &mut [$scalar], y: &mut bool, z: u64) -> $lent_@favorite_lent
borrowed: $scalar $scalar $scalar &$scalar &[$scalar] &str
favorite_lent: scalar scalar text slice reference
lent_scalar: $result_type
shimmed_answer_scalar: $answer_@favorite_result
shimmed_answer_text: &s[s.len()..] &s[..2]
shimmed_answer_slice: &t[1..] &[]
shimmed_answer_reference: &t[1]
lent_text:
    &'a str
lent_slice:
    &'a [u16]
lent_reference:
    &'a u16
shimmed_call:
    { let (mut x, mut y) = ([sample($N), sample($N), sample($N)], true); show(&$callee($arguments, \"é,s\", &[1, 2, 3], &mut x[$start..], &mut y, sample($N))); show(&(x, y)); }
start: 0 1 3

opaque:
    #[rust_path = \"foreign::foreign~\"] extern \"Rust\" { type O: Drop + Send; fn make(n: u8) -> O; fn look(o: &O) -> u8; fn bump(o: &mut O); fn merge(a: O, n: u8, b: O) -> O; } // twin: use foreign::foreign~::*; $nothing*0 pub fn all() { let (mut a, mut b) = (make(1), make(2)); $opaque_step*6 } $defining-~ $opaque_type impl Drop for O { fn drop(&mut self) { println!(\"gone {}\", look(self)) } } pub fn merge(a: O, n: u8, _b: O) -> O { make(look(&a) ^ n) }
opaque_type:
    pub struct O; pub fn make(_: u8) -> O { O } pub fn look(_: &O) -> u8 { 0 } pub fn bump(_: &mut O) {}
    #[repr(align($alignment))] pub struct O(u8); pub fn make(n: u8) -> O { O(n) } pub fn look(o: &O) -> u8 { o.0 } pub fn bump(o: &mut O) { o.0 += 1 }
alignment: 1 8 64
held: a b make(3) make(4) merge($held,16,$held) note($N,$held) Some($held).unwrap() (*Box::new($held)) ($held,$held).1 vec![$held,$held].remove(0)
opaque_step: a=$held; b=$held; $held; show(&look(&$held));
    bump(&mut $held);
    let _v = move || look(&$held);
    let _v = (Some($held), [$held, $held], Ok::<_, u8>($held));
    let _v: Box<dyn Any> = Box::new($held);
    std::mem::swap(&mut a, &mut $held);
    std::thread::scope(|s| { s.spawn(|| { $held; }); });
";
