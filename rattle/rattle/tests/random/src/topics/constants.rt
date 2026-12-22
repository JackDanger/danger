// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Const parameters of each type, their defaults and inference, and impls that they choose.

pub const RULES: &str = "
part:
    pub type T = $favorite_type; pub const K: T = $value; $nothing*0 pub struct S<const N: T$default, const M: usize = 2>(pub [Loud; M]); $nothing*0 pub fn make<const N: T, const M: usize>() -> S<N, M> { S(std::array::from_fn(|_| loud(1))) } $nothing*0 pub trait A<const N: T> { $nothing*0 const C: T = N; $nothing*0 fn a(&self) -> (T, u32) { (N, $N) } } pub trait B { fn b(&self) -> u32; } $impl*5 pub fn h<const N: T>() { show(&N) } $function-g*1 $function-f*1
favorite_type: usize usize u8 u8 i8 i8 i64 i64 bool bool char char u128 i128
value: $value_@favorite_type
value_usize: 0 1 3 usize::MAX
value_u8: 0 1 255
value_i8: 0 -1 -128 127
value_i64: 0 -1 i64::MIN 1<<32
value_u128: 0 1 1<<64 u128::MAX
value_i128: 0 -1 1<<64 i128::MIN
value_bool: true false
value_char: 'a' '\\0' char::MAX
argument: {$value} {$value} {$value} $value K {K}
length: 0 1 2 {1+2}
default: $nothing ={$value} =K
impl:
    impl<const N: T, const M: usize> A<N> for S<N, M> {}
    impl A<$argument> for u8 { fn a(&self) -> (T, u32) { ($value, $N) } }
    impl<const N: T> A<N> for u16 {}
    impl<const M: usize> B for S<$argument, M> { fn b(&self) -> u32 { show(&M); $N } }
    impl<const N: T> B for S<N, $length> { fn b(&self) -> u32 { show(&N); $N } }
    impl<const M: usize> S<$argument, M> { pub fn b(&self) -> u32 { $N } }
    impl<const N: T, const M: usize> S<N, M> { pub const D: (T, usize) = (N, M + 1); pub fn n(&self) -> T { N } }
function:
    pub fn ~<const N: T, const M: usize>() { $use-parameter*6 $below_~*1 }
below_g:
below_f: g::<$parameter,$parameter_length>();
parameter: N N N {N} $argument
parameter_length: M M $length
argument_length: $length
run:
    f::<$argument,$length>(); $nothing*0 f::<$argument,$length>(); $use-argument*4
use: h::<$~>(); show(&make::<$~,$~_length>().$method()); show(&make::<$~,$~_length>().$method()); show(&S::<$~,$~_length>::D); show(&A::<$~>::a(&1$small_type)); show(&[7u8;$~_length]); show(&std::mem::size_of::<S<$~,$~_length>>());
    show(&(|| -> T { $~ })());
    show(&<$small_type as A<$~>>::C);
    { let v: S<$~> = make(); show(&v.$method()); }
    { let v: S = make(); show(&v.$method()); }
    { let mut v = make(); v = make::<$~, $~_length>(); show(&v.$method()); }
    { let v = make::<$~, _>(); let _: &[Loud; $~_length] = &v.0; show(&v.$method()); }
    show(&(&make::<@~, $~_length>() as &dyn A<@~>).a());
    show(&(Box::new(make::<$~, $~_length>()) as Box<dyn B>).b());
    { let p: fn() = h::<$~>; p(); }
    { let v: T = $~; show(&(v < $value, v as i128, matches!(v, K))); }
method: a b b n
small_type: u8 u16
";
