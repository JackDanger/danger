// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers whose types are open, among impls that could each decide them.
//!
//! A case has one feature, such as `==` or `?`, and a shape for each of its two sides. A shape gives types
//! that differ only in a number, and values that could have any of them.

pub const RULES: &str = "
part:
    $imports*1 $structs*1 $traits*1 $impl_@favorite_feature*4
imports:
    pub use std::{cmp::Ordering, ops::{Add, AddAssign, BitAnd, Deref, Div, Index, Mul, Neg, Not, Range, Rem, Shl, ShlAssign, Shr, Sub}};
structs:
    #[derive(Clone, Copy, Default)] pub struct S; #[derive(Clone, Copy, Default)] pub struct W<X>(pub X); #[derive(Clone, Copy, Default)] pub struct P<X, Y>(pub X, pub Option<Y>); $shows*1
shows:
    impl Show for S { fn name() -> String { String::from(\"S\") } } $nothing*0 impl<X: Show> Show for W<X> { fn name() -> String { X::name() + \" W\" } } $nothing*0 impl<X: Show, Y: Show> Show for P<X, Y> { fn name() -> String { X::name() + &Y::name() } }
traits:
    pub trait With<X = Self> { type Out; fn with($receiver, x: X) -> Self::Out; } pub fn with<A: With<B>, B>(a: A, b: B) -> A::Out { a.with(b) } $nothing*0 pub trait Named: Drop { fn m($receiver) -> u32 { $N } fn make() -> u32 { $N } } $nothing*0 pub trait Other: Drop { fn m($receiver) -> u32 { $N } }
receiver: self &self
run:
    let mut a = 1; let mut b = 2; let mut f = 1.5; $nothing*0 $statement*6 $late*1 show(&(a, b, f));
statement: $use_@favorite_feature $use_@favorite_feature $use_@favorite_feature $use_@favorite_feature $use_@favorite_feature $use_std
late: $nothing $nothing $nothing $nothing
    let _: $number = $variable;
    same(&a, &b);

favorite_feature: equal order operator assign unary index from into question iterate deref with method std std generic generic coerce coerce
favorite_family: integer integer integer integer float
number: $fallback_@favorite_family $fallback_@favorite_family $usual $usual $usual $any_number
usual: $favorite_@favorite_family
fallback_integer: i32
fallback_float: f64
favorite_integer: u8 u8 u32 u64 usize i64 i8 u128
favorite_float: f32
any_number: u8 u16 u32 u64 usize i8 i64 i128 u128 f32 f64 f64 bool char
variable: $variable_@favorite_family
variable_integer: a a b
variable_float: f
open: $plain $plain $plain $plain $plain $plain $plain -$plain !$plain ($open+$open) ($open<<$open) seen($open) seen($open) $typed Default::default()
    (if true { $open } else { $open })
    { $open }
plain: $plain_@favorite_family
plain_integer: a a b 1 1
plain_float: f f 2.5 2.5 1
typed: 1u8 1u32 1u64 1usize 1i32 1i64 1u128 1f32 1f64 1$usual 1$usual 1$usual 1$usual 1$usual 1$usual

favorite_left: unit wrap wrap pair pair borrowed number
favorite_right: number number number wrap pair unit reference option tuple array vector range boxed $favorite_left $favorite_left $favorite_left
left_type: $type_@favorite_left
right_type: $type_@favorite_right
left: $value_@favorite_left $value_@favorite_left $fixed_@favorite_left
right: $value_@favorite_right
type_number: $number
type_unit: S
type_wrap: W<$number>
type_pair: P<$number,bool> P<$number,bool> P<$number,bool> P<$number,$number>
type_option: Option<$number>
type_tuple: ($number,$number)
type_array: [$number;2]
type_vector: Vec<$number>
type_range: Range<$number>
type_boxed: Box<$number>
type_reference:
    &'static $number
type_borrowed:
    &'static W<$number>
value_number: ($open)
value_unit: S
value_wrap: W($open)
value_pair: P($open,None) P($open,None) P($open,Some(true)) P($open,Some($open))
value_option: Some($open)
value_tuple: ($open,$open)
value_array: [$open,$open]
value_vector: vec![$open]
value_range: ($open..$open)
value_boxed: Box::new($open)
value_reference: (&1) (&2.5)
value_borrowed: (&W(1)) (&W(2.5))
fixed_number: $typed
fixed_unit: S
fixed_wrap: W($typed)
fixed_pair: P($typed,Some(true))
fixed_borrowed: (&W($typed))
body:
    { say($N); Default::default() }
keep: show_value( show_value( show_value( $variable=( $variable+=( same(&$right,& same(&$open,&
    let _: $number = seen(
    let _: $right_type = (

impl_equal:
    impl PartialEq for $left_type { fn eq(&self, _: &Self) -> bool $body }
use_equal:
    show(&($left $equality $left));
    show(&(@around($left) $equality @around($left)));
    show(&([$left] == [$left]));
    show(&(vec![$left] == [$left]));
    show(&(($left, $open) == ($left, $open)));
    show(&$left.eq(&$left));
    show(&[$left].contains(&$left));
equality: == == !=
around: & Some Box::new &&
impl_order:
    impl PartialEq for @left_type { fn eq(&self, _: &Self) -> bool $body } impl PartialOrd for @left_type { fn partial_cmp(&self, _: &Self) -> Option<Ordering> $body }
use_order:
    show(&($left $ordering $left));
    show(&(@around($left) $ordering @around($left)));
    show(&$left.partial_cmp(&$left));
ordering: < <= > >=
impl_operator:
    impl Add<@right_type> for $left_type { type Output = $output; fn add(self, _: @right_type) -> Self::Output $body }
    impl Add<@right_type> for $left_type { type Output = $output; fn add(self, _: @right_type) -> Self::Output $body }
    impl Add<@left_type> for $number { type Output = $output; fn add(self, _: @left_type) -> Self::Output $body }
    impl Shl<@right_type> for $left_type { type Output = $output; fn shl(self, _: @right_type) -> Self::Output $body }
    impl<X: Add<Y>, Y> Add<Y> for W<X> { type Output = X::Output; fn add(self, y: Y) -> X::Output { say($N); self.0 + y } }
output: $number $number $number W<$number> $left_type
use_operator:
    $keep$left + $right);
    $keep$left + $right + $right);
    $keep$open + $left);
    $keep$left << $right);
    $keep$left.add($right));
    $keep Add::add($left, $right));
impl_assign:
    impl AddAssign<@right_type> for $left_type { fn add_assign(&mut self, _: @right_type) $body }
    impl AddAssign<@left_type> for $number { fn add_assign(&mut self, _: @left_type) $body }
use_assign:
    let mut x = $left; x += $right; show(&x);
    *note($N, &mut $left) += note($N, $right);
    *note($N, &mut $variable) += note($N, $left);
    *note($N, &mut $variable) += note($N, $open);
    $left.add_assign($right);
impl_unary:
    impl Neg for $left_type { type Output = $output; fn neg(self) -> Self::Output $body }
    impl Not for $left_type { type Output = $output; fn not(self) -> Self::Output $body }
use_unary:
    $keep -$left);
    $keep !$left);
    $keep$left.neg());
    $keep$left.not());
impl_index:
    impl Index<@right_type> for $left_type { type Output = @number; fn index(&self, _: @right_type) -> &@number { say($N); Box::leak(Box::new(Default::default())) } }
    impl Deref for $left_type { type Target = Vec<@number>; fn deref(&self) -> &Vec<@number> { say($N); Box::leak(Box::new(vec![Default::default(); 9])) } }
    impl Index<@left_type> for $indexed { type Output = u16; fn index(&self, _: @left_type) -> &u16 { say($N); &7 } }
indexed: Vec<$number> [$number;3]
use_index:
    $keep$left[$right]);
    $keep(&$left)[$open]);
    $keep vec![$open; 3][$left]);
    $keep[$open; 3][$left]);
impl_from:
    impl From<@right_type> for $left_type { fn from(_: @right_type) -> Self $body }
    impl From<@left_type> for $right_type { fn from(_: @left_type) -> Self $body }
    impl TryFrom<@right_type> for $left_type { type Error = $number; fn try_from(_: @right_type) -> Result<Self, Self::Error> { Err($body) } }
use_from:
    $keep$left.into());
    $keep From::from($left));
    show(&<$left_type>::from($right));
    show(&<$left_type>::try_from($right).is_ok());
    let mut x = $left; x = $right.into(); show(&x);
    let mut x = $right; x = $left.into(); show(&x);
    let mut x = $left; if let Ok(y) = $right.try_into() { x = y; } show(&x);
    let x: $left_type = $right.into(); show(&x);
impl_into: $impl_from
    impl Into<@right_type> for $left_type { fn into(self) -> @right_type $body }
use_into: $use_from
impl_question: $impl_from
use_question:
    show(&(|| -> Result<(), $left_type> { Err($right)?; Ok(()) })());
    show(&(|| -> Result<(), $right_type> { Err($left)?; Ok(()) })());
    show(&(|| { Err($right)?; if true { return Err($left); } Ok($open) })());
    show(&(|| { if false { return Err($right); } Err($left)?; Ok($open) })());
    show(&(|| -> Option<$number> { Some(Some($open)? + $open) })());
impl_iterate:
    impl Iterator for $left_type { type Item = $number; fn next(&mut self) -> Option<Self::Item> $body }
    impl IntoIterator for $left_type { type Item = @number; type IntoIter = std::option::IntoIter<@number>; fn into_iter(self) -> Self::IntoIter { Some($body).into_iter() } }
use_iterate:
    for x in $left { $keep x); }
    for x in &$left { $keep x); }
    for _ in $left {}
    show(&$left.into_iter().next());
    for x in ($open..3).chain($left) { show(&x); }
    let mut v = vec![$open]; v.extend($left); show(&v);
impl_deref: $impl_method
    impl Deref for $left_type { type Target = @right_type; fn deref(&self) -> &@right_type { Box::leak(Box::new($body)) } }
use_deref: $use_method
    $keep *$left);
    same(&$right, &$left);
    let x: &$right_type = &$left; show(x);
impl_with:
    impl With<@right_type> for $left_type { type Out = $output; fn with(self, _: @right_type) -> Self::Out $body }
    impl With<@right_type> for $left_type { type Out = $output; fn with(&self, _: @right_type) -> Self::Out $body }
use_with:
    $keep$left.with($right));
    $keep with($left, $right));
    $keep with(with($left, $right), $right));
    $keep Some($right).map(|x| with($left, x)).unwrap());
impl_method:
    impl $method_trait for $left_type { fn make() -> u32 { $N } }
    impl Named for $left_type { fn m($receiver) -> u32 { $N } }
    impl $method_trait for $right_type { fn m($receiver) -> u32 { $N } }
    impl $method_trait for &$left_type { fn m($receiver) -> u32 { $N } }
    impl $left_type { pub fn m($receiver) -> u32 { $N } }
    impl<X: $bound> $method_trait for W<X> {}
    impl<X: $bound> $method_trait for X {}
    impl<X: $bound> W<X> { pub fn m($receiver) -> u32 { $N } }
method_trait: Named Other
bound: Copy Ord Drop Named Other Into<$number> PartialEq
use_method:
    show(&$left.m());
    show(&$right.m());
    let x = $left; show(&x.m()); let _: $left_type = x;
    let x = $left; show(&(&x).m()); show(&x);

impl_generic: $impl_method $impl_from $generic $generic
generic:
    pub fn g<X: Show + Copy + $assumed + $assumed>(mut x: X) where $clause { let mut a = 1; let mut b = 2; let mut f = 1.5; $generic_use*12 show(&(a, b, f)); }
    pub fn g(mut x: impl Show + Copy + $assumed) { let mut a = 1; let mut b = 2; let mut f = 1.5; $generic_use*12 show(&(a, b, f)); }
assumed: Named Other Ord Default Add Add<Output=X> Add<$number,Output=$number> AddAssign AddAssign<$number> PartialEq PartialOrd From<$number> Into<$number> TryFrom<$number> TryInto<$number> Neg<Output=X> std::iter::Sum<$number>
clause: $nothing $nothing $number:From<X> $number:Into<X> $number:Add<X> $number:$assumed W<X>:$assumed
generic_use: $use_std $use_std $use_method
    $keep$unknown + $unknown);
    $keep$unknown $ordering $unknown);
    $keep$unknown == $unknown);
    $keep$unknown.into());
    $keep$unknown.try_into().ok().unwrap_or($open));
    $keep From::from($unknown));
    $keep X::from($unknown));
    $keep X::try_from($unknown).is_ok());
    $keep$unknown.m());
    $keep W($unknown).m());
    $keep[$unknown].into_iter().sum::<X>());
    *note($N, &mut x) += note($N, $unknown);
    show(&(|| -> Result<(), X> { Err($unknown)?; Ok(()) })());
unknown: x x ($plain) ($plain) ($typed) (&x)
use_generic: g($plain); g($typed); g($left);

impl_coerce: $nothing
use_coerce:
    let _: $pointer_type = $joined;
    show(&$joined);
    show(&[$pointer, $pointer]);
    show(&vec![$pointer, $joined]);
    show(&($pointer == $pointer));
    show_value::<Option<$pointer_type>>(seen(Some($joined)));
    show_value::<Vec<$pointer_type>>(vec![$joined]);
    show_value::<($pointer_type,)>(($joined,));
    show(&Some($pointer).unwrap_or($joined));
    show(&Some(1).map_or($pointer, |_| $pointer));
    let mut r = None; r = Some(match a > 0 { true => { same(&r, &Some($pointer)); $pointer } false => $joined }); show(&r);
    let mut r = None; r = Some(match a < 0 { true => { same(&r, &Some($pointer)); $pointer } false => $joined }); show(&r);
    let mut r = $pointer; r = $joined; show(&r);
    show(&(|| { if a < 0 { return $pointer; } $joined })());
    show(&(|| -> Option<$pointer_type> { Some(Some($pointer)?) })());
joined: $pointer seen($joined) seen($joined) &$joined
    (if a $ordering 0 { $joined } else { $joined })
    (match a { 0 => $joined, 1 => $joined, _ => $joined })
    (loop { if a $ordering 0 { break $joined; } break $joined; })
    ($joined as $pointer_type)
favorite_pointee: text slice number
pointer: $pointer_@favorite_pointee $pointer_@favorite_pointee seen($pointer_@favorite_pointee) &*leak($pointer_@favorite_pointee)
pointer_type: $to_@favorite_pointee $to_@favorite_pointee $to_@favorite_pointee &_ &$to_@favorite_pointee
to_text: &str &str &String
pointer_text: \"a\" \"a\" &*leak(String::new()) leak(String::new()) &*leak(Box::new(String::new())) &*leak(Guard(String::new())) &\"ab\"[1..] &*\"a\"
to_slice: &[u8] &[_] &[u8] &[u8;1] &Vec<u8>
pointer_slice: &[1] &[1u8] &[1,2] &[1][..] &[1u8][..] b\"a\" &*leak(vec![1]) leak(vec![1]) leak([1]) &*leak(Guard(vec![1])) leak([1]).split_at_mut(1).0
to_number: &u8
pointer_number: &1 &1u8 &&1u8 leak(1) &*leak(Box::new(1)) &*leak(Guard(1))

impl_std: $nothing
use_std:
    $keep$computed);
    $keep$computed);
    $keep$computed);
    $keep$computed);
    $keep$computed);
    $keep($computed) as $number);
    $variable $arithmetic= $operand;
    $typed.$assigning($operand);
    for i in ($operand$dots$operand).take(9) { $keep i); }
    match $open { 0..=3 => say($N), $typed => say($N), _ => say($N) }
    let mut v = Vec::new(); v.push($open); v.extend([$operand]); show(&v);
    let g = |x| x $arithmetic $operand; $keep g($operand));
operand: $open $open $open $typed $typed &$open &$typed ($computed)
arithmetic: + - * / % & | ^ << >>
assigning: add_assign shl_assign
dots: .. ..=
computed:
    $operand $arithmetic $operand
    $operand $arithmetic $operand
    $operand $ordering $operand
    $operand == $operand
    ($operand).$binary_method($operand)
    ($operand).$binary_method($operand)
    $binary_function($operand, $operand)
    ($operand).$unary_method()
    <$number>::from($operand)
    <$number>::try_from($operand).ok().unwrap_or_default()
    ($operand).try_into().ok().unwrap_or($open)
    \"1\".parse().ok().unwrap_or($open)
    $operand as $number
    [7, 8, 9][$open]
    [7, 8, 9].get($open).is_some()
    [$operand, $operand].$walk().$total
    ($open$dots$operand).take(9).$total
    ($open$dots$operand).contains(&$operand)
    Vec::from([$operand])
    Some($operand).map_or($open, |x| x $arithmetic $operand)
    format!(\"{:?} {:2`}\", $operand, $open, $plain % 9)
binary_method: add sub mul div rem shl shr bitand min max eq lt cmp partial_cmp pow wrapping_add
binary_function: Add::add Mul::mul Shl::shl Shr::shr BitAnd::bitand Ord::max std::cmp::min PartialEq::eq
unary_method: neg not into clone to_owned to_string
walk: iter into_iter
total: sum() sum::<$number>() product::<$number>() len() rev().next() max() fold($open,|x,y|x+y) collect::<Vec<_>>() collect::<Vec<$number>>() map(<$number>::from).last()
";
