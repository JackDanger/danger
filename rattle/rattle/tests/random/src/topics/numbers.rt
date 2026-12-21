// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Arithmetic, casts and methods at the edges of each number type, both at run time and in constants.

pub const RULES: &str = "
part:
    pub type T = $favorite_integer; $nothing*0 pub const A: T = $constant; $nothing*0 pub const fn f(x: T, y: T) -> T { $function_body } $table*1 $item*3
run: $statement*10
statement: show(&$result); show(&$result); show(&$result); show(&$float); $use_constant $use_constant $use_constant
    { let mut x = $integer; x $operator= $integer; show(&x); }
    { let mut x = $integer; x $shift= $amount; show(&x); }
    { let mut x = $float; x $float_operator= $float; show(&x); }
    match $integer { $edge => say($N), $low..=$high => say($N), _ => say($N) }
    match $float { 0.0 => say($N), -1.5..=2.5 => say($N), _ => say($N) }
    drain(($integer$dots$integer)$stepping);
    drain($integer..);
    { let mut r = $integer$dots$integer; show(&(r.next(), r.next_back(), r.contains(&$integer))); $range_end*1 }
    println!(\"{:$radix}\", $integer);
dots: .. ..=
stepping: $nothing .rev() .step_by(3) .skip(2) .step_by(2).take(2) .zip(250u8..)
range_end: show(&r.len()); show(&r); show(&r.next());
radix: $nothing ? x #X #b o +  #034x

favorite_integer: u8 i8 u16 i16 u32 i32 u64 i64 usize isize u128 u128 u128 i128 i128 i128
any_integer: u8 i8 u16 i16 u32 i32 u64 i64 usize isize u128 i128
edge: $edge_of-@favorite_integer
edge_of: 0~ 1~ 1~ 2~ 3~ 7~ 10~ 100~ 127~ ~::MAX ~::MAX ~::MIN
low: 0 1 3 $favorite_integer::MIN
high: 3 100 127 $favorite_integer::MAX
leaf: $leaf_of-@favorite_integer
leaf_of: $edge_of-~ $edge_of-~ $edge_of-~ (!$edge_of-~) (~::MAX/$divisor)
    ($wide as ~)
divisor: 2 3 255
wide: 0x1_0000_0000_0000_0000u128 0xffff_ffff_ffff_ffffu64 0x8000_0000_0000_0000u64 0xfedc_ba98_7654_3210_0123_4567_89ab_cdefu128 0x8000_0080_0000_0000_0000_0000_0000_0001u128 10_000_000_000_000_000_000_000i128 -1i8 -2i64 -0x1_0000_0000_0000_0001i128 0xffff_ffffu32 16777217 9007199254740993i64 'é' true
operator: + - * / % & | ^ & | ^
shift: << >>
amount: $count $count$any_integer $leaf_of-@any_integer
count: 0 1 2 3 5 7 8 31 32 63 64 65 127
integer: $leaf $leaf $leaf $leaf ($integer$shift$amount) (-$integer) $integer.$total_method($integer) $integer.$total_method($integer) $integer.$counted_method($count) $integer.$unary_method()
    ($integer $operator $integer)
    (&$integer $operator &$integer)
    ($leaf_of-@any_integer as $favorite_integer)
    ($float as $favorite_integer)
total_method: wrapping_add wrapping_sub wrapping_mul saturating_add saturating_sub saturating_mul min max div_ceil next_multiple_of rem_euclid div_euclid
counted_method: pow rotate_left rotate_right wrapping_shl wrapping_shr unbounded_shl unbounded_shr
unary_method: wrapping_neg wrapping_abs abs signum swap_bytes reverse_bits
float_query: is_finite is_infinite is_nan
result: $integer.checked_pow($count) $favorite_integer::from_be_bytes($integer.to_le_bytes()) $float.$float_query() $float_leaf.total_cmp(&$float_leaf) $float_leaf.is_sign_negative() $float.copysign($float_leaf) $float.rem_euclid($float) $float.div_euclid($float) $integer $integer $integer.$partial_method($integer) $integer.$partial_method($integer) $integer.$query() $integer.$query() $integer.clamp($integer,$integer) $integer.cmp(&$integer) $integer.checked_shl($count+1) $integer.carrying_add($integer,true) $integer.borrowing_sub($integer,true) $integer.carrying_mul($integer,$integer) $integer.checked_sub_unsigned($leaf_of-u128) $any_integer::try_from($integer).ok() $any_integer::from($integer) $favorite_integer::from_le_bytes($integer.to_le_bytes()) $float.partial_cmp(&$float) $float.is_nan() [$integer,$integer].iter().$total::<$favorite_integer>() [$float;$few].iter().$total::<$favorite_float>()
    ($integer as $any_integer)
    ($integer $comparison $integer)
    ($float $comparison $float)
partial_method: checked_add checked_sub checked_mul checked_div checked_rem checked_div_euclid checked_next_multiple_of is_multiple_of overflowing_add overflowing_sub overflowing_mul abs_diff
query: count_ones leading_zeros trailing_zeros to_le_bytes checked_neg cast_unsigned unsigned_abs is_power_of_two checked_next_power_of_two next_power_of_two cast_signed checked_abs ilog2 ilog10 isqrt is_negative is_positive to_be_bytes
comparison: == != < <= > >=
total: sum product
few: 0 1 3

favorite_float: f32 f64
float_leaf: $digits$favorite_float $digits$favorite_float (-$digits$favorite_float) $favorite_float::$limit
digits: 0.0 0.5 1.0 1.5 2.5 0.1 0.49999999999999994 255.9 256.0 2147483648.0 4294967295.5 8388609.0 4503599627370497.0 9223372036854775808.0 1e19 1.8446744073709552e19 3e38 1e-40 1e-320
limit: MIN MAX MIN_POSITIVE EPSILON NAN INFINITY NEG_INFINITY
float_operator: + - * / %
float: $float_leaf $float_leaf $float.$rounding() $float.$rounding() (-$float) $float.mul_add($float,$float) ($float.min($float)+0.0) ($float.max($float)+0.0) $float.clamp($float,$float) $float.powi(1-$few)
    ($float $float_operator $float)
    ($leaf_of-@any_integer as $favorite_float)
    ($float as f32 as f64 as $favorite_float)
rounding: floor ceil round round_ties_even trunc abs sqrt fract recip to_degrees to_radians

constant: $leaf $leaf $leaf ($constant$shift$amount) (-$constant) (!$constant) [$constant,$constant][$few] ($constant,$constant).1
    ($constant $operator $constant)
    ($constant $operator $constant)
    ($constant as $any_integer as $favorite_integer)
    ($constant_float as $favorite_integer)
    (if $constant $comparison $constant { $constant } else { $constant })
    (match $constant { $low..=$high => $constant, v => v })
    { let mut v = $constant; let mut n = 0; while n < 3 { v $operator= $constant; n += 1; } v }
    (std::mem::$measure::<$measured>() as $favorite_integer)
measure: size_of align_of
measured: $any_integer [$any_integer;3] ($any_integer,$any_integer) char &str &u8 ()
derived: A $constant f(A,$constant)
    (A $operator $constant)
function_body: x y x^y x&!y
    if x $comparison y { x } else { y }
    x $operator y
    x as $any_integer as T
constant_float: $float_leaf (-$constant_float)
    ($constant_float $float_operator $constant_float)
    ($constant as $favorite_float)
    ($constant_float as f32 as $favorite_float)
table:
    pub const B: T = $derived;
    pub static B: [T; 2] = [$derived, $derived];
    pub const B: &[(u8, T)] = &[(1, $derived), (2, $derived)];
    pub const B: Option<(bool, T, &str)> = Some((A $comparison $constant, $derived, \"b\"));
item:
    pub const F: $favorite_float = $constant_float;
    pub const L: usize = ($derived & 7) as usize;
    #[derive(Clone, Copy, PartialEq, PartialOrd)] $representation pub enum E { X = $derived as _, Y, Z = $derived as _ }
    pub struct G<const V: usize>; impl<const V: usize> G<V> { pub const C: usize = V; pub fn get() -> [T; V] { [A; V] } }
    pub trait K { const C: T = $derived; const D: T = $derived; } impl K for u8 {} impl K for i32 { const C: T = $derived; } impl<X: K> K for (X,) { const C: T = $derived; } pub fn read<X: K>(_: X) -> (T, T) { (X::C, X::D) }
    pub const M: [T; 2] = [$derived, $derived]; pub const OWNER: Loud = Loud { key: 1, id: 77 };
representation: $nothing #[repr($favorite_integer)] #[repr($any_integer)]
use_constant: show(&A); show(&B); show(&B); show(&F); show(&[1u8;L]); show(&[1u8;L+1].len()); show(&f($integer,$integer)); show(&(E::X<E::Z)); show(&G::<L>::get()); show(&G::<{L+1}>::get()); show(&G::<L>::C); show(&read(1)); show(&read(((1u8,),))); show(&<(i32,)>::D);
    show(&(E::Y as $any_integer, E::Z as $any_integer));
    show(&const { $constant });
    { const C: $favorite_integer = $constant; show(&C); }
    { const C: $favorite_float = $constant_float; show(&C); }
    { let r: &'static $favorite_integer = &$constant; show(r); }
    match $integer { A => say($N), T::MIN..=A => say($N), _ => say($N) }
    { M[0] = 1; M.reverse(); show(&M); }
    { OWNER; let _ = OWNER; let _v = &OWNER; show(&[OWNER; $few]); }
";
