// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which arm a `match` takes, which guards it asks, and what it binds.
//!
//! A case has one type, and tries many values of it. Each type has rules for its name, values and patterns.
//! A pattern's argument says whether it binds `v`.

pub const RULES: &str = "
part:
    $items*1 pub fn choose(mut x: $type_@favorite_type) { match $scrutinee { $arm*6 _ => say($N) } say($N); }
run:
    $call*12
call: choose($value_@favorite_type);
items:
    #[derive(PartialEq)] pub enum E { A, B(u8), C(Loud, bool), D { x: i8, y: Option<Loud> } } pub use E::*; impl Show for E { fn name() -> String { String::new() } } $nothing*0 #[derive(Clone, Copy, PartialEq)] $representation pub enum F { P = $discriminant, Q = 3, R } pub use F::*; impl Show for F { fn name() -> String { String::new() } fn text(v: &F) -> String { (*v as i64).to_string() } } $nothing*0 const ONE: u8 = 1; const TEXT: &str = \"ab\"; const PAIR: (u8, bool) = (1, true); const MAYBE: Option<F> = Some(Q); const BYTES: &[u8] = &[1, 2];
representation: $nothing #[repr(i8)] #[repr(i64)]
discriminant: 0 -1 100
scrutinee: x x x &x &&x *Guard(x) (x,).0
    &mut x
arm:
    $alternatives-plain $guard => say($N),
    $bound_@favorite_type $binding_guard => show(&v),
    $bound_@favorite_type $binding_guard => show(&v),
    $bound_@favorite_type | $bound_@favorite_type $binding_guard => show(&v),
alternatives: $plain_@favorite_type $plain_@favorite_type $plain_@favorite_type|$plain_@favorite_type
guard: $nothing $nothing $nothing
    if note($N, $value_bool)
binding_guard: $nothing $nothing
    if key($N, &v) $comparison 1
    if let Some(_w) = (key($N, &v) $comparison 1).then(|| loud(9))
comparison: == != <
favorite_binding: v v v
    ref v
    ref mut v
    mut v
binding: $favorite_binding

favorite_type: byte signed wide character float text flags choice choice louds louds twice bytes list nested nested result
type_byte: u8
value_byte: 0 1 2 3 127 128 255
plain_byte: _ $value_byte $value_byte ONE u8::MAX 1..=3 2..128 ..2 ..=ONE 128.. ($plain_byte|$plain_byte)
bound_byte: $binding
    $binding @ ($plain_byte)
type_signed: i8
value_signed: 0 1 -1 -128 127
plain_signed: _ $value_signed $value_signed i8::MIN -1..=1 ..0 1.. -128..-1 ($plain_signed|$plain_signed)
bound_signed: $binding
    $binding @ ($plain_signed)
type_wide: i128
value_wide: 0 1 -1 0x1_0000_0000_0000_0000 0x1_0000_0000_0000_0001 -0x1_0000_0000_0000_0000 0xffff_ffff_ffff_ffff i128::MIN i128::MAX
plain_wide: $value_wide $value_wide $value_wide..=$value_wide ..$value_wide $value_wide..
bound_wide:
    $binding @ ($plain_wide)
type_character: char
value_character: 'a' 'b' 'z' '0' char::MAX
plain_character: $value_character 'a'..='y' ..'b' 'z'..
bound_character:
    $binding @ ($plain_character)
type_float: f64
value_float: 0.0 -0.0 1.0 -1.5 f64::INFINITY f64::NAN
plain_float: 0.0 1.0 -1.5 f64::INFINITY 0.0..1.0 ..=-0.0 1.0.. -2.0..0.0
bound_float:
    $binding @ ($plain_float)
type_text: &str
value_text: \"\" \"a\" \"ab\" \"b\"
plain_text: _ $value_text $value_text TEXT ($plain_text|$plain_text)
bound_text: $binding
    $binding @ ($plain_text)
value_bool: true false
plain_bool: _ true false (true|false)
value_flag: None Some(P) Some(Q) Some(R)
plain_flag: _ $value_flag $value_flag MAYBE Some(P|R) Some(_)
type_flags: ((u8,bool),Option<F>,&str)
value_flags: (($value_byte,$value_bool),$value_flag,$value_text)
plain_flags: ($plain_pair,$plain_flag,$plain_text) (..,$plain_text) ($plain_pair,..)
plain_pair: _ PAIR ($plain_byte,$plain_bool) ($plain_pair|$plain_pair)
bound_flags: (($bound_byte,$plain_bool),$plain_flag,$plain_text) ($plain_pair,Some($binding),$plain_text) ($plain_pair,$plain_flag,$bound_text)

value_loud: loud(0) loud(1) loud(2)
plain_loud: _ _ Loud{key:$plain_byte,..}
bound_loud: $binding $binding $binding Loud{key:$bound_byte,..}
    $binding @ $plain_loud
value_maybe: None Some($value_loud) Some($value_loud)
plain_maybe: _ None Some($plain_loud) ($plain_maybe|$plain_maybe)
type_choice: E
value_choice: A B($value_byte) C($value_loud,$value_bool) D{x:$value_signed,y:$value_maybe}
plain_choice: _ A B($plain_byte) C($plain_loud,$plain_bool) C(..) D{x:$plain_signed,..} D{y:$plain_maybe,x:$plain_signed} ($plain_choice|$plain_choice)
bound_choice: C($bound_loud,$plain_bool) D{x:$plain_signed,y:Some($bound_loud)} B($bound_byte) ($bound_choice|$bound_choice)
type_louds: (Loud,Option<Loud>,Loud)
value_louds: ($value_loud,$value_maybe,$value_loud)
plain_louds: ($plain_loud,$plain_maybe,$plain_loud)
bound_louds: ($bound_loud,$plain_maybe,$plain_loud) ($plain_loud,Some($bound_loud),$plain_loud) (..,$bound_loud) ($bound_louds|$bound_louds) $two_louds $two_louds ($two_louds|$two_louds)
two_louds: ($binding,$plain_maybe,_u) (_u,$plain_maybe,$binding) (_u,Some($binding),$plain_loud) ($plain_loud,Some(_u),$binding)
type_twice: (E,E)
value_twice: ($value_choice,$value_choice)
plain_twice: ($plain_choice,$plain_choice)
bound_twice: ($bound_choice,$plain_choice) ($plain_choice,$bound_choice) ($bound_choice,C(_u,_)|D{y:Some(_u),..}) (C(_u,_)|D{y:Some(_u),..},$bound_choice)
type_bytes: &[u8]
value_bytes: &[] &[$value_byte] &[1,2] &[$value_byte,$value_byte] &[$value_byte,$value_byte,$value_byte] b\"ab\"
plain_bytes: [] [..] BYTES b\"ab\" [($plain_byte)] [($plain_byte),..] [..,($plain_byte)] [($plain_byte),($plain_byte)] [($plain_byte),..,($plain_byte)] [_,($plain_byte),..] [..,($plain_byte),_]
bound_bytes: [$bound_byte,..] [..,$bound_byte] [($plain_byte),$bound_byte,..] [$bound_byte,($plain_byte)]
    [($plain_byte), v @ ..]
    [v @ .., ($plain_byte)]
    [_, v @ .., ($plain_byte)]
type_list: [Option<Loud>;3]
value_list: [$value_maybe,$value_maybe,$value_maybe]
plain_list: [$plain_maybe,..] [..,$plain_maybe] [$plain_maybe,$plain_maybe,$plain_maybe]
bound_list: [Some($bound_loud),..] [..,Some($bound_loud)] [$plain_maybe,Some($bound_loud),_]
    [$plain_maybe, $binding @ ..]
type_nested: Option<&(Option<&u8>,&Option<F>)>
value_nested: None Some(&(None,&$value_flag)) Some(&(Some(&$value_byte),&$value_flag)) Some(&(Some(&$value_byte),&$value_flag))
plain_nested: None Some($through(None,$through$plain_flag)) Some($through(Some($through($plain_byte)),$through$plain_flag))
bound_nested: Some($through(Some($through($bound_byte)),$through$plain_flag)) Some($through(_,$through(Some($binding))))
through: $nothing &
type_result: Result<Option<Option<bool>>,Result<Loud,F>>
value_result: Ok(None) Ok(Some(None)) Ok(Some(Some($value_bool))) Err(Ok($value_loud)) Err(Err(P)) Err(Err(R))
plain_result: Ok(_) Ok(None) Ok(Some(None)) Ok(Some(Some($plain_bool))) Ok(None|Some(None)) Err(Ok($plain_loud)) Err(Err(P|Q)) Err(_)
bound_result: Ok($binding) Ok(Some($binding)) Err(Ok($bound_loud)) Err($binding)
";
