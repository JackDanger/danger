// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The grammar of function bodies: moves, borrows, temporaries, patterns, closures and arithmetic.
//!
//! A kind is a short name for a type, and most rules take one as their argument. A variable's name
//! gives its kind. The types are built over `X`, which may be a type parameter.

pub const RULES: &str = "
kind: leaf $any_kind $any_kind $favorite_kind $favorite_kind
any_kind: leaf pair pair mixed either either tuple option boxed array guard object result int int small
favorite_kind: leaf pair mixed either tuple option boxed array guard object result int small
type_leaf: X
type_pair: Pair<X>
type_mixed: Mixed<X>
type_either: Either<X>
type_tuple: (X,Either<X>)
type_option: Option<Pair<X>>
type_boxed: Box<Pair<X>>
type_array: [X;2]
type_guard: Guard<Pair<X>>
type_result: Outcome<X>
type_int: u8
type_small: (Option<u8>,bool)
type_object:
    Box<dyn Object + Drop>

scenario:
    type X = $leaf_type; fn scenario$signature fn start<Y>(input: u32) { show(&scenario$arguments) }
    fn scenario<X: Make + 'static>$signature fn start<X: Make + 'static>(input: u32) { show(&scenario::<X>$arguments) }
    type X = $leaf_type; async fn scenario$signature fn start<Y>(input: u32) { show(&drive($polls, scenario$arguments)) }
    async fn scenario<X: Make + 'static>$signature fn start<X: Make + 'static>(input: u32) { show(&drive($polls, scenario::<X>$arguments)) }
leaf_type: Loud Loud Loud Plain $type $type
signature:
    (input: u32, $pattern-leaf: X, $pattern-@kind: $type_@kind, _: X) -> Outcome<X> { $body }
    (input: u32, _: X, $binding-@kind: $type_@kind, Pair(_, _x): Pair<X>) -> Outcome<X> { $body }
    (input: u32, _a: X, (_, _b): (X, X), _: X) -> Outcome<X> { $body }
arguments: (input,make($N),make($N),make($N))
polls: input input*input 99
scenario_calls:
    start::<Loud>(0); start::<Loud>(1); $scenario_call-2*1 $scenario_call-3*1
scenario_call:
    start::<$type>(~);
body:
    $declare-leaf*1 $declare-pair*1 $declare-either*1 $declare-int*1 $declare-@favorite_kind*1 $declare_any*18 $statement*30 $look*4 $value-result
declare_any:
    $declare-@kind
    let mut ref_@kind = &$made_@kind;
    let mut mut_@kind = &mut $made_@kind;
    $declare-@kind
declare:
    let mut ~0 = $made_~; let mut ~1 = $made_~;
look_at: show(&$place-@kind) eat($place-@kind) ()
look:
    show(&$variable-@kind);
    show(&$place-leaf);
    show(&$place-int);
    show(&ref_@kind);

statement: $look $typed_statement-@kind $typed_statement-@kind $typed_statement-@kind $matching-@kind $matching-@kind $control $closure_statement $borrowing-@kind $favorite_statement $favorite_statement $favorite_statement
favorite_statement: $typed_statement-@kind $matching-@kind $control $closure_statement $borrowing-@kind
    show(&$number-@integer);
typed_statement:
    let mut $variable-~ = $value-~;
    let mut $variable-~: $type_~;
    let $pattern-~ = $scrutinee-~;
    let $pattern-~: $type_~ = $operand-~;
    $place-~ = $value-~;
    $place-~ = $value-~;
    $place-int ^= $value-int;
    { let mut a = [$value-~, $value-~]; let mut i = 0; a[i] = { i = 1; $value-~ }; show(&a[{ i ^= 1; i }]); }
    show(&(@variable-~, { @variable-~ = $value-~; $value-~ }));
    show(&apply(@variable-~, { @variable-~ = $value-~; |x| x }));
    @variable-~ = $new_~;
    eat($value-~);
    eat(@variable-~); @variable-~ = $value-~;
    show(&$operand-~);
    ($value-~);
    show(&[$value-~; 2]);
    Pause(look(&$operand-~, $test)).await;
borrowing:
    let ref_~ = &$operand-~;
    let mut_~ = &mut $operand-~;
    ref_~ = &$place-~;
    mut_~ = &mut $place-~;
    let ref_~: &$type_~ = $pointer-~;
    let mut_~: &mut $type_~ = &mut Guard($pointer-~);
    let slice: &[X] = &$operand-array;
    let slice: &mut [X] = &mut $operand-array;
    unsafe { *(&raw mut $variable-~) = $made_~ }
    let ref_object: &dyn Object = &$operand-~;
    let $untyped_pattern = $extending;
    let $untyped_pattern = $extending;
    $method_probe
    $name_probe
    show(&$operand-~.$method());
untyped_pattern: v$N v$N v$N _ &_ (_,_)
    ref v$N
    (ref v$N, _)
pointer: &$operand-~ &Guard($value-~) &Box::new($value-~) &$pointer-~ Guard($pointer-~).0 ($pointer-~,$made_leaf).0 mut_~ mut_~
    &mut $operand-~
extending: &$operand-@kind &$operand-@kind ($extending,$extending) [$extending] Some($extending) pass($extending) &$extending &*$extending Guard($extending) &($extending).0 &[$extending][0]
    &mut $extending
    unsafe { $extending }
    $label: { $extending }
    Pair::<&X>(&$operand-leaf, $pointer-leaf)
    ($pointer-@kind as &$type_@kind)
    ($pointer-@kind as *const $type_@kind)
    { $statement*1 $extending }
    Either::Named { n: 0, x: $extending }
    ($extending as &dyn Object)
    if $condition { &$operand-@kind } else { &$operand-@kind }
    match $value-int { 0 => &$operand-@kind, _ => &$operand-@kind }
matching:
    match $scrutinee-~ { $arm-~*3 _ => { $statement*1 } }
    match $scrutinee-~ { $arm-~*5 }
    match ($value-~, $value-@kind) { ($pattern-~, $pattern-@kind) $guard => { $look*2 } ($pattern-~, _) | (_, $pattern-@kind) => say($N), _ => say($N) }
    if let $shape_@enum = $scrutinee-@enum { $look*2 $statement*1 } else { $statement*1 }
    if let $pattern-~ = $scrutinee-~ && $condition && let $pattern-@kind = $scrutinee-@kind { $look*2 } else { say($N) }
    let $shape_@enum = $scrutinee-@enum else { say($N); $jump };
    while let $shape_@enum = $scrutinee-@enum { $statement*2 break; }
enum: either either option
arm:
    $pattern-~ $guard => { say($N); $look*2 $statement*1 }
    $shape_~ $guard => show(&$operand-@kind),
    $shape_~ | $shape_~ $guard => say($N),
guard: $nothing $nothing
    if pass($condition)
    if $condition
scrutinee: $operand-~ $operand-~ $operand-~ $operand-~ $operand-~ &$operand-~ $pointer-~
    &mut $operand-~
control:
    if $condition { $statement*2 } else { $statement*2 }
    if $condition { $statement*1 $jump; }
    { $statement*2 show(&$operand-@kind) }
    { let mut i = 0; $label: while look(&$operand-leaf, i < 2) { i += 1; $statement*2 if $condition { $jump; } $statement*1 } }
    $label: { $statement*1 if $condition { $jump; } $statement*1 }
label: 'a 'b
jump: break continue
    break $label
    continue $label
    return $new_result
    return $new_result
condition: $test $test look(&$operand-@kind,$test) !$condition
    ($condition && $condition)
    ($condition || $condition)
    ($condition $logical $condition $logical $condition)
    ($value-int < $value-int)
logical: && || & | ^ == <
test: (input%2==0) (input<2) (input!=1) true

closure_statement:
    let mut $variable-closure = $closure;
    let mut @variable-closure = $closure; @variable-closure();
    $variable-closure();
    once($condition, $closure);
    once($condition, || { let $pattern-@kind = $place-@kind; });
    once($condition, $move || match $scrutinee-@kind { $shape_@kind => say($N), _ => $look_at });
    twice($closure);
    { let mut f: Box<dyn FnMut() + Drop> = Box::new($move || { $statement*2 }); f(); f(); }
    { let f: &dyn Fn() = & $move || { $look*2 }; f(); }
    { let mut f = $move || { int0 ^= 1; show(&int0) }; twice(f); f(); twice(f); }
    { let f: Box<dyn FnOnce(X) -> X + Drop> = Box::new($move |$pattern-leaf| $value-leaf); if $condition { f($value-leaf); } }
    Guard($closure)();
    Box::new($closure)();
    ($move || $closure)()();
    show(&apply($value-@kind, $move |$pattern-@kind| $value-leaf));
    ($move |$pattern-@kind: $type_@kind, _: X| { $statement*2 })($value-@kind, $value-leaf);
closure:
    $move || { $statement*2 }
    $move || $value-@kind
    $move || { $look*2 }
    $move || if let $pattern-@kind = $place-@kind {} else { $look }
    $move || -> Outcome<X> { $statement*2 $value-result }
move: move $nothing

variable: ~0 ~0 ~1
operand: $variable-~ $place-~ $place-~ ($new_~) ($value-~)
place: $variable-~ $variable-~ $variable-~ $part_~ $part_~ $indirect-~
indirect: (*mut_~) (*ref_~) (*Box::new($value-~)) (*Guard($value-~)) ($value-~,$value-@kind).0 ($value-leaf,(1,$value-~),$value-leaf).1.1 [$value-~,$value-~][$index]
    (*pass(&mut $place-~))
index: 0 1 pass(1)
    $value-int as usize % 2
    { $statement*1 1 }
value: $made_~ $new_~ $new_~ $new_~ $place-~ $place-~ $compound-~ $compound-~
compound: pass($value-~) second($value-@kind,$value-~) $operand-~.clone() later($value-leaf,$value-~).await look(&$operand-@kind,$value-~)
    core::mem::replace(&mut $place-~, $value-~)
    (if $condition { $value-~ } else { $value-~ })
    (if $condition { $value-~ } else { $jump })
    ({ $statement*1 $value-~ })
    (match $scrutinee-@kind { $pattern-@kind $guard => $value-~, _ => $value-~ })
    (@label: { if $condition { break @label $value-~; } $value-~ })
    (loop { $statement*1 break $value-~; })
    ($move || $value-~)()

pattern: _ $binding-~ $binding-~ $shape_~ $shape_~ $shape_~ $shape_~ $rare_pattern-~
rare_pattern: &$shape_~
    $binding-~ @ $shape_~
    ($shape_~ | $shape_~)
binding: v$N $variable-~ $variable-~
    mut $variable-~
    ref ref_~
    ref mut mut_~

made_leaf: make::<X>($N)
new_leaf: $made_leaf $made_leaf $made_leaf $made_leaf $made_leaf $value-result?
part_leaf: $operand-pair.0 $operand-pair.1 $operand-mixed.x $operand-tuple.0 $operand-boxed.1 $operand-guard.1 $operand-array[$index] $indexed[$index]
indexed: slice slice Guard($value-array) ($pointer-array)
shape_leaf: _ $binding-leaf $binding-leaf

made_pair: make::<Pair<X>>($N)
new_pair: Pair($value-leaf,$value-leaf)
part_pair: $operand-mixed.y (*$operand-boxed) (*$operand-guard) $operand-guard.0
shape_pair: Pair($pattern-leaf,$pattern-leaf) Pair(..,$pattern-leaf)

made_mixed: make::<Mixed<X>>($N+input)
new_mixed: (Mixed{y:$value-pair,n:$value-int,x:$value-leaf})
part_mixed: $variable-mixed
shape_mixed: Mixed{y:$pattern-pair,x:$pattern-leaf,n:$pattern-int} Mixed{y:$pattern-pair,..} Mixed{x,..}

made_either: make::<Either<X>>($N+input)
new_either: $made_either Either::<X>::Neither Either::One($value-leaf) Either::Both($value-leaf,$value-leaf) (Either::Named{x:$value-leaf,n:$value-int})
part_either: $operand-tuple.1
shape_either: Either::Neither Either::One($pattern-leaf) Either::Both($pattern-leaf,$pattern-leaf) Either::Named{x:$pattern-leaf,n:$pattern-int}
    (Either::One(@binding-leaf) | Either::Both(_, @binding-leaf) | Either::Named { x: @binding-leaf, .. })
    (Either::Both(leaf1, leaf0) | Either::Both(leaf0, leaf1))

made_tuple: make::<$type_tuple>($N+input)
new_tuple: ($value-leaf,$value-either)
part_tuple: $variable-tuple
shape_tuple: ($pattern-leaf,$pattern-either) ($pattern-leaf,$pattern-either) ($pattern-leaf,..)
    ((leaf0, Either::One(leaf1)) | (leaf1, Either::Both(leaf0, _)))

made_option: make::<$type_option>($N+input)
new_option: $made_option Some($value-pair) $place-option.take()
part_option: $variable-option
shape_option: None Some($pattern-pair) Some($pattern-pair)

made_result: make::<Outcome<X>>($N+input)
new_result: $made_result Outcome::<X>::Ok($value-leaf) Err::<X,_>($value-pair)
part_result: $variable-result
shape_result: Ok($pattern-leaf) Err($pattern-pair)
    (Ok(@binding-leaf) | Err(Pair(_, @binding-leaf)))

made_boxed: make::<$type_boxed>($N)
new_boxed: Box::new($value-pair)
part_boxed: $variable-boxed
shape_boxed: _ $binding-boxed

made_array: make::<[X;2]>($N)
new_array: [$value-leaf,$value-leaf]
part_array: $variable-array
shape_array: _ $binding-array

made_guard: make::<$type_guard>($N)
new_guard: Guard($value-pair)
part_guard: $variable-guard
shape_guard: _ $binding-guard Guard($pattern-pair)

made_object:
    (Box::new($made_leaf) as $type_object)
new_object:
    (Box::new($value-@kind) as $type_object)
part_object: $variable-object
shape_object: _ $binding-object

made_int: make::<u8>($N+input)
new_int: $made_int 1u8 2u8
    ($value-int ^ $value-int)
    ({ int0 ^= 1; int0 })
part_int: $operand-mixed.n
shape_int: 0 1 2 3 0..=1 1..=2 2..=255 (0|3) _

made_small: make::<$type_small>($N+input)
new_small: (Some($value-int),$condition) (None::<u8>,$condition)
part_small: $variable-small
shape_small: (None,_) (Some($pattern-int),_) (Some($pattern-int),true) (_,false) (None|Some(0),true)

integer: u8 i8 u16 i32 u32 i64
number: make::<~>($N+input) 3 127 !$number-~
    ((($number-@integer) & 127) as ~)
    ((($number-@integer) as i64 >> 5 & 127) as ~)
    ($condition as ~)
    ((-$Ni64 & 127) as ~)
    $number-~ $operator $number-~
    $number-~ $operator $number-~ $operator $number-~
    -$number-~
    ({ let mut n = $number-~; n $operator= { n $operator= 3; $number-~ }; n })
    ({ if $test { say($N) } *&($number-~) })
    (($number-~) $scale)
    ($number-~) / 2 + ($number-~) % 5 * 3
    (($number-@integer) $comparison ($number-@integer)) as ~
    (match $number-@integer { $range => 1, $range | $range => 2, _ => $number-~ })
operator: ^ & | + - * / % << >>
scale: <<3 >>2 >>7u8 /3 %7 /-3
comparison: < <= > >= == !=
range: 0 3 127 -1 -128..=-2 -5..=5 0..=99 100..=127 128..=255
";
