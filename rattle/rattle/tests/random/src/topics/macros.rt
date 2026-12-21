// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `macro_rules!`: which rule matches, what a fragment means where it lands, hygiene and scope.

pub const RULES: &str = "
part:
    $part_@favorite_feature $exported-~*1
run:
    all(); $nothing*0 { let a = $N; fn own() -> u32 { $N } struct Option; $nothing*0 show(&crate::exported~!(a, $exported_argument)); $nothing*0 }
exported:
    pub fn own() -> u32 { $N } #[macro_export] macro_rules! exported~ { () => { $N }; (`i:ident, `e:expr) => {{ let a = $N; $exported_value-~ + 10000 * $exported_value-~ }}; }
exported_argument: a own() self::own() format!(\"{a}\").len().try_into().unwrap_or(0u32)
exported_value: a `i `e own() self::own() `crate::part~::own() `crate::exported~!() (|`i:u32|`e)(1)
favorite_feature: matching matching splicing splicing hygiene hygiene scope repeating items

part_matching:
    macro_rules! one { (`x:tt) => { 1 }; } macro_rules! m { $rule*5 (`(`rest:tt)*) => { say($N) }; } $nothing*0 $forwarder*1 pub fn all() { $matching_call*6 }
rule:
    ($matcher) => { say($N) };
    ($matcher) => { say($N) };
    (`x:$fragment `($separator `(`rest:tt)*)?) => { show(&($N, 0 `(`(+ one!(`rest))*)?)) };
    (`x:$short_fragment `(`rest:tt)*) => { show(&($N, 0 `(+ one!(`rest))*)) };
matcher: $element-x $element-x $element-x $element-x $input
    $element-x $separator $element-y
    $token $element-x
    `x:$short_fragment $element-y
element: `~:$fragment `~:$fragment `~:$fragment `~:$favorite_fragment `(`~:$fragment)$separator$many `(`~:$short_fragment)$many `(`~:$fragment)? ($element-~) [$element-~] $token
many: * +
separator: , , ; =>
fragment: expr expr ty pat pat_param path stmt block item meta vis $short_fragment $short_fragment $short_fragment
favorite_fragment: expr expr ty pat pat_param path stmt block item meta tt ident literal lifetime vis
short_fragment: tt tt ident literal lifetime
token: a b 1 - & && | || < << > >> :: .. ..= _ mut self true 'a ! = # . ? *
input: $sample_@favorite_fragment $sample_@favorite_fragment $sample_@fragment $token
    $input $separator $input
    $token $input
    $input $token
sample_tt: $token (a) [a,b] {} () ... -> <- <<= 1.0.1 a.0.1
sample_ident: a b self Self crate fn async union dyn ghost spec pin own requires ensures final finally
sample_literal: 1 -1 1u8 1.5 -1.5 1e3 true 'c' b'c' \"s\" b\"s\" r\"s\" 0x1f 1. 1_f32
sample_lifetime: 'a 'static '_
sample_path: a a::b ::a a<b> a::<b> a::b<c<d>> Fn(a)->b self::a
sample_ty: $sample_path &a &&a [a;1] [a] (a) (a,b) () _ ! fn(a)->b <a>::b a!() a+b
    dyn a + b
    *const a
    &'a mut a
    impl a
sample_expr: a $sample_literal a+b a<b a|b -a !a &a *a (a) a.b a(b) a[b] a? a..b .. ||a a=b [a;1] _ a::b a!() a{b} {a} break <a>::b
    a as b
    const { 1 }
    if a { b } else { a }
    'a: loop {}
    { a } - 1
sample_pat_param: a _ $sample_literal &a (a,b) [a,..] a(b) a{b} 1..=2 .. a::b a!()
    ref mut a
    a @ 1
sample_pat: $sample_pat_param $sample_pat_param|$sample_pat_param |a
sample_stmt: $sample_expr $sample_item
    let a = 1
sample_block: {} {a} {a;b}
sample_item:
    fn a() {}
    struct a;
    pub const a: b = 1;
    #[a] use a::b;
sample_meta: a a(b) a=\"s\" a::b
sample_vis: pub pub(crate) pub(a)
forwarder:
    macro_rules! f { (`x:$favorite_fragment) => { m!($forwarded) }; (`(`x:tt)*) => { m!(`(`x)*) }; }
forwarded: `x `x `x `x `x -`x (`x) &`x `x,`x `x::a `x<a> `x(a) `x|a `x+a `x!()
matching_call: m!($input); f!($input); f!($sample_@favorite_fragment);

part_splicing:
    pub struct S<X>(pub X); pub const K: i32 = 3; pub fn twice(x: i32) -> i32 { x * 2 } $splice*1
begin:
    $nothing*0 pub fn all() { let mut a = 2; let mut l = loud(1); $nothing*0
end:
    $nothing*0 show(&a); $nothing*0 show(&l); $nothing*0 }
splice:
    macro_rules! m { (`x:$expression_fragment) => { $template }; } $begin show(&($around_call)); $end
    macro_rules! m { (`(`x:tt)*) => { $template }; } $begin show(&($around_call)); $end
    macro_rules! m { (`x:expr) => { $template }; } macro_rules! n { (`x:$expression_fragment) => { m!($template) }; } $begin show(&n!($argument)); $end
    macro_rules! m { (`x:expr) => { $statement_template }; } $begin $statement_call*1 say($N); $end
    macro_rules! m { (`x:stmt) => { $stmt_template }; } $begin m!($stmt); $nothing*0 show(&a); $end
    macro_rules! m { (`x:$pattern_fragment) => { for v in [$subjects_@favorite_subject] { match v { $pattern_template_@favorite_subject => say($N), _ => say($N) } } }; } $begin m!($pattern); $end
    macro_rules! p { () => { $pattern }; } macro_rules! m { (`x:pat) => { for v in [$subjects_@favorite_subject] { match v { $pattern_template_@favorite_subject => say($N), _ => say($N) } } }; } $begin m!(p!()); $end
    macro_rules! p { () => { $pattern }; } $begin for v in [$subjects_@favorite_subject] { show(&matches!(v, $called_pattern)); } $end
    macro_rules! m { (`x:$type_fragment) => { $type_template }; } $begin show(&m!($type)); $end
    macro_rules! m { (`x:$name_fragment) => { $name_template }; } $begin show(&m!($name)); $end
    $begin $assertion $end
expression_fragment: expr expr expr tt literal block stmt
template: 3*$hole -$hole 10-$hole $hole.pow(2) $hole.abs() !$hole $hole<3 $hole+$hole &$hole $hole..7 [$hole;2] twice($hole) (||$hole)() $hole<<1
    $hole as u8
    if $hole == 3 { 1 } else { 2 }
    { $hole - 1 }
    { $hole += 1; 0 }
    match $hole { ref v => *v }
hole: `x `x `x `(`x)*
argument: a a+1 a-1 -3i32 -3 a|4 (a+1) {a+1} note($N,a) a<<1 K -a *&a
    a as i8
    if a > 1 { 5i32 } else { 6 }
    { a += 1; a }
    match a { _ => 3i32 }
around_call: m!($argument) m!($argument)*2 -m!($argument) 20-m![$argument] m!{$argument}.clone() {m!($argument)-1} {m!{$argument}-1} m!(m!($argument))
statement_template: `x `x; `x; {`x} {`x;} (`x); &`x; `x.key `x.key; show(&`x) show(&`x); `x;`x; `x=loud(2)
    let _ = `x;
    let _v = `x;
    let _v = &`x;
    let _v = (`x, 1);
    let ref _v = `x;
    let _v = `x; say($N)
    match `x { _ => say($N) }
    if let Some(_) = Some(&`x) { say($N) }
    let _v = || { `x; };
statement_call: m!($owner); m!($owner); m!{$owner} m![$owner]; {m!($owner)}; {m!{$owner}}; m!($owner).key;
    let _ = m!($owner);
    let _v = m!($owner);
    let _v = &m!($owner);
    if a > 1 { m!($owner) } else { m!($owner) };
owner: l loud(2) &loud(2) Guard(loud(2)).0 *Guard(loud(2)) &loud(2).key l.clone() (&loud(2),) Some(&loud(2)) S(&loud(2))
stmt_template: `x `x; `x;show(&a); {`x} `x;`x
stmt: a+=1 loud(2) l
    let a = a + 5
    let _v = loud(2)
    let _ = l
pattern_fragment: pat pat pat_param tt literal expr ident path
favorite_subject: number number reference slice slice tuple
subjects_number: -1,1,2,3
subjects_reference: &1,&2,&3
subjects_slice: &[1][..],&[1,2],&[1,2,3] &[(1,)][..],&[(1,),(2,)],&[(1,),(2,),(3,)]
subjects_tuple: (1,2,3),(3,2,1) (1,(2,3)),(3,(2,1))
pattern_template_number: `x `x|3 `x..=2 ..`x (`x)
    _w @ `x
    `x if a > 1
pattern_template_reference: `x &`x &(`x)
pattern_template_slice: [`x] [_,`x] [`x,..] [`x,_] [(`x)] [_,(`x)]
    [_, _w @ `x]
pattern_template_tuple: (`x) (1,`x) (`x,1) (`x,..) (_,(`x)) (`x,)
called_pattern: p!() &p!() [p!()] [_,p!()] (p!()) (1,p!()) p!()|3 [(p!())]
pattern: 1 -1 1|2 _ a K .. .. 1..=2 (..) (1|2)
type_fragment: ty ty tt ident path
type: u8 i64 f32 (u8) Vec<u8> (u8,i8) Option<u8> String
type_template: <`x>::default() `x::default() `x::MAX Vec::<`x>::new() std::mem::size_of::<(`x)>().min(8)
    300 as `x
    (3 as `x < 4 as `x)
    (3 as `x << 2)
name_fragment: ident tt path expr ty literal
name: a K twice S Some key 0 l.key self::K Some::<u8> |v|v+1
name_template: `x `x(1) `x(1).0 l.`x (5,6).`x ((5,6),7).`x.`x format!(\"{}\",`x) format!(\"{a}\",`x=9) format!(\"{a}{}\",`x)
    { let `x = 8; a }
    match 4 { `x => 1, _ => 2 }
assertion:
    $assert_comparison!($compared, $compared$message);
    $assert!($compared == $compared$message);
    show(&matches!($owner, $matched));
    show(&vec![note($N, $owner); note($N, 2)]);
assert: assert debug_assert
assert_comparison: assert_eq assert_ne debug_assert_eq
compared: l loud(1) loud(2) *Guard(loud(1)) loud(1).key
message: $nothing , ,\"{}\",loud(3)
matched: _ _v Loud{key:1|2,..}
    ref v if key($N, v) > 1

part_hygiene:
    pub fn c() -> u32 { $N } $nothing*0 $definition-m*1 $definition-n*1 pub fn all() { let mut a = $N; let mut b = $N; let start = $N; $plain*7 }
variable: a a b
macro: m n
definition:
    macro_rules! ~ { (`i:ident, `e:expr) => { $own*1 $written*4 }; }
    macro_rules! ~ { (`i:$binder_fragment, `e:expr) => { { $own*1 $written*4 } }; }
    macro_rules! define { (`o:ident, `d:ident) => { macro_rules! `d { (`i:ident, `e:expr) => { let mut `o = $N; $own*1 $written*2 $outer*1 $written*2 }; } }; } define!($variable, ~);
own:
    let mut a = $N; let mut b = $N;
binder_fragment, `e:expr) => { { $written*4 } }; }
    macro_rules! define { (`o:ident, `d:ident) => { let mut $variable = $N; macro_rules! `d { (`i:ident, `e:expr) => { $written*2 $outer*1 $written*2 }; } }; } define!($variable, ~);
binder_fragment: ident tt
outer: show(&`o);
    let mut `o = $N;
written_name: `i `i $variable $variable
written_value: `e `e `e $written_name $written_name $N c()
written: show(&$written_value); show(&$written_value); $written_name+=1000; println!(\"{$variable}\"); println!(\"{}\",$written_value);
    let mut $written_name = $written_value + 10000;
    let mut $written_name = $N;
    let ($written_name, $written_name) = ($N, $N);
    let c = || $N;
    show(&(|$written_name: u32| $written_value)($N));
    for $written_name in [$N] { show(&$written_value); }
    match $N { $written_name => show(&$written_value), _ => {} }
    'x: for _ in 0..2 { say($N); `e; say($N); }
    for _ in 0..2 { `e; say($N); }
    m!($written_name, $written_value);
    println!(\"{a} {}\", $written_value, $written_name = $N);
    { let std::ops::Range { start, end: _ } = $N..0; let end = `e; show(&std::ops::Range { start, end }); }
plain: $macro_call $macro_call $macro_call show(&$variable);
    let mut $variable = $N;
    let c = || $N;
    let start = $N;
    'x: for $variable in [$N, $N] { $plain*2 say($N); }
    { fn c() -> u32 { $N } $plain*2 }
    (|| { $plain*2 })();
macro_call:
    $macro!($variable, $plain_value);
plain_value: $variable $variable $variable $N c() start
    { let $variable = $N; $variable }
    if true { break 'x } else { 0 }
    if true { continue } else { 0 }
    { println!(\"{$variable}\"); 0 }

part_scope:
    $scoped_definition*1 $scoped*6 pub fn all() { $scoped_call*6 }
scoped_definition:
    macro_rules! $macro { () => { $N }; }
    macro_rules! $macro { () => { $N }; }
    macro_rules! n { () => { m!() + 1000 }; }
    macro_rules! $macro { () => { $prefix$function() + 1000 }; }
    macro_rules! $standard { (`(`x:tt)*) => { $N }; }
    macro_rules! define { (`x:ident) => { macro_rules! $defined { () => { $N }; } }; } define!($macro);
defined: `x m
standard: vec format matches
prefix: $nothing $nothing self:: inner::
function: f g h
scoped: $scoped_definition $scoped_definition
    pub fn $function() -> u32 { $scoped_value }
    pub mod inner { use support::*; $scoped*3 }
    pub(crate) use $macro as $alias;
    use inner::*;
    use super::*;
alias: m n k vec
scoped_value: $N $macro!() $macro!() $macro!() $prefix$alias!() $standard!(\"1\")
scoped_call: show(&$prefix$function()); show(&$scoped_value);

part_repeating:
    macro_rules! m { (`k:tt: `(`x:literal [`(`y:expr),* `(,)?] `(=> `z:literal)?);*) => { $repeated*2 }; } $nothing*0 pub fn all() { $nothing*0 m!($N: $rows); $nothing*0 m!($N: $rows); $nothing*0 }
rows: $row $nothing $row;$row $row;$row;$row
row: $N[$cells] $N[$cells]=>$N
cells: $nothing $N $N,$N $N,$N, $N-1,$N,$N
leaf: `k `x `y `z
repeated:
    `(show(&($leaf, $leaf));)*
    `(`(show(&($leaf, $leaf));)$repeat)*
    `(show(&`x); `(show(&$leaf);)$repeat `(show(&$leaf);)$repeat)*
    show(&(0 `(- `x `(- $leaf)$repeat)*));
    show(&[`([`($leaf),*].len()),*]);
    show(&[0, `(`($leaf,)*)*]);
    show(&(`(`x)-*));
    `(show(&[`(`x),*]);)*
repeat: * * + ?

part_items:
    pub trait T { fn f() -> u32 { $N } fn m(&self) -> u32 { $N } } pub struct S(pub u32); $nothing*0 macro_rules! m { (`i:ident, `t:ty, `e:expr, `v:vis, `(#[`a:meta])*) => { $item*3 }; } $nothing*0 m!($item_name, $item_type, $item_value, $visibility, $attribute); $nothing*0 mod fallback { pub fn f(_: u32, _: u32) -> u32 { $N } pub const a: u32 = $N; } use fallback::*; $nothing*0 pub fn all() { $item_use*6 }
item_name: a f m b
item_type: S u8 u32 (S)
item_value: $N 1+2 a b self::a
visibility: $nothing pub pub(crate) pub(self)
attribute: $nothing $nothing #[inline]
item:
    `(#[`a])* `v fn `i(_: u32, _: u32) -> u32 { `e * 2 }
    `(#[`a])* `v fn f(`i: u32, b: u32) -> u32 { `e + b * 1000 }
    `(#[`a])* `v const `i: u32 = `e * 2;
    `(#[`a])* impl T for `t { fn `i(&self) -> u32 { `e } }
    impl T for `t { `(#[`a])* fn m(&self) -> u32 { let b = $N; `e } }
    impl S { `(#[`a])* `v fn `i(&self) -> u32 { self.0 + `e } }
    pub enum E { `(#[`a])* `i = `e * 2, Last }
    pub type A = [u8; `e * 2];
item_use: show(&f(1,2)); show(&a); show(&S(1).m()); show(&1u8.m()); show(&1u32.m()); show(&std::mem::size_of::<A>());
    show(&(E::Last as u32));
";
