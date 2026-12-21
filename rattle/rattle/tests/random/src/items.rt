// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The grammar of modules, imports, types and traits, and of the statements that look them up.
//!
//! Names come from small pools, so that several things compete for each.

pub const RULES: &str = "
nothing:
visibility: pub pub pub pub(crate) pub(super) $nothing $nothing
module_name: a b c
value_name: f K S V $favorite_value_name $favorite_value_name
favorite_value_name: f K S drop drop drop Some None Ok a T One
other_value_name: $value_name
type_name: S S V V $favorite_type_name $favorite_type_name
favorite_type_name: S S V Option Box u16 X Empty core a b T f
trait_name: T T T U U $favorite_trait_name
favorite_trait_name: T T W W S Clone Send
any_name: $value_name $value_name $type_name $trait_name $trait_name $module_name G P
method: m m m n $favorite_method $favorite_method
favorite_method: m m m clone show len take x f K V
field: x x y 0
path: $~ $~ $~ $prefix::$~ $prefix::$~
prefix: crate super super self $module_name crate::a crate::b crate::a::b crate::a::c super::$module_name $favorite_prefix $favorite_prefix $favorite_prefix
favorite_prefix: library library library::a crate crate::a crate::b $type_name $type_name $prefix::$type_name $prefix::$module_name super::super core::mem Option Either crate::base

program:
    pub mod base; $outer_module*1 $contents*1 use library::{a, base}; $module-b*1 $contents*1 fn main() -> u8 { $runs-self*1 $runs-library*1 $runs-a*1 $runs-b*1 $children*1 0 }
outer_module:
    pub mod a { $module-b*1 $module-c*1 $contents*1 pub fn children() { $runs-b*1 $runs-c*1 } }
runs: ~::run();
children: a::children();
module:
    pub mod ~ { $contents*1 }
    pub(crate) mod ~ { $contents*1 }
    mod ~ { $contents*1 }
contents:
    use crate::base::*; $import*8 $item*6 $import*4 $trait*1 pub fn run() { $name_probe*80 $method_probe*30 }
    use crate::base::*; use $favorite_parent::*; $import*8 $item*3 $blanket_trait-W*1 $impl*4 $generic*1 pub fn run() { $name_probe*60 $method_probe*50 $generic_call*20 }
    use crate::base::*; $data-S*1 $wrap*1 $plain_trait-T*1 $plain_trait-U*1 $trait*1 $import*4 $impl*8 $generic*1 pub fn run() { $method_probe*100 $generic_call*30 }
    use crate::base::*; $plain_trait-T*1 $generic_trait*1 $plain_trait-U*1 $projecting_trait*1 $import*4 $item*2 $generic*1 pub fn run() { $method_probe*80 $generic_call*30 }
    use crate::base::*; $import*4 $item*3 $trait*1 $impl*2 $scenario*1 pub fn run() { $name_probe*10 $scenario_calls*1 }
    use crate::base::*; $plain_trait-T*1 $scenario*1 pub fn run() { $scenario_calls*1 }
favorite_parent: super crate::a crate::a

import:
    $visibility use $prefix::$any_name;
    $visibility use $prefix::$any_name;
    $visibility use $path-any_name as $any_name;
    $visibility use $path-value_name as $value_name;
    $visibility use $path-type_name as $type_name;
    $visibility use $path-trait_name as $trait_name;
    $visibility use $prefix::$trait_name as _;
    $visibility use $prefix::{self as $module_name, $any_name};
    use $prefix::{$any_name, $module_name::*};
    use $prefix::$any_name::{self};
    use $prefix::*;
    use $prefix::*;
    use $prefix::*;
    use super::*;
    use crate::a::*;

item:
    $visibility fn $value_name() -> u32 { $N }
    $visibility fn $value_name(n: u32) -> u32 { $N }
    $visibility const $value_name: u32 = $N;
    $visibility const $value_name: u32 = $N;
    $visibility const $value_name: u32 = $path-value_name + $N;
    $visibility fn $value_name<const @value_name: usize>() -> u32 { match 2 { @value_name => $N, _ => $N } }
    $visibility const $value_name: Loud = Loud($N);
    $visibility static $value_name: u32 = $N;
    $visibility const $value_name: Pair<u32> = Pair($path-value_name, $N);
    $visibility const $value_name: fn() -> u32 = $path-value_name;
    $visibility type $type_name = $type;
    $visibility type $type_name<X = $small_type> = $wrapped-parameter;
    impl $type_name { $visibility const $value_name: u32 = $N; }
    impl $type_name { $visibility fn $value_name() -> u32 { $name_probe*3 $self_probe*2 $N } }
    $data-@type_name
    $data-@type_name
    $data-@type_name
    $data-@type_name
data:
    $copy $visibility struct ~; $shows-~ impl Make for ~ { fn make(n: u32) -> Self { Self } }
    $copy $visibility struct ~($visibility u32); $shows-~ impl Make for ~ { fn make(n: u32) -> Self { Self(n) } }
    $copy $visibility struct ~ { $visibility x: u32 } $shows-~ impl Make for ~ { fn make(x: u32) -> Self { Self { x } } }
    $copy $visibility enum ~ { @value_name, @other_value_name(u32) } $shows-~ impl Make for ~ { fn make(n: u32) -> Self { if n % 2 == 0 { Self::@value_name } else { ~::@other_value_name(n) } } }
    #[derive(Drop)] $visibility struct ~ { $visibility x: u32, inner: @inner_type } $shows-~ impl Make for ~ { fn make(x: u32) -> Self { Self { x, inner: make($N) } } } impl core::ops::Deref for ~ { type Target = @inner_type; fn deref(&self) -> &Self::Target { say($N); &self.inner } }
inner_type: $small_type $path-type_name Guard<$small_type> Mixed<u8>
copy:
    #[derive(Clone, Copy)]
shows:
    impl Show for ~ { fn show(&self) { say($N) } }

name_probe:
    show(&$path-value_name);
    show(&$path-value_name);
    show(&$path-value_name());
    show(&$path-value_name($N));
    show(&make::<$path-type_name>($N));
    show(&$path-type_name { x: $N });
    show(&<$path-type_name>::$value_name);
    let $value_name = $Nu32;
    show(&apply($N, $path-value_name));
    show(&pass::<[fn() -> u32; 2]>([$path-value_name, $path-value_name])[1]());
    let $value_name = || $Nu32;
    show(&(|$value_name: u32| $path-value_name)($N));
    match $subject { $name_pattern => say($N), _ => say($N) }
    match $subject { $name_pattern => show(&$value_name), $name_pattern => say($N), _ => say($N) }
    if let $name_pattern = $subject { $name_probe*2 } else { $name_probe*1 }
    { $name_probe*4 }
self_probe: show(&Self); show(&Self($N)); show(&Self::$value_name); show(&Self::$value_name($N));
    match make::<Self>($N) { Self::$value_name => say($N), _ => say($N) }
subject: $Nu32 $path-value_name $path-value_name make::<$path-type_name>($N) Some($path-value_name)
name_pattern: $path-value_name $path-value_name $path-value_name $path-value_name(_) Some($path-value_name) $path-value_name..=9999
    $path-value_name | $path-value_name
    $path-type_name { .. }
    ref $value_name

type: $small_type $small_type $small_type $wrapped-type $wrapped-type
small_type: u8 u8 i32 Loud Loud S $path-type_name $scalar $favorite_type $favorite_type $favorite_type $favorite_type
favorite_type: u8 u8 i32 Loud S S Empty Plain
scalar: () bool i8 u16 u32 i64 Empty Plain
wrapped: Box<$~> Guard<$~> Option<$~> Either<$~> ($~,$type) $favorite_wrapped-~ $favorite_wrapped-~ $favorite_wrapped-~
favorite_wrapped: Box<$~> Guard<$~> Option<$~> Pair<$~> ($type,$~) Result<$~,$type> [$~;2] fn($~,bool)->$small_type fn($small_type,bool)->$~ Mixed<$~> List<$~>
    [$~; 2]
    &'static $~
borrowed: &$~ &$~ &[$~] &&$~
    &mut $~
    &mut [$~]
parameter: X
implementor: $small_type $small_type $small_type $wrapped-small_type $wrapped-small_type $borrowed-small_type $borrowed-small_type Wrap<$small_type>
generic_implementor: $wrapped-parameter $wrapped-parameter $borrowed-parameter
object_type:
    Box<dyn $bound + Drop>
    &&dyn $bound

bound: T T U $path-trait_name $favorite_parent::$trait_name G<$small_type> P P<A=$small_type>
supertraits: $nothing $nothing $nothing $nothing $nothing :Show :T :T+Show :$bound :G<u8>+G<Loud>
trait: $plain_trait-@trait_name $plain_trait-@trait_name $plain_trait-@trait_name $generic_trait $projecting_trait
plain_trait:
    $visibility trait ~ $supertraits { fn id(&self); $default_method-~*4 } $trait_impl-~*9
    $visibility trait ~ $supertraits { fn id(&self); $default_method-~*4 } $trait_impl-~*9
    $blanket_trait-~
blanket_trait:
    $visibility trait ~ $supertraits { fn id(&self); $default_method-~*3 } impl<X: $blanket> ~ for X { $members }
blanket: Show Make Copy $nothing
generic_trait:
    $visibility trait G<A: Make = $small_type> $supertraits { fn id(&self); fn get(&self) -> A { <Self as G<A>>::id(self); make($N) } fn put(&self, a: A) { <Self as G<A>>::id(self); show(&a) } } $generic_impl*6
projecting_trait:
    $visibility trait P $supertraits { type A: Make $also; type B: Make; fn get(&self) -> Self::A { make($N) } fn put(&self, b: Self::B) { show(&b) } } $projecting_impl*9
default_method:
    fn $method(&self) { say($N); <Self as ~>::id(self) }
    fn $method(&self) { say($N); <Self as ~>::id(self) }
    fn $method(&mut self) { say($N); <Self as ~>::id(self) }
    fn $method(self) where Self: Drop { say($N); <Self as ~>::id(&self) }
    fn with<Y: Make, Z: Make + $bound>(&self, y: Y, z: Z) where Self: Drop { <Self as ~>::id(self); show(&y); z.id() }
    fn others(&self) where Self: Drop { $self_call*4 }
    fn others(&self) where Self: $bound, Self: Drop { $self_call*4 }
self_call: self.$method(); self.id(); (&self).$method(); Self::$method(self); show(&self.get());
member:
    fn $method(&self) { say($N) }
    fn $method(&self) { say($N) }
    fn $method(&mut self) { say($N) }
    fn $method(self) where Self: Drop { say($N) }
    fn $method() { say($N) }
    fn with<Z: Show + Drop, Y: $bound + Make>(&self, y: Z, z: Y) where Self: Drop { say($N); show(&y); z.id() }
members:
    fn id(&self) { say($N) } $member*1
inherent_member:
    $visibility $member
trait_impl:
    impl ~ for $implementor { $members }
    impl ~ for $implementor { $members }
    impl ~ for $implementor { $members }
    impl<X> ~ for $generic_implementor { $members }
    impl<X: $bound> ~ for $generic_implementor { $members }
    impl<X: Copy> ~ for $generic_implementor { $members }
    impl<X, const N: usize> ~ for [$generic_implementor; N] { $members }
    impl ~ for $object_type { $members }
    impl<X: ~ + Make> ~ for $wrapped-parameter { fn id(&self) { say($N); <X as ~>::id(&make($N)) } }
generic_impl:
    impl G<$small_type> for $implementor { fn id(&self) { say($N) } }
    impl<X> G<$small_type> for $generic_implementor { fn id(&self) { say($N) } }
    impl G for $implementor { fn id(&self) { say($N) } }
    impl<X: Make> G<X> for $small_type { fn id(&self) { show(&make::<X>($N)) } }
    impl<X: Make> G<X> for $generic_implementor { fn id(&self) { say($N) } }
    impl<X: Make, Y> G<$wrapped-parameter> for Y { fn id(&self) { show(&make::<X>($N)) } }
also: $nothing $nothing +T +P +$bound
projecting_impl:
    impl P for $implementor { type A = $type; type B = $small_type; }
    impl P for $small_type { type A = $small_type; type B = $type; }
    impl P for $small_type { type B = $small_type; type A = Option<Self::B>; fn put(&self, b: Self::B) { say($N) } }
    impl<X: Make> P for $generic_implementor { type B = X; type A = $wrapped-parameter; }
    impl<X: P> P for $wrapped-parameter { type A = X::B; type B = <X as P>::A; }
impl:
    $trait_impl-@trait_name
    impl $path-trait_name for $implementor { $members }
    impl $type_name { $inherent_member*2 }
    impl S { $inherent_member*2 }
    impl Wrap<$small_type> { $inherent_member*2 }
    impl<X: $bound> Wrap<X> { $inherent_member*1 }
wrap:
    #[derive(Clone, Copy, Drop)] pub struct Wrap<X>(pub X); impl<X> core::ops::Deref for Wrap<X> { type Target = X; fn deref(&self) -> &X { say($N); &self.0 } }

receiver: $made $made $made (&$receiver) (&$receiver) Box::new($receiver) Guard($receiver) Wrap($receiver) $favorite_receiver $favorite_receiver
    (&mut $receiver)
made: make::<$small_type>($N) make::<$small_type>($N) make::<$type>($N) make::<X>($N) 1u8 Loud($N)
favorite_receiver: 1 [$made,$made] (*$receiver) Some($receiver) $receiver.get() $path-value_name [1u8,2]
    (&[$receiver] as &[_])
    (&mut [$receiver] as &mut [_])
    (&$receiver as &dyn $bound)
method_probe:
    show(&$receiver.$method());
    show(&$receiver.$method());
    show(&$receiver.$method());
    $uses-receiver
    $uses-receiver
uses:
    show(&$~.$method());
    $~.id();
    show(&$~.$field);
    show(&$~.clone());
    show(&$~.get());
    show::<$small_type>(&$~.get());
    $~.put($receiver);
    $~.put(make($N));
    $~.show();
    $~.others();
    $~.with($made, $made);
    { let mut object = $~; $uses-object*2 object = $~; }
    show(&<$implementor>::$method($~));
    show(&$path-type_name::$method());
    show(&$path-trait_name::$method($~));
    show(&<_ as $bound>::id(&$~));
    show(&(&$~ as &dyn $bound).$method());
    show(&(&mut $~ as &mut dyn $bound).$method());
    { let mut object: Box<dyn $bound + Drop> = Box::new($~); $uses-object*4 }
    { let object: &dyn $bound = &$~; $uses-object*4 }
    { let pointer: fn(&@small_type) = <@small_type>::$method; pointer(&make($N)); }
object: object object (&object)

generic:
    fn generic<X: $bound + Make, Y: Make + $bound>() { $generic_probe*40 }
    fn generic<X: Make + $bound, Y: Make>() where X: $bound { $generic_probe*40 }
    fn generic<X: Make + P, Y: Make>() where X::$associated: $bound { $generic_probe*40 }
    fn generic<X: Make, Y: Make>() where for<'a> &'a X: $bound { $generic_probe*40 }
    fn generic<X: Make + G<Y> + G<$small_type>, Y: Make>() { $generic_probe*40 }
    fn generic<X: Make + Copy, Y: Make + Clone>() { $generic_probe*40 }
    fn generic<X: Make, Y: Make>() where $wrapped-parameter: $bound { $generic_probe*40 }
    fn generic<X: Make + $bound, $type_name: Make>() { $generic_probe*30 $name_probe*20 }
    fn inner<Y: Make, const N: usize, X: $bound + Make>(_: [u8; N]) { $generic_probe*20 } fn generic<X: Make + $bound, Y: Make>() { $inner_call*12 }
inner_call:
    inner::<$generic_type, 1, $generic_type>([1]);
    inner::<$generic_type, 2, $wrapped-generic_type>([1, 2]);
    (|| inner::<$type, 0, $small_type>([]))();
    pass::<fn([u8; 1])>(inner::<$wrapped-generic_type, 1, $generic_type>)([1]);
generic_probe: $uses-generic_receiver $uses-generic_receiver show(&$generic_receiver.$method()); show(&make::<$generic_type>($N));
    show(&$generic_type::$method($generic_receiver));
    twice(|| { $generic_probe*3 });
generic_type: X X X X Y X::$associated X::$associated Y::$associated
    <X::A as P>::$associated
associated: A B
generic_receiver: make::<$generic_type>($N) make::<$generic_type>($N) make::<$wrapped-parameter>($N) (&$generic_receiver)
    (&mut $generic_receiver)
generic_call:
    generic::<$type, $small_type>();
";
