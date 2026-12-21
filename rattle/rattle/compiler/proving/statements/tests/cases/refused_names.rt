// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sections as in `refused.rt`, about what a name in a clause means.

// ---- A ghost parameter would hide the result: AmbiguousName

pub fn f() -> u8
    ghost result: { ℕ }
    ensures { result ≡ 7 }
{
    0
}

// ---- A ghost member would hide a method's result: AmbiguousName

pub trait Job {
    ghost result: { ℕ };

    fn run(&self) -> u8
        ensures { result ≤ 9 };
}

// ---- A parameter would hide the events: AmbiguousName

pub fn quiet(io: &mut u8)
    ensures io { io.new ≡ io.old }
{
}

// ---- A parameter hides the specs: accepted

pub struct Limits {
    pub limit: u8,
}

pub fn f(specs: Limits) -> u8
    ensures { result ≤ specs.limit }
{
    0
}

// ---- Fields have a module's name and the result's: accepted

pub struct Checked {
    pub types: u8,
    pub result: u8,
    ghost is_ordered: { types ≤ result },
}

// ---- A ghost parameter would hide the specs: AmbiguousName

pub fn f()
    ghost specs: { ℕ }
{
}

// ---- No clause has the name of a parameter called result: accepted

pub fn f(result: u8, last_result: &mut u8)
    ensures { last_result.new ≡ last_result.old }
{
}

// ---- A clause could mean that parameter or the result: AmbiguousName

pub fn f(result: (u8, u8)) -> (u8, u8)
    ensures { result.0 ≡ 7 }
{
    (7, 7)
}

// ---- A ghost parameter would hide a constant: AmbiguousName

pub fn f<const N: usize>() -> usize
    ghost N: { ℕ }
    ensures { result ≡ N }
{
    0
}

// ---- A method's ghost would hide its trait's: AmbiguousName

pub trait Capped {
    ghost cap: { ℕ };

    fn get(&self) -> u8
        ghost cap: { ℕ }
        ensures { result ≤ cap };
}

// ---- A law that cites a later member would get the prelude's: applied to an argument

pub trait Order {
    ghost law: { max 1 2 ≡ 2 };
    ghost max: { ℕ → ℕ → ℕ };
}

// ---- Two pointers of one type share a contract: `f-fn

pub fn second(f: fn() -> u8, g: fn() -> u8)
    requires { (n : ℕ) → f-fn.post f tt n → n ≡ 1 }
{
}

// ---- A variant without `types.` would match everything: constructor

pub enum Color {
    Red,
    Green,
    Blue,
}

pub fn f() -> Color
    ensures { elim result [ types.Red ↦ ⊥ | Green ↦ ⊤ ] }
{
    Color::Blue
}

// ---- A captured part would pass for its variable: s.len

#[derive(Clone, Copy)]
struct Part { len: u8 }

#[derive(Clone, Copy)]
struct Whole { len: u8, part: Part }

fn size(part: Part) -> u8 {
    part.len
}

fn f(s: Whole) -> u8 {
    let g = move || -> u8 ensures { result ≡ s.len } { size(s.part) };
    g()
}

// ---- Each captured part has its own name: accepted

#[derive(Clone, Copy)]
struct Part { len: u8 }

#[derive(Clone, Copy)]
struct Whole { len: u8, part: Part }

fn size(part: Part) -> u8 {
    part.len
}

fn f(s: Whole) -> u8 {
    let g = move || -> u8 ensures { result ≡ max s-len s-part.len } { if s.len < size(s.part) { size(s.part) } else { s.len } };
    g()
}

// ---- A closure's clause would see a ghost in place of a partly captured variable: AmbiguousName
// Described: a closure has no description to lack.

fn f(pair: (u8, u8)) -> u8
    ghost s: { ℕ × ℕ }
{
    let s = pair;
    let g = move || -> u8 ensures { result ≡ s.0 } { s.0 };
    g()
}

// ---- A name in a parameter's pattern would mean the prelude's: PatternBesideClause

pub fn differ((min, max): (u8, u8)) -> bool
    ensures { result ≡ true → min ≢ max }
{
    true
}

// ---- A closure's clause would see the prelude's item for a name in a pattern: PatternBesideClause
// Described: a closure has no description to lack.

fn f() -> bool {
    let differ = |(min, max): (u8, u8)| -> bool ensures { min ≢ max } { true };
    differ((4, 4))
}

// ---- A spec would take a parameter for the prelude's item: `min` is not in scope

pub fn width(min: u8, max: u8) -> u8
    spec { λ run. partial (λ _ _ _. any_effects) (λ _ _ _. min ≡ max) run (λ _ _ _ result. result ≡ 0) }
{
    7
}

// ---- An impl would take a supertrait's member for the prelude's item: `length` is not in scope

pub trait Stack {
    ghost length: { Self → ℕ };
}

pub trait Peek: Stack {
    fn top(&self) -> u8;
}

impl Stack for [u8; 4] {
    ghost length = { λ _. 0 };
}

impl Peek for [u8; 4] {
    fn top(&self) -> u8
        panics_only_if { length self.now ≢ 0 }
    {
        0
    }
}

// ---- An impl would take its trait's parameter for the prelude's item: `min` is not in scope

pub trait Bounded {
    fn width(&self, min: u8, max: u8) -> u8;
}

impl Bounded for u8 {
    fn width(&self, _: u8, _: u8) -> u8
        panics_only_if { min ≢ max }
    {
        0
    }
}

// ---- A closure would take an uncaptured variable for the prelude's item: `min` is not in scope

pub fn f(a: u8) -> u8 {
    let (min, max) = (a, a);
    let g = || -> u8 requires { min ≢ max } { 0 };
    g()
}

// ---- An invariant would take another variant's field for the prelude's item: `min` is not in scope

pub enum Limits {
    Both { min: u8, max: u8 },
    One { it: u8, ghost apart: { min ≢ max } },
}

// ---- Another function's names, and a body's, leave a header the prelude's: accepted

pub fn clamp(min: u8, max: u8) -> u8
    requires { min ≤ max }
{
    min
}

pub fn larger(a: u8, b: u8) -> u8
    ensures { result ≡ max a b }
{
    let max = if a < b { b } else { a };
    max
}

// ---- A model would take a field for the prelude's item: `max` is not in scope

pub struct Range { min: u8, max: u8 }

impl core::marker::Model for Range {
    ghost Value = { ℕ → ℕ → ℕ };
    ghost Range = { λ _ _. max };
}

// ---- An inherited method's parameters leave its impl the prelude's: accepted

pub trait Width {
    fn width(&self) -> u8;

    fn clamp(&self, min: u8, max: u8) -> u8 {
        min
    }
}

impl Width for u8 {
    fn width(&self) -> u8
        panics_only_if { min self.now 1 ≡ 0 }
    {
        0
    }
}

// ---- A closure's clause would see a ghost in place of a variable that it doesn't capture: VariableHidesGhost
// Described: a closure has no description to lack.

pub fn f()
    ghost s: { ℕ }
{
    let s = 5u8;
    let _unused = || -> u8 requires { s ≡ 7 } { 1 };
}

// ---- A closure's clause would see that ghost by an escaped name: VariableHidesGhost
// Described: a closure has no description to lack.

pub fn f()
    ghost s: { ℕ }
{
    let s = 5u8;
    let _unused = || -> u8 requires { «s» ≡ 7 } { 1 };
}

// ---- A word that only has the ghost's letters doesn't name it: accepted

pub fn f()
    ghost s: { ℕ }
{
    let s = 5u8;
    let _unused = || -> u8 ensures { result ≡ 1 } { 1 };
}

// ---- A closure's clause would see a captured variable in place of its field after the call: CaptureHidesField
// Described: a closure has no description to lack.

#[derive(Clone, Copy)]
pub struct Clock { pub now: u8 }

fn read(clock: &Clock) -> u8 { clock.now }

pub fn f(a: Clock, b: Clock) {
    let mut n = 0u8;
    let _unused = || -> bool ensures { after.a.now ≡ after.b.now } { n = 1; read(&a) == read(&b) };
}

// ---- `KT-Drop` is no mention of `T-Drop`: accepted

pub trait Runner<KT: Drop> {
    fn run<T: Drop>(&self, key: KT, other: T) -> u8
        ensures { KT-Drop.dropped key };
}

// ---- A closure's clause would see a captured variable in place of its field: CaptureHidesField
// Described: a closure has no description to lack.

#[derive(Clone, Copy)]
pub struct Clock { pub now: u8 }

fn read(clock: &Clock) -> u8 {
    clock.now
}

pub fn f(a: Clock, b: Clock) {
    let _unused = || -> bool requires { a.now ≡ b.now } { read(&a) == read(&b) };
}

// ---- A tuple of one would pass for the pair inside it: SingleTuple

pub fn f(t: ((u8, u8),))
    requires { t.0 ≡ 1 }
{
}

// ---- So would one that is a 17th parameter: SingleTuple

pub fn f(
    _a: u8, _b: u8, _c: u8, _d: u8, _e: u8, _f: u8, _g: u8, _h: u8,
    _i: u8, _j: u8, _k: u8, _l: u8, _m: u8, _n: u8, _o: u8, _p: u8,
    t: ((u8, u8),),
)
    requires { t.0 ≡ 1 }
{
}

// ---- So would one in a field: SingleTuple

pub struct S { pub t: ((u8, u8),) }

pub fn f(s: &S)
    requires { (s.now.t).0 ≡ 1 }
{
}

// ---- So would one in an associated type: SingleTuple

pub trait Tr { type Item; }
impl Tr for u8 { type Item = ((u8, u8),); }
pub struct S<T: Tr> { pub t: T::Item }

pub fn f(s: &S<u8>)
    requires { (s.now.t).0 ≡ 1 }
{
}

// ---- So would one in an invariant: SingleTuple

pub struct S {
    pub t: ((u8, u8),),
    ghost is_one: { t.0 ≡ 1 },
}

// ---- So would one that a bound fixes: SingleTuple

pub trait Source { type Item; }

pub struct Slot<I: Source> { pub it: I::Item }

pub fn f<I: Source<Item = ((u8, u8),)>>(s: &Slot<I>)
    requires { s.now.it.0 ≡ 1 }
{
}

// ---- A long signature's last parameter may be a pair: accepted

pub fn f(n: u8, g: fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, (u8, u8)))
    requires { n ≡ 1 }
{
}

// ---- So would one that a supertrait fixes: SingleTuple

pub trait Tr { type Item; }
pub trait Sub: Tr<Item = ((u8, u8),)> {}
pub struct S<T: Tr> { pub t: T::Item }

pub fn f<T: Sub>(s: &S<T>)
    requires { s.now.t.0 ≡ 1 }
{
}

// ---- So would a generic one at a pair: SingleTuple

pub struct S<T> { pub t: (T,) }

pub fn f(s: &S<(u8, u8)>)
    requires { s.now.t.0 ≡ 1 }
{
}

// ---- A clause with no numbered field can't misread one: accepted

pub fn f(t: ((u8, u8),), byte: u8)
    requires { byte ≡ 1 }
{
}

// ---- A closure's one argument may be a pair: accepted

pub fn f<F: Fn((u8, u8))>(g: &F, h: &dyn Fn((u8, u8)), pair: (u8, u8))
    requires { pair.0 ≡ 1 }
{
}

// ---- A precondition would read a last value: LastValueTooEarly

pub fn f(x: &mut u8)
    requires { x.new ≡ 5 }
{
}

// ---- So would one that writes a name in marks: LastValueTooEarly

pub fn f(data: &mut u8)
    requires { «data».new ≡ 5 }
{
}

// ---- So would one that writes the field in marks: LastValueTooEarly

pub fn f(x: &mut u8)
    requires { x.«new»≡ 5 }
{
}

// ---- So would that of a function that is named like a closure: LastValueTooEarly

pub type closure = u8;

pub fn closure(x: &mut u8)
    requires { x.new ≡ 5 }
{
}

// ---- So would a guarantee, inside another type: LastValueTooEarly

pub struct S<'a> { pub x: &'a mut u8 }

pub fn f(s: &S<'_>)
    panics_only_if { (s.now.x).new ≡ 5 }
{
}

// ---- So would a precondition, in an associated type: LastValueTooEarly

pub trait Tr { type Item; }
impl<'a> Tr for &'a () { type Item = &'a mut u8; }
pub struct S<T: Tr> { pub x: T::Item }

pub fn f<'a>(s: &S<&'a ()>)
    requires { (s.now.x).new ≡ 5 }
{
}

// ---- So would one in a field whose type a bound fixes: LastValueTooEarly

pub trait Source { type Item; }

pub struct Peeking<I: Source> { pub held: I::Item }

pub fn f<'a, I: Source<Item = &'a mut u8>>(p: &Peeking<I>)
    requires { p.now.held.new ≡ 5 }
{
}

// ---- So would a starred clause, in a static field: LastValueTooEarly

pub struct S { pub x: &'static mut u8 }

pub fn f(s: &S)
    ensures* { s.now.x.new }
{
}

// ---- A field may be called new: accepted

pub struct Change { pub old: u8, pub new: u8 }

pub fn f(change: &mut Change, other: &Change, byte: &mut u8)
    requires same { change.old.new ≡ other.now.new }
    requires applied { ((λ (_ : ℕ). other.now) byte.old).new ≡ 1 }
{
}

// ---- That doesn't excuse a last value: LastValueTooEarly

pub struct Change { pub old: u8, pub new: u8 }

pub fn f(change: &mut Change)
    requires { change.new.old ≡ 5 }
{
}

// ---- Nor does another type's field: LastValueTooEarly

pub struct Change { pub new: u8 }
pub struct S<'a> { pub change: Change, pub x: &'a mut u8 }

pub fn f(s: &S<'_>)
    requires { s.now.x.new ≡ 5 }
{
}

// ---- A field called new may be beside a reference, or in a generic type: accepted

pub struct Change { pub new: u8 }
pub struct S<'a> { pub change: Change, pub x: &'a mut u8 }
pub struct W<T> { pub it: T }

pub fn f(s: &S<'_>, w: &mut W<Change>, t: (&Change, &mut u8))
    requires { s.now.change.new ≡ w.old.it.new + t.0.now.new }
{
}

// ---- A written bound keeps its name from an earlier bound's supertrait: accepted

mod base {
    pub trait Shape {}
}

pub trait Solid: base::Shape {}

pub trait Shape {
    ghost size: { ℕ };
}

pub fn f<T: Solid + Shape>()
    requires { T-Shape.size ≡ 2 }
{
}

// ---- A supertrait would pass for a bound that is left out: K-Kit

mod base {
    pub trait Kit {
        ghost size: { ℕ };
    }
}

pub trait Set: base::Kit {}

pub trait Kit: Set {
    type Wheel: Part<Self>;
    ghost size: { ℕ };
}

pub trait Part<K: Kit + Set> {
    fn size(&self) -> u8
        ensures { result ≡ K-Kit.size };
}

// ---- A written bound has the plain name, though a supertrait comes first: accepted

pub trait Conv<A> {
    ghost value: { A };
}

pub trait Bytes: Conv<u8> {}

pub fn f<T: Bytes + Conv<bool>>()
    requires { T-Conv.value ≡ true × T-Conv-2.value ≡ 1 }
{
}

pub fn two_are_written<T: Bytes + Conv<bool> + Conv<()>>()
    requires { T-Conv-2.value ≡ true × T-Conv-3.value ≡ tt × T-Conv-4.value ≡ 1 }
{
}

pub struct Holder<T>(pub T);

impl<T: Bytes> Holder<T> {
    pub fn of_a_method()
    where
        T: Conv<bool>,
        requires { T-Conv.value ≡ true × T-Conv-2.value ≡ 1 }
    {
    }
}

// ---- Two supertraits have other arguments: T-Conv

pub trait Conv<A> {
    ghost value: { A };
}

pub trait Bytes: Conv<u8> {}

pub trait Flags: Conv<bool> {}

pub fn f<T: Bytes + Flags>()
    requires { T-Conv.value ≡ 1 }
{
}

// ---- Both of those have numbers, and two routes to one bound need none: accepted

pub trait Conv<A> {
    ghost value: { A };
}

pub trait Bytes: Conv<u8> {}

pub trait Flags: Conv<bool> {}

pub trait Octets: Conv<u8> {}

pub fn numbered<T: Bytes + Flags>()
    requires { T-Conv-2.value ≡ 1 × T-Conv-3.value ≡ true }
{
}

pub fn plain<T: Bytes + Octets + Conv<u8>>()
    requires { T-Conv.value ≡ 1 }
{
}

// ---- A struct has a type parameter's name: accepted

pub trait Conv<A> {
    ghost value: { A };
}

pub mod other {
    pub struct T;
}

pub fn f<T>()
where
    other::T: Conv<u8>,
    T: Conv<bool>,
    requires { T-Conv.value ≡ true × type-T-Conv.value ≡ 1 }
{
}

// ---- Two bounds are written: T-Conv

pub trait Conv<A> {
    ghost value: { A };
}

pub fn f<T: Conv<u8> + Conv<bool>>()
    requires { T-Conv.value ≡ 1 }
{
}

// ---- Two associated types have one name: T-Out-Conv

pub trait Conv<A> {
    ghost value: { A };
}

pub trait First {
    type Out: Conv<u8>;
}

pub trait Second {
    type Out: Conv<u8>;
}

pub fn f<T: First + Second>()
    requires { T-Out-Conv.value ≡ 1 }
{
}

// ---- An associated type has two bounds of one trait: T-Out-Conv

pub trait Conv<A> {
    ghost value: { A };
}

pub trait Bytes: Conv<u8> {}

pub trait Holder {
    type Out: Bytes + Conv<bool>;
}

pub fn f<T: Holder>()
    requires { T-Out-Conv.value ≡ 1 }
{
}

// ---- A supertrait that differs only in a lifetime has the same members: accepted

pub trait Tied<'a> {
    ghost value: { ℕ };
}

pub trait Forever: Tied<'static> {}

pub fn f<'a, T: Forever + Tied<'a>>()
    requires { T-Tied.value ≡ 1 }
{
}

// ---- The bounds of numbered types follow their numbers: accepted

pub trait Conv<A> {
    ghost value: { A };
}

pub trait First {
    type Out: Conv<u8> + Conv<bool>;
    type Of<A>: Conv<u8>;
}

pub trait Second {
    type Out: Conv<()>;
    type Of<A>: Conv<bool>;
}

pub fn f<T: First + Second>()
    requires { T-Out-2-Conv-2.value ≡ 1 × T-Out-2-Conv-3.value ≡ true × T-Out-3-Conv.value ≡ tt }
{
}

pub fn of_families<T: First + Second>()
    requires { (decoders : _) → (T-Of-3-Conv.at ℕ decoders).value ≡ true }
{
}

// ---- A bound in another's trait has its own members, and the written one has the name: accepted

pub trait Conv<A> {
    ghost value: { A };
}

pub trait Finds<K: Conv<u8>> {}

pub fn f<K, Q: Finds<K>>()
where
    K: Conv<u8>,
    requires { K-Conv.value ≡ K-Conv-2.value }
{
}

// ---- A written bound and a supertrait each have the associated type: T-Out-Tag

pub trait Tag<A> {
    ghost value: { A };
}

pub trait Conv<A> {
    type Out: Tag<A>;
}

pub trait Bytes: Conv<u8> {}

pub fn f<T: Bytes + Conv<bool>>()
    requires { T-Out-Tag.value ≡ 1 }
{
}

// ---- A trait keeps its own name in a method that bounds `Self` again: accepted

pub trait Conv<A> {
    ghost value: { A };

    final fn both(&self)
    where
        Self: Conv<bool>,
        requires { (it : A) → Self-Conv.value ≡ it × Self-Conv-2.value ≡ true }
    {
    }
}

// ---- A `dyn`'s supertrait would take a later `dyn`'s name: Namesakes

pub mod flat {
    pub trait Shape {
        ghost sides: { ℕ } = { 3 };
    }
}

pub mod deep {
    pub trait Shape {
        ghost faces: { ℕ } = { 4 };
    }
}

pub trait Solid: deep::Shape {}

pub fn f(solid: &dyn Solid, shape: &dyn flat::Shape)
    requires { dyn-Shape.faces ≡ 4 }
{
}

// ---- A written `dyn` comes before such a supertrait: accepted

pub mod flat {
    pub trait Shape {
        ghost sides: { ℕ } = { 3 };
    }
}

pub mod deep {
    pub trait Shape {
        ghost faces: { ℕ } = { 4 };
    }
}

pub trait Solid: deep::Shape {}

pub fn f(shape: &dyn flat::Shape, solid: &dyn Solid)
    requires { dyn-Shape.sides ≡ 3 }
{
}

// ---- A field has its type parameter's name: accepted

pub struct Held<F> {
    F: F,
    other: F,
}

pub fn first<F>(held: Held<F>) -> F
    ensures { result ≡ held.F }
{
    held.F
}

// ---- A ghost field could mean either by that name: AmbiguousName

pub struct Counted<F> {
    F: F,
    count: u8,
    ghost is_small: { count < 10 },
}

// ---- A spec that names its clauses would hide an import of that name: AmbiguousName

ghost { from std.List use length as ensures };

pub fn seven() -> u8
    ensures { result ≡ 7 }
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
    7
}
