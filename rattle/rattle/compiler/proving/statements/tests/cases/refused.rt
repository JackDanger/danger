// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each section is a crate over core. Most once had a statement that said less than its source does.
//! A heading ends with what the error has to mention, or with `accepted`.

// ---- The binding's lifetime would hide the outer one: NestedFamily

pub trait Lend {
    type Item<'b>
    where
        Self: 'b;

    fn lend<'b>(&'b self) -> Self::Item<'b>;
}

pub trait Use<K> {
    fn using(&self, key: &K);
}

pub trait Outer {
    type Part<'a>: Use<&'a dyn for<'b> Lend<Item<'b> = (&'a u8, &'b u8)>>;
}

pub fn one<O: Outer>(_: &O) {}

// ---- An impl's member has its trait's type: UnknownGhostMember

pub trait Lawful {
    ghost law: { 0 ≡ 0 };

    fn run(&self);
}

impl Lawful for bool {
    ghost law: { 0 ≡ 1 } = { refl };

    fn run(&self) {}
}

// ---- An invariant is a ghost field, and no member of a model: UnknownGhostMember

use core::marker::Model;

pub struct Even(u8);

impl Model for Even {
    ghost Value = { ℕ };
    ghost Even = { λ n. n };
    ghost invariant = { λ n. n % 2 ≡ 0 };
}

// ---- A call can't pick a type that takes lifetimes: BoundOfGenericMember

pub trait Parse<'a> {
    type Out;
}

pub trait Sink {
    fn put<P: for<'a> Parse<'a>>(&self, parser: &P);
}

// ---- Only a struct or an enum has a model: OtherType

use core::marker::Model;

pub struct Plain(u8);

impl<'a> Model for &'a Plain {
    ghost Value = { nonsense };
}

// ---- Copying plain fields takes no proof: UnknownGhostMember
// Described: no theorem rests on this refusal.

#[derive(Clone)]
pub struct Plain(u8);

impl Copy for Plain {
    ghost proof = { nonsense };
}

// ---- A clause on main sees the exit status, whatever main returns: expected type

fn main()
    ensures { result ≡ tt }
{
}

// ---- A clause that nothing reads: UnknownClause

pub fn f()
    always { ⊥ }
{
}

// ---- A field's type may take its owner's witness: accepted

pub trait Source {
    type Item;
}

pub struct Inner<T: Source>(T);

pub struct Outer<T: Source>(Inner<T>);

// ---- A hole is no claim: hole

pub fn f()
    ensures { ? }
{
}

// ---- An impl may inherit a default method: accepted

pub trait Run {
    fn run(&self) -> u8 {
        0
    }
}

impl Run for bool {}

// ---- A higher-ranked bound may fix a type that has its lifetime: accepted

pub trait Map<Input> {
    type Output;

    fn map(&self, input: Input) -> Self::Output;
}

pub fn f<M: for<'a> Map<&'a u8, Output = &'a u8>>(map: &M) {}

// ---- An IO clause may have ghost parameters: accepted

pub fn f()
    ghost count: { ℕ }
    ensures io { length io.new ≡ count }
{
}

// ---- A type may have one trait twice: accepted

pub trait From<Source> {
    fn from(source: Source) -> Self;
}

pub fn f<T: From<u8> + From<bool>>() {}

// ---- Types that recur through each other need no model: accepted

struct Node<V> { value: V, left: Tree<V> }

struct Tree<V>(Option<Box<Node<V>>>);

impl<V> Tree<V> {
    pub fn new() -> Self {
        Tree(None)
    }
}

// ---- Clauses, invariants and models may have a type whose fields they can't see: accepted

struct Node { value: u8, next: (u8, u8, Option<Box<Node>>) }

struct Twins { left: Node, right: Node, ghost same: { left ≡ right } }

struct Stack { top: Node }

impl core::marker::Model for Stack {
    ghost Value = { ℕ };
    ghost Stack = { λ _. 0 };
}

fn same(node: &mut Node)
    ensures { node.new ≡ node.old }
{
}

// ---- Such a type has an invariant of its own: NeedsModel

struct Node { value: u8, next: (u8, u8, Option<Box<Node>>), ghost is_small: { value < 10 } }

// ---- An impl's proof is in the source: UnknownGhostMember

pub struct Token {}

unsafe impl core::marker::Owns for Token {
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost definition = { nonsense };
}

impl Copy for Token {
    ghost proof = { nonsense };
}

// ---- An impl of `Sync` has its proof in the source, and so no description: NoPlace

pub struct Token {}

unsafe impl Sync for Token {
    ghost proof = { nonsense };
}

// ---- The proof of an agreement is in the source: ProofInSource

pub struct Wrapper<T>(T);

unsafe impl<T> core::marker::Owns for Wrapper<T> {
    ghost Value = { T };
    ghost decode = { T-decode };
    ghost agrees = { T-agrees };
    ghost definition = { nonsense };
}

// ---- A flag that is false would still count: ProofInSource

pub struct Wrapper<T>(T);

unsafe impl<T> core::marker::Owns for Wrapper<T> {
    ghost Value = { T };
    ghost decode = { T-decode };
    ghost keeps_invariants = { false };
    ghost definition = { nonsense };
}

// ---- A ghost field is about a model's fields, and not its value: this-value

struct Counter { count: u8, ghost small: { this-value < 9 } }

impl core::marker::Model for Counter {
    ghost Value = { ℕ };
    ghost Counter = { λ count. count };
}

// ---- A ghost field names only its own variant's fields: low

enum Bound {
    Low { low: u8 },
    High { high: u8, ghost ordered: { low ≤ high } },
}

// ---- A variant's field hides the specs: accepted

enum Bound {
    Low { specs: u8, ghost small: { specs < 9 } },
    High,
}

// ---- A model's function would take the fields in another order: PrivateFieldFirst

pub struct Tagged { secret: u8, pub tag: u8 }

impl core::marker::Model for Tagged {
    ghost Value = { ℕ };
    ghost Tagged = { λ secret tag. secret };
}

// ---- An ownership would list the fields in another order: PrivateFieldFirst

pub struct Buffer { len: usize, pub capacity: usize }

unsafe impl core::marker::Owns for Buffer {
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 0 };
    ghost definition = { specs.definition };
}

// ---- A model's function would swap two fields: MisplacedField

pub struct Point { a: u8, b: u8 }

impl core::marker::Model for Point {
    ghost Value = { ℕ };
    ghost Point = { λ b a. a };
}

// ---- An impl would be among its own parts: AtSearchLimit

trait Endless {
    type Next: Endless;
}

impl Endless for u8 {
    type Next = u8;
}

// ---- An impl would be among its own parts by way of another: AtSearchLimit

pub trait Step {
    fn step(&self);
}

pub trait Walk {
    type Next: Step;
}

pub struct Wrapper<T>(T);

impl<T: Walk> Step for Wrapper<T> {
    fn step(&self) {}
}

impl Walk for u8 {
    type Next = Wrapper<u8>;
}

// ---- A closure's clause would see no IO, and pass for a plain one: UnknownClause
// Described: a closure has no description to lack.

fn f() -> u8 {
    let g = || -> u8 ensures io { ⊤ } { 1 };
    g()
}

// ---- A starred clause would read a last value as a constant: no field `new`

pub fn set(x: &mut u8)
    ensures* { x.new }
{
    *x = 7
}

// ---- A pattern needs no name without a clause, nor does a wildcard: accepted

pub fn first((it, _): (u8, u8)) -> u8 {
    it
}

pub fn zero(_: u8) -> u8
    ensures { result ≡ 0 }
{
    0
}

// ---- One of a type's two descriptions would go unread: DescribedTwice

use core::marker::{Model, Owns};

pub struct Score(u8);

unsafe impl Owns for Score {
    ghost Value = { ℕ };
    ghost decode = { λ _ _. 7 };
    ghost definition = { unread };
}

impl Model for Score {
    ghost Value = { ℕ };
    ghost Score = { λ n. n };
}

// ---- A triple's second field is no pair of the rest: projects from

pub fn f(t: (u8, u8, u8)) -> u8
    ensures { result ≡ t.1.1 }
{
    t.2
}

// ---- A tuple of 13 isn't flat, so it has no numbered field: LongTuple

pub fn f(t: (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8)) -> u8
    ensures { result ≡ t.0 }
{
    t.0
}

// ---- A type's name can't keep a function of values: Keeps

pub unsafe trait Tag {
    ghost size: { Self → ℕ };
}

// ---- A body can't add an assumption: AssumedInBody

pub fn f() -> u8 {
    unsafe extern "C" {
        safe fn getpid() -> !;
    }
    getpid()
}

// ---- Nor one that a later crate is to prove: AssumedInBody

pub fn f() -> u8 {
    unsafe extern "Rattle" {
        #[total]
        safe fn never() -> !;
    }
    never()
}

// ---- A dyn's clauses would see a given type's members at their defaults: FamilyMembersInDyn

pub trait Weigh {
    ghost weight: { Self → ℕ } = { λ _. 0 };
}

impl Weigh for u8 {
    ghost weight = { λ it. it };
}

pub trait View {
    type Of<'a>: Weigh + Copy;

    fn view<'a>(&self, byte: &'a u8) -> Self::Of<'a>
        ensures { Self-Of-Weigh.weight result ≡ byte.now };
}

pub fn f(view: &dyn for<'a> View<Of<'a> = u8>) {}

// ---- The same for an associated type that takes no lifetime: FamilyMembersInDyn

pub trait Weigh {
    ghost weight: { Self → ℕ } = { λ _. 0 };
}

impl Weigh for u8 {
    ghost weight = { λ it. it };
}

pub trait Make {
    type Of: Weigh;

    fn make(&self) -> Self::Of
        ensures { Self-Of-Weigh.weight result ≡ 1 };
}

pub fn f(make: &dyn Make<Of = u8>) {}

// ---- The same for a starred clause: FamilyMembersInDyn

pub trait Weigh {
    ghost weight: { Self → ℕ } = { λ _. 0 };
}

impl Weigh for u8 {}

pub trait Make {
    type Of: Weigh;

    fn make(&self) -> Self::Of
        requires* { anything };
}

pub fn f(make: &dyn Make<Of = u8>) {}

// ---- The same for a supertrait's bound: FamilyMembersInDyn

pub trait Weigh {
    ghost weight: { Self → ℕ } = { λ _. 0 };
}

impl Weigh for u8 {
    ghost weight = { λ it. it };
}

pub trait Holds<T: Weigh> {}

pub trait Make: Holds<u8> {
    fn make(&self) -> u8
        ensures { type-Weigh.weight result ≡ 1 };
}

pub fn f(make: &dyn Make) {}

// ---- A pointer owns nothing, so its target needs no bound: accepted

pub struct Inner<A, B>(*mut A, B);

pub struct Wrapper<'a, T, U>(Inner<U, core::cell::RefCell<T>>, &'a T, core::marker::PhantomData<U>);

unsafe impl<T: Send + Sync, U> Send for Wrapper<'_, T, U> {}

// ---- A family's bound leads back to itself: BoundOfFamily

pub trait Endless {
    type Next: Endless<Next = u8>;
}

pub trait Maker {
    type Made<T>: Endless<Next = u8>;
}

// ---- Long chains of bounds that end: accepted

macro_rules! chain {
    ($last:ident $part:ident) => {
        pub trait $last {}
        pub trait $part {}
    };
    ($first:ident $part:ident $next:ident $next_part:ident $($rest:ident)*) => {
        pub trait $first: $next {}
        pub trait $part { type Next: $next_part; }
        chain!($next $next_part $($rest)*);
    };
}

chain!(A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 A5 B5 A6 B6 A7 B7 A8 B8 A9 B9 A10 B10 A11 B11 A12 B12 A13
    B13 A14 B14 A15 B15 A16 B16 A17 B17 A18 B18 A19 B19);

pub fn bounded<T: A0 + B0>(_it: &T) {}

// ---- Bounds multiply from one trait to the next: ImpliedBounds

pub trait A {}
pub trait B { type U: A; type V: A; type W: A; type X: A; type Y: A; type Z: A; }
pub trait C { type U: B; type V: B; type W: B; type X: B; type Y: B; type Z: B; }
pub trait D { type U: C; type V: C; type W: C; type X: C; type Y: C; type Z: C; }
pub trait E { type U: D; type V: D; type W: D; type X: D; type Y: D; type Z: D; }

// ---- A family is used before its endless bound is seen: EndlessBound

pub trait Endless {
    type Next: Endless<Next = u8>;
}

pub trait Takes<T> {}

pub trait Maker {
    type Made<T>: Endless<Next = u8>;
    type Other: Takes<Self::Made<u8>>;
}

// ---- A family's bound looks like an earlier one beside it: accepted

pub trait Lent {}

pub trait Lender where for<'a> Self::First<'a>: Lent {
    type First<'a>;
    type Second<'a>: Lent;
}

pub fn bounded<T: Lender>(_it: &T) {}

// ---- A method's own bound is for all of a family's lifetimes: accepted

pub trait Read<'x> { fn get(&self) -> u8; }

pub trait Lend {
    type Item<'x>;
    fn first(&self) -> u8 where for<'a> Self::Item<'a>: Read<'a>;
}

pub fn keep<L: Lend>(it: L) -> L { it }

// ---- Such a bound has a generic method: NestedRankedBound

pub trait Read<'x> { fn get<T>(&self, it: T) -> T; }

pub trait Lend {
    type Item<'x>;
    fn first(&self) -> u8 where for<'a> Self::Item<'a>: Read<'a>;
}

pub fn keep<L: Lend>(it: L) -> L { it }

// ---- A method's own bound would capture a lifetime in Self: RankedGenericMethod

pub trait Read<'x> { fn get(&self) -> u8; }

pub trait Sum { fn sum(self) -> u8 where for<'a> Self: Read<'a>; }

pub fn keep<T>(it: T) -> T where for<'x> &'x T: Sum { it }

// ---- A family's parameter has a long chain of supertraits above a member with no default: AtSearchLimit

pub trait A0 { ghost size: { ℕ }; }
pub trait A1: A0 {}
pub trait A2: A1 {}
pub trait A3: A2 {}
pub trait A4: A3 {}
pub trait A5: A4 {}
pub trait A6: A5 {}
pub trait A7: A6 {}
pub trait A8: A7 {}
pub trait A9: A8 {}
pub trait A10: A9 {}
pub trait A11: A10 {}
pub trait A12: A11 {}
pub trait A13: A12 {}
pub trait A14: A13 {}

pub trait Maker {
    type Made<T: A14>;
}

// ---- A derive would compare what a model forgets: projects from a record

#[derive(PartialEq)]
pub struct Count(u8, u8);

impl core::marker::Model for Count {
    ghost Value = { ℕ };
    ghost Count = { λ it _. it };
}

// ---- A derive needs values to compare: DeriveOnType

#[derive(PartialEq)]
enum Chain<'a> {
    End,
    Link(&'a Chain<'a>),
}

// ---- A derive can't know that a written equality is reflexive: DeriveOverWritten

#[derive(Eq)]
pub struct Odd;

impl PartialEq for Odd {
    ghost eq = { λ _ _. false };
    ghost laws = { record { symm = λ _ _. refl; trans = λ _ _ _ same _. same } };

    fn eq(&self, _: &Self) -> bool {
        false
    }
}

// ---- A type that may have a pinned state says that it is Unpin: PinnedButUnpin

pub struct Held<T> { pub pin inner: u8, pub other: T }

impl<T> Unpin for Held<T> {}

unsafe impl<T> core::marker::Owns for Held<T> {
    ghost Value = { ⊤ };
    ghost decode = { λ _ _. tt };
    ghost definition = { nonsense };
}

// ---- Such a type is Unpin by its fields: PinnedButUnpin

pub struct Held<F> { pub pin inner: F }

unsafe impl<F> core::marker::Owns for Held<F> {
    ghost Value = { ⊤ };
    ghost decode = { λ _ _. tt };
    ghost definition = { nonsense };
}

// ---- `Any` is false of a `dyn` in the logic, so the contract would be empty: AnyOfBuiltType

pub fn f<D: core::object::DynDrop + core::any::Any>() {}

// ---- The same by a supertrait: AnyOfBuiltType

pub trait Sub: core::any::Any {}

pub fn f<D: core::object::DynDrop + Sub>() {}
