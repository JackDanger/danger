// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sections as in `refused.rt`, about marks, `main` and a function's `spec`.

// ---- An assumed row would claim to do nothing: ForeignRows

unsafe extern "C" {
    pub unsafe fn flush()
        spec rows { λ _ _. Unit };
}

// ---- A function offers one sort of rule: MixedTriples

pub fn f()
    spec {
        λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤)
          × total_triple (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ _ _ _. ⊤)
    }
{
}

// ---- The account comes before the parameters: MisplacedBinder

pub fn f(n: u8)
    spec { λ run. total_triple (λ _ _ _. panics_only_if ⊥) (λ _ n _. ⊤) run λ _ _ _ _ _. ⊤ }
{
}

// ---- It does in the panic condition too: accepted

pub fn f(a: u8, b: u8)
    spec {
        λ run. total_triple (λ _ _ a b. panics_only_if (Lift (a < b))) (λ _ _ a b. b < 9) run
          λ _ _ _ _ _ _. ⊤
    }
{
}

// ---- A release's debt skips the call: MisplacedBinder

pub fn f(a: u8, b: u8)
    spec { λ run. releasing (λ _ _ _. no_effects) (λ a b. a) run }
{
}

// ---- A trait's method can't bind the account: MisplacedSpec

pub trait Run {
    fn run(&self)
        spec { λ run. total_triple (λ _ _ _. panics_only_if ⊥) (λ _ _ _. ⊤) run λ _ _ _ _ _. ⊤ };
}

// ---- Each impl says whether a method is total: GuaranteeOnTrait

pub trait Run {
    #[total]
    fn run(&self);
}

// ---- A mark on an impl wouldn't reach its methods: Attribute

pub struct Spinner;

#[total]
impl Spinner {
    pub fn spin() {
        loop {}
    }
}

// ---- A mark on a module wouldn't reach its functions: Attribute

#[total]
pub mod inner {
    pub fn spin() {
        loop {}
    }
}

// ---- Two conditions would both have to hold: GuaranteeTwice

pub fn spin(x: u8)
    total_if { x ≡ 0 }
    total_if { x ≡ 1 }
{
    loop {}
}

// ---- The condition would override the mark: GuaranteeTwice

#[total]
pub fn spin()
    total_if { 1 ≤ 0 }
{
    loop {}
}

// ---- The condition would allow what the mark forbids: GuaranteeTwice

#[never_panics]
pub fn fail()
    panics_only_if { 0 ≤ 1 }
{
    abort()
}

// ---- Each impl has its own guarantee about panics: GuaranteeOnTrait

pub trait Calm {
    #[never_panics]
    fn run(&self);
}

// ---- A pointer that may panic isn't taken for one that can't: allows

pub fn apply(step: fn(u8) -> u8)
    requires { let never : step-fn.allows step 0 panic → ⊥ = λ cause. cause in ⊤ }
{
}

// ---- Nothing would prove a precondition of main: ClauseOnMain

fn main() -> u8
    requires { 1 ≤ 0 }
{
    1
}

// ---- The program's claim is about no particular call: has no field `lock_limit`

fn main() -> u8
    ensures { 0 < this-call.lock_limit → result ≡ 0 }
{
    1
}

// ---- Nor is its claim about IO: has no field `lock_limit`

fn main() -> u8
    always io { 0 < this-call.lock_limit → io.log ≡ io.log }
{
    1
}

// ---- Nor is it about a particular run: has no field `ends`

fn main() -> u8
    always io { this-call.ends 0 ≡ this-call.ends 2 → io.log ≡ io.log }
{
    1
}

// ---- Nor is what it ensures: has no field `ends`

fn main() -> u8
    ensures { this-call.ends 0 ≡ this-call.ends 2 → result ≡ 1 }
{
    1
}

// ---- It may name the program's inputs: accepted

fn main() -> u8
    always io { length io.old ≤ length this-call.inputs.environment }
    ensures { result ≤ 1 + length this-call.inputs.arguments }
{
    1
}

// ---- It could do any IO and then never end: IoWithoutAlways

fn main() -> u8
    ensures io { io.log ≡ io.log }
{
    0
}

// ---- Any IO at all: accepted

pub fn f()
    always io { ⊤ }
{
}

// ---- How a clause spells `io` doesn't matter: accepted

fn main() -> u8
    always io { let it = io in (it.log ≡ it.log) × (it.old ≡ []) }
{
    0
}

// ---- It has only the log: has no field `now`

pub fn f()
    always io { io.now ≡ io.old }
{
}

// ---- Its own calls needn't be all of a program's: has no field `new`

fn main() -> u8
    always io { ⊤ }
    ensures io { length io.new < 3 }
{
    0
}

// ---- An unconfined main may exit with any status: PromiseOfUnconfinedMain

#[unconfined]
fn main() -> u8
    ensures { result ≡ 3 }
{
    3
}

// ---- A limit would read as if main did no IO: ClauseOnUnmarkedMain

#![dialect(Rust)]

macro_rules! entry {
    () => {
        fn main() -> u8
            spec { λ run. limited_to (λ _. all_but panics) this-clauses run }
        {
            0
        }
    };
}

entry!();

// ---- The mark says that it may: accepted

#![dialect(Rust)]

macro_rules! entry {
    () => {
        #[unconfined]
        fn main() -> u8
            spec { λ run. limited_to (λ _. all_but panics) this-clauses run }
        {
            0
        }
    };
}

entry!();

// ---- A clause beside a spec would be dropped: SpecNotAlone

pub fn f(x: u8) -> u8
    ensures { result ≡ 7 }
    spec { λ run. terminates run }
{
    x
}

// ---- So would a mark: SpecNotAlone

#[total]
pub fn f(x: u8) -> u8
    spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x) }
{
    x
}

// ---- A bound can't hold a method's spec: MisplacedSpec

pub trait Job {
    fn run(&self) -> u8
        spec { λ run. terminates run };
}

// ---- The program's claim would leave out a spec: MisplacedSpec

fn main() -> u8
    spec { λ run. terminates run }
{
    0
}

// ---- A program's claim holds only one triple: MisplacedSpec

fn main() -> u8
    spec { λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤) × total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ _. ⊥) }
{
    0
}

// ---- An operator could rewrite main's triple: MoreThanTriple

fn main() -> u8
    spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ result. result ≡ 1) ⋀ ⊤ }
{
    0
}

// ---- So could a word in the run's place: MoreThanTriple

fn main() -> u8
    spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run' (λ _ result. result ≡ 1) }
{
    0
}

// ---- A closure's clause would see a rewritten triple: MoreThanTriple
// Described: a closure has no description to lack.

fn f() -> u8 {
    let g = || -> u8
        spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ _ result. result ≡ 1) also ⊤ }
    {
        0
    };
    g()
}

// ---- An operator could rewrite a trait's triple: MoreThanTriple

pub trait Job {
    fn run(&self)
        spec { λ run. partial (λ _ _. no_effects) (λ _ _. ⊤) run (λ _ _ _. ⊤) ⋀ ⊤ };
}

// ---- Or an impl's: MoreThanTriple

pub trait Job {
    fn run(&self);
}

impl Job for u8 {
    fn run(&self)
        spec { λ run. total (λ _ _. no_effects) (λ _ _. Unit) run (λ _ _ _. Unit) ⋀ ⊤ }
    {
    }
}

// ---- Nothing would prove the precondition of main's triple: RequiresNothing

fn main() -> u8
    spec { λ run. total (λ _. panics_only_if ⊥) (λ _. ⊥) run (λ _ result. result ≡ 3) }
{
    0
}

// ---- A program's claim has no condition for a panic: LimitsOnlyPanics

fn main() -> u8
    spec { λ run. partial (λ _. panics_only_if (1 < 2)) (λ _. ⊤) run (λ _ _. ⊤) }
{
    0
}

// ---- Nor any other limit, which no verdict would state: LimitsOnlyPanics

fn main() -> u8
    spec { λ run. partial (λ _. no_effects) (λ _. ⊤) run (λ _ _. ⊤) }
{
    0
}

// ---- The triple of main is about no particular call: lock_limit

fn main() -> u8
    spec { λ run. partial (λ _. panics_only_if ⊥) (λ _. ⊤) run (λ call result. result ≡ call.lock_limit) }
{
    0
}

// ---- An unconfined main may exit without meeting its triple: PromiseOfUnconfinedMain

#[unconfined]
fn main() -> u8
    spec { λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ result. result ≡ 0) }
{
    0
}

// ---- A closure may have one triple: accepted

fn f() -> u8 {
    let g = |x: u8| -> u8
        spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x) }
    {
        x
    };
    g(1)
}

// ---- A closure's clause would see only the first of two triples: MisplacedSpec
// Described: a closure has no description to lack.

fn f() -> u8 {
    let g = |x: u8| -> u8
        spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x) × terminates run }
    {
        x
    };
    g(1)
}

// ---- A closure's clause would see nothing beside its spec: SpecNotAlone
// Described: a closure has no description to lack.

fn f() -> u8 {
    let g = |x: u8| -> u8
        ensures { ⊥ }
        spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x) }
    {
        x
    };
    g(1)
}

// ---- A closure's clause would see its parameters swapped: MisplacedBinder
// Described: a closure has no description to lack.

fn f() -> u8 {
    let g = |x: u8, y: u8| -> u8
        spec { λ run. partial (λ _ _ _. any_effects) (λ _ _ _. ⊤) run (λ _ y x result. result ≡ y) }
    {
        x
    };
    g(1, 1)
}

// ---- A closure's clause would see its parameter under a capture's name: MisplacedBinder
// Described: a closure has no description to lack.

fn f(limit: u8) -> u8 {
    let g = move |x: u8| -> u8
        spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ limit result. result ≤ limit) }
    {
        if limit == 0 { 0 } else { x }
    };
    g(1)
}

// ---- A closure's triple is about no particular call: lock_limit

fn f() -> u8 {
    let g = |x: u8| -> u8
        spec { λ run. partial (λ _ _. any_effects) (λ call _. 0 < call.lock_limit) run (λ _ _ _. ⊥) }
    {
        x
    };
    g(1)
}

// ---- Each form of spec: accepted

pub trait Score {
    ghost value: { Self → ℕ };

    fn score(&self) -> u8;
}

pub fn generic<T: Score>(x: &mut T) -> u8
    spec {
        λ call. terminates call
            × (total (λ _ _. panics_only_if (Lift ⊥)) (λ _ x. T-Score.value x.old < 9) call λ _ x _. x.new ≡ x.old)
            × partial (λ _ _. any_effects) (λ _ _. ⊤) call λ _ x result. result ≡ T-Score.value x.old
    }
{
    0
}

pub fn no_triple(x: u8)
    spec { λ run. terminates run }
{
}

pub fn no_product(x: u8) -> u8
    spec { λ run. terminates run → partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ x result. result ≡ x) }
{
    x
}

// ---- A spec would cancel its crate's termination: SpecNotAlone

#![total]

pub fn f()
    spec { λ run. ⊤ }
{
    loop {}
}

// ---- A spec would cancel its crate's freedom from panics: SpecNotAlone

#![never_panics]

pub fn f()
    spec { λ run. terminates run }
{
}

// ---- A function may leave its crate's mark: accepted

#![total]

#[partial]
pub fn f()
    spec { λ run. terminates run }
{
}

// ---- A condition swaps two parameters: MisplacedBinder

pub fn f(x: u8, y: u8) -> u8
    spec { λ run. total (λ _ _ _. panics_only_if ⊥) (λ _ _ _. ⊤) run (λ _ y x result. result ≡ x) }
{
    y
}

// ---- A condition calls a parameter the result: MisplacedBinder

pub fn f(x: u8) -> u8
    spec { λ run. partial (λ _ _. any_effects) (λ _ x. x < 5) run (λ _ result _. result < 5) }
{
    200
}

// ---- A total function would be allowed to panic: GuaranteeTwice

#[total]
pub fn f()
    panics_only_if { ⊤ }
{
    abort()
}

// ---- A limit may stand beside other clauses: accepted

pub fn f(x: u8) -> u8
    ghost most: { ℕ }
    requires { x ≤ most }
    ensures { result ≤ most }
    spec { λ run. limited_to (λ _ _. no_effects) this-clauses run }
{
    x
}

// ---- A limit may stand beside a panics_only_if: accepted

pub fn f()
    panics_only_if { ⊥ }
    spec { λ run. limited_to (λ _. any_effects) this-clauses run }
{
}

// ---- A trait has one member for both: GuaranteeTwice
// Described: the description has both.

pub trait Get {
    fn get(&self) -> u8;
}

impl Get for u8 {
    fn get(&self) -> u8
        panics_only_if { ⊥ }
        spec { λ run. limited_to (λ _ _. any_effects) this-clauses run }
    {
        0
    }
}

// ---- A limit can say what its own mark does: GuaranteeTwice

#[never_panics]
pub fn f()
    spec { λ run. limited_to (λ _. any_effects) this-clauses run }
{
}

// ---- One of two limits would be ignored: DuplicateClauseName

pub fn f()
    spec { λ run. limited_to (λ _. any_effects) this-clauses run }
    spec { λ run. limited_to (λ _. no_effects) this-clauses run }
{
}

// ---- A function around a limit could change it: SpecNotAlone

pub fn f()
    spec { λ run. (λ it. it) (limited_to (λ _. no_effects) this-clauses run) }
{
}

// ---- A ghost can't hide limited_to: AmbiguousName

pub fn f()
    ghost limited_to: { ℕ }
    spec { λ run. limited_to (λ _. no_effects) this-clauses run }
{
}

// ---- Each impl gives its own limit: GuaranteeOnTrait

pub trait Quiet {
    fn f(&self)
        spec { λ run. limited_to (λ _ _. no_effects) this-clauses run };
}

// ---- A limit wouldn't cover the future: MisplacedSpec

pub async fn f()
    spec { λ run. limited_to (λ _. no_effects) this-clauses run }
{
}

// ---- A program's claim may have a limit: accepted

fn main() -> u8
    spec { λ run. limited_to (λ _. no_effects) this-clauses run }
{
    0
}

// ---- Nothing passes main an argument: SignatureOfMain

fn main(status: u8) -> u8 {
    status
}

// ---- Nothing passes main a type: GenericMain

fn main<T>() -> u8 {
    0
}

// ---- A first clause with no name is called value: DuplicateClauseName
// Described: antt refuses the description.

pub fn f() -> u8
    ensures { result ≡ 1 }
    ensures value { result ≤ 1 }
{
    1
}

// ---- A spec names the other clauses: accepted

pub fn f(n: u8) -> u8
    requires { 0 < n }
    ensures { result ≡ n }
    spec { λ run. total (λ _ _. no_effects) requires run ensures }
{
    n
}

// ---- Such a spec has a second triple: NotOneTripleOfClauses

pub fn f()
    spec {
        λ run. total (λ _. no_effects) requires run ensures
          × partial (λ _. any_effects) requires run ensures
    }
{
}

// ---- Such a spec has a premise: NotOneTripleOfClauses

pub fn f()
    spec { λ run. ⊥ → total (λ _. no_effects) requires run ensures }
{
}

// ---- Such a spec would weaken a mark: MarkBesideSpec

#[total]
pub fn f()
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
}

// ---- Such a spec would replace a clause: MarkBesideSpec

pub fn f()
    panics_only_if { ⊥ }
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
}

// ---- Such a spec swaps two parameters: MisplacedBinder

pub fn f(a: u8, b: u8)
    spec { λ run. partial (λ _ b a. panics_only_if (Lift (a < b))) requires run ensures }
{
}

// ---- A parameter would hide a word of such a spec: AmbiguousName

pub fn f(any_effects: u8)
    spec { λ run. partial (λ _ _. any_effects) requires run ensures }
{
}

// ---- Such a spec is on a trait's method: MisplacedSpecOfClauses

pub trait Run {
    fn run(&self)
        spec { λ run. partial (λ _ _. any_effects) requires run ensures };
}

// ---- Such a spec is on an async fn: MisplacedSpecOfClauses

pub async fn f()
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
}

// ---- So is a whole spec, which its future's methods see too: MisplacedSpec

pub async fn f()
    spec { λ run. partial (λ _. any_effects) (λ _. ⊤) run (λ _ _. ⊤) }
{
}

// ---- Such a spec would be assumed: MisplacedSpecOfClauses

unsafe extern "C" {
    pub unsafe fn flush()
        spec { λ run. partial (λ _. any_effects) requires run ensures };
}

// ---- Such a spec is on an unconfined main: MisplacedSpecOfClauses

#[unconfined]
fn main()
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
}

// ---- Such a spec lets main panic in a crate that never does: NotSpecOfMark

#![never_panics]

fn main()
    spec { λ run. partial (λ _. any_effects) requires run ensures }
{
}

// ---- Such a spec says more than a mark, on main: NotSpecOfMark

fn main()
    spec { λ run. partial (λ _. no_effects) requires run ensures }
{
}

// ---- Such a spec says more than a mark, on an impl of a generic method: NotSpecOfMark

pub trait Take {
    fn take<T>(&self, it: &T);
}

impl Take for u8 {
    fn take<T>(&self, it: &T)
        spec { λ run. total (λ _ _ _. no_effects) requires run ensures }
    {
    }
}

// ---- An operator follows a mark's limit there: NotSpecOfMark

pub trait Take {
    fn take<T>(&self, it: &T);
}

impl Take for u8 {
    fn take<T>(&self, it: &T)
        spec {
            λ run. partial (λ call _ _. panics_only_if (bounds-panic call) and_only no_effects)
                requires run ensures
        }
    {
    }
}

// ---- Such a spec starts from its ensures: NotOneTripleOfClauses

pub fn f()
    requires { ⊥ }
    spec { λ run. total (λ _. let _ = requires in no_effects) ensures run ensures }
{
}
