// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! More sections like `refused.rt`'s, about a trait's contracts.

// ---- A method names a type through a bound that leads back to its trait: BoundOnCycle

pub trait Part<K: Kit> {
    fn other(&self) -> K::Wheel;
}

pub trait Kit {
    type Wheel: Part<Self>;
}

// ---- A trait's spec binds its impls: accepted

pub trait Zero {
    fn zero(&self) -> u8
        spec { λ run. total (λ _ _. panics_only_if (Lift ⊥)) (λ _ _. ⊤) run (λ _ _ result. result ≡ 0) };
}

impl Zero for bool {
    fn zero(&self) -> u8 {
        0
    }
}

// ---- Under its trait's spec, an impl can't allow a panic: SpecNotAlone
// Described: antt refuses the description.

pub trait Zero {
    fn zero(&self) -> u8
        spec { λ run. total (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ _ result. result ≡ 0) };
}

impl Zero for bool {
    fn zero(&self) -> u8
        panics_only_if { ⊤ }
    {
        0
    }
}

// ---- Under its trait's spec, an impl's mark would be lost: SpecNotAlone
// Described: antt refuses the description.

pub trait Zero {
    fn zero(&self) -> u8
        spec { λ run. partial (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ _ result. result ≡ 0) };
}

impl Zero for bool {
    #[total]
    fn zero(&self) -> u8 {
        0
    }
}

// ---- A bound can't hold a conjunct that is no triple: MisplacedSpec

pub trait Zero {
    fn zero(&self) -> u8
        spec { λ run. partial (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ _ _. ⊤) × terminates run };
}

// ---- An impl's own spec would reach no caller: MisplacedSpec

pub trait Zero {
    fn zero(&self) -> u8;
}

impl Zero for bool {
    fn zero(&self) -> u8
        spec { λ run. terminates run }
    {
        0
    }
}

// ---- A drop may release a lock, beside the contract that its mark gives it: accepted

pub struct Unlocks(u8);

impl Drop for Unlocks {
    #[total]
    fn drop(&mut self)
        spec {
            λ run. releasing (λ _ _. no_effects) (λ _ _. record {
                is_owed = false;
                level = 0;
                promise = record {
                    name = 0;
                    futex = record { address = 0; level = 0; place = 0; sole = None; credits = 0 };
                };
            }) run
        }
    {
    }
}

// ---- Any other triple of a drop that binds its account would reach no caller: ClauseOnImplMethod
// Described: the description claims the spec, beside the plain contract.

pub struct Unlocks(u8);

impl Drop for Unlocks {
    fn drop(&mut self)
        spec { λ run. total_triple (λ _ _ _. no_effects) (λ _ _ _. ⊤) run (λ _ _ _ _ _. ⊤) }
    {
    }
}

// ---- An impl's triple gives its members: accepted

pub trait Step {
    fn step(&self);
}

pub trait QuietStep: Step {
    ghost ends: { (call : _) (it : _) → Self-Step.step-total_if call it };
    ghost is_quiet: { (call : _) (it : _) (operation : _) → Self-Step.step-allows call it operation → ⊥ };
}

impl Step for bool {
    fn step(&self)
        spec { λ run. total (λ _ _. no_effects) (λ _ _. Unit) run (λ _ _ _. Unit) }
    {
    }
}

impl QuietStep for bool {
    ghost ends = { λ _ _. tt };
    ghost is_quiet = { λ _ _ _ does. does.lower };
}

// ---- It can't ask for more than its trait: requires

pub trait Step {
    fn step(&self);
}

impl Step for bool {
    fn step(&self)
        spec { λ run. total (λ _ _. no_effects) (λ _ self. Lift (self.now ≡ true)) run (λ _ _ _. Unit) }
    {
    }
}

// ---- Nor promise more, which nothing would prove: ensures

pub trait Step {
    fn step(&self);
}

impl Step for bool {
    fn step(&self)
        spec { λ run. total (λ _ _. no_effects) (λ _ _. Unit) run (λ _ _ _. Lift ⊥) }
    {
    }
}

// ---- It has only one triple: ClauseOnImplMethod

pub trait Step {
    fn step(&self);
}

impl Step for bool {
    fn step(&self)
        spec { λ run. total (λ _ _. no_effects) (λ _ _. Unit) run (λ _ _ _. Unit) × terminates run }
    {
    }
}

// ---- A member can't hide a limit's word: AmbiguousName

pub trait Step {
    ghost no_effects: { ℕ };

    fn step(&self)
        spec { λ run. partial (λ _ _. any_effects) (λ _ _. ⊤) run (λ _ _ _. ⊤) };
}

// ---- No other trait's method may release a lock: MisplacedSpec

pub trait Close {
    fn drop(self);
}

impl Close for bool {
    fn drop(self)
        spec { λ run. releasing (λ _ _. no_effects) (λ _ self. self) run }
    {
    }
}

// ---- An impl can't ask for more memory than its trait: ClauseOnImplMethod

pub trait Zero {
    fn zero(&self);
}

impl Zero for bool {
    fn zero(&self)
        requires* { anything }
    {
    }
}

// ---- A trait's method has no IO clauses: ClausesConflict

pub trait Zero {
    fn zero(&self)
        ensures io { io.new ≡ io.old };
}

// ---- A default method would assume that it ends: TotalDefaultMethod

pub trait Zero {
    fn zero(&self) -> u8
        spec { λ run. total (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ _ _. ⊥) }
    {
        self.zero()
    }
}

// ---- A trait's spec would lose its last words: MisplacedSpec

pub trait Zero {
    ghost limit: { ℕ };

    fn zero(&self) -> u8
        spec { λ run. partial (λ _ _. panics_only_if ⊥) (λ _ _. ⊤) run (λ _ _ result. result ≤ limit) where limit = 0 };
}

// ---- A law may cite when a supertrait's method ends: accepted

pub trait Step {
    fn step(&self);
}

pub trait TotalStep: Step {
    ghost ends: { (call : _) (it : _) → Self-Step.step-total_if call it };
}

impl Step for bool {
    #[total]
    fn step(&self) {}
}

impl TotalStep for bool {
    ghost ends = { λ _ _. tt };
}

// ---- That law fails if the method isn't total: ⊥

pub trait Step {
    fn step(&self);
}

pub trait TotalStep: Step {
    ghost ends: { (call : _) (it : _) → Self-Step.step-total_if call it };
}

impl Step for bool {
    fn step(&self) {}
}

impl TotalStep for bool {
    ghost ends = { λ _ _. tt };
}

// ---- An impl would inherit a body that is proved for another member: OverriddenUnderDefault

pub trait Exact {
    ghost len_gives: { Self → ℕ → Type 0 } = { λ _ _. ⊤ };

    fn len(&self) -> usize
        ensures { len_gives self.now result }
    {
        0
    }
}

impl Exact for u8 {
    ghost len_gives = { λ _ len. len ≡ 1 };
}

// ---- It may if the clause could hold for any member: accepted

pub trait Hinted {
    ghost left: { Self → ℕ } = { λ _. 0 };

    fn hint(&self) -> usize
        ensures { result ≤ left self.now }
    {
        0
    }
}

impl Hinted for u8 {
    ghost left = { λ it. it };
}

// ---- A default body may be total: accepted

pub trait Source {
    #[total]
    fn skip(&mut self) -> u8 {
        self.next()
    }

    fn next(&mut self) -> u8;
}

// ---- A clause on a trait's async method would be about its future: ClauseOnAsyncMethod

pub trait Source {
    async fn get(&self) -> u8
        ensures { ⊥ };
}

// ---- A type's values can't depend on what an impl's method returns: OpaqueInTrait

pub trait Makes {
    async fn make(&self) -> u8;
}

impl Makes for u8 {
    async fn make(&self) -> u8 {
        0u8
    }
}

pub struct Holder<M: Makes>(M);

pub struct Outer(Holder<u8>);

// ---- An async impl would drop its trait's ensures: ClauseOnAsyncMethod
// Described: antt refuses the description.

pub trait Source {
    fn get(&self) -> impl core::future::Future<Output = u8> + Drop
        ensures { ⊥ };
}

impl Source for u8 {
    async fn get(&self) -> u8 {
        0
    }
}
