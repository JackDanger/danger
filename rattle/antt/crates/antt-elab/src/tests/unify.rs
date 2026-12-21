// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unification seen through texts (spec §5). The rules one by one are in antt's `tests/unifier_rules.rs`.

use super::growth::grows_less_than;
use crate::session::Status;

const WAITS: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

data At (n : ℕ) : Type 0 where
  at : At n

both : ℕ → ℕ → ℕ
both a b = a

";

/// What a declaration leaves open is told in time that goes by how much it is: blanks that nothing decides, and terms that wait for one blank, with another solved or not.
#[test]
fn what_is_left_open_is_told_by_its_number() {
    grows_less_than(6, [1000, 4000], Status::Unsolved, |n| {
        format!(
            "{WAITS}t : ℕ\nt = {}zero{}\n",
            "both _ (".repeat(n),
            ")".repeat(n)
        )
    });
    for solved in ["", "let k : ℕ = _ in let e : At k = a in "] {
        grows_less_than(6, [1000, 4000], Status::Unsolved, |n| {
            let waits = "both (f a) (".repeat(n);
            format!(
                "{WAITS}t : At zero → ℕ\nt a = let m : ℕ = _ in let f : At (pred m) → ℕ = λ x. zero in {solved}{waits}zero{}\n",
                ")".repeat(n)
            )
        });
    }
}

/// A comparison that waits holds no copy of the faces and binders under which it was made: the memory that 400 of them add does not go by the number of faces, and their steps grow about as it does.
#[test]
fn a_comparison_that_waits_shares_its_context() {
    let cost = |faces: usize, waits: usize| {
        let each = |f: &dyn Fn(usize) -> String| String::from_iter((0..faces).map(f));
        let text = format!(
            "{WAITS}t : At zero → ℕ\nt a = let m : ℕ = _ in let f : At (pred m) → ℕ = λ x. zero in \
             let g : {}{}ℕ = λ {}. {}zero{} in let e : At m = a in zero\n",
            each(&|k| format!("(i{k} : 𝕀) → ")),
            each(&|k| format!("[ i{k} = 0 ] → ")),
            each(&|k| format!("i{k} ")),
            "both (f a) (".repeat(waits),
            ")".repeat(waits)
        );
        let it = super::growth::cost(text, Status::Admitted);
        [it.steps[0], it.bytes[0]]
    };
    let [few, many] = [100, 400].map(|faces| {
        let (with, without) = (cost(faces, 400), cost(faces, 0));
        [with[0] - without[0], with[1] - without[1]]
    });
    assert!(
        // (tables are weighed from time to time, some 2 MB; a copy of 400 faces for each took 9 MB)
        many[0] < 6 * few[0] && many[1] < few[1] + 4_000_000,
        "steps and bytes: {few:?} under 100 faces, {many:?} under 400"
    );
}

const CHURCH: &str = "\
abbrev Nat : Type 3
Nat = (N : Type 2) → (N → N) → N → N

abbrev n2 : Nat
n2 = λ N s z. s (s z)

abbrev n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))

abbrev mul : Nat → Nat → Nat
mul a b = λ N s z. a N (b N s) z

abbrev n10 : Nat
n10 = mul n2 n5

abbrev n10b : Nat
n10b = mul n5 n2

abbrev n13 : Nat
n13 = λ N s z. s (s (s (n10 N s z)))

abbrev n26 : Nat
n26 = mul n2 n13

abbrev n26b : Nat
n26b = mul n13 n2

abbrev Tree : Type 2
Tree = (T : Type 1) → (T → T → T) → T → T

abbrev leaf : Tree
leaf = λ T n l. l

abbrev node : Tree → Tree → Tree
node t1 t2 = λ T n l. n (t1 T n l) (t2 T n l)

abbrev fullTree : Nat → Tree
fullTree n = n Tree (λ t. node t t) leaf

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
refl {a = a} = λ i. a

abbrev cong : {x y : Nat} (f : Nat → Tree) → Path {3} Nat x y → Path {2} Tree (f x) (f y)
cong f p = λ i. f (p i)
";

/// `cong fullTree refl` against `fullTree n ≡ fullTree n'`
/// for two spellings n, n' of one Church numeral — smalltt's conv_eval `TreeConv` shape, where
/// unfolding `fullTree` costs 2ⁿ. The only equation determining cong's implicit endpoint is
/// `fullTree ?x ≡ fullTree n26`; reading `?x := n26` off it would be first-order approximation
/// under a definition head (§5.3's table: refused — `fullTree` need not be injective), so the
/// declaration ends UNSOLVED — and quickly: the comparison unfolds to weak head normal form only
/// and then waits on ?x's non-pattern spine. With the endpoints written the program is admitted,
/// and `fullTree`'s body is never looked through: two applications of one definition compare
/// spine-first, and `refl`'s obligation is `n26 ≡ n26b` on the numerals alone.
#[test]
fn cong_under_a_definition_head_is_not_approximated() {
    use crate::session::check_file;
    let src = format!(
        "{CHURCH}
abbrev bad : Path {{2}} Tree (fullTree n26) (fullTree n26b)
bad = cong fullTree refl

abbrev good : Path {{2}} Tree (fullTree n26) (fullTree n26b)
good = cong {{x = n26}} {{y = n26b}} fullTree refl
"
    );
    antt_terms::with_large_stack(move |_| {
        let started = super::OnCpu::start();
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let elapsed = started.elapsed();
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("declared");
        for d in &c.decls {
            if d.name != "bad" {
                assert_eq!(d.status, Status::Admitted, "{d:?}");
            }
        }
        assert_eq!(get("bad").status, Status::Unsolved, "{:?}", get("bad"));
        // 2²⁶ node comparisons would take minutes; the whole file takes well under a second
        assert!(
            elapsed < std::time::Duration::from_secs(20),
            "[needs a calm machine] the file took {elapsed:?}: something normalized a full tree"
        );
        // `good`'s verdict rests on no look-through of fullTree (nor of node/leaf)
        let good = c.globals.lookup(&super::own("good")).expect("admitted");
        let def = c.globals.def(good).expect("a definition");
        let bodies: Vec<&str> = (def.trace.reads.iter())
            .filter(|r| r.kind == antt_terms::trace::ReadKind::Body)
            .map(|r| &**c.globals.items().name_of(r.item()).expect("held"))
            .collect();
        let none_of = ["fullTree", "node", "leaf"].map(super::own);
        assert!(
            !bodies.iter().any(|b| none_of.iter().any(|n| n == b)),
            "looked through: {bodies:?}"
        );
    });
}

/// A split field of FUNCTION type met under a further application — `((?p …).0) y` — zonks to a
/// β-redex unless the zonk replays the frames beyond the metavariable's own arguments in order
/// (ι for the projection of the record literal ?p became, then β for the application of the λ
/// its field was solved by); the kernel infers neither redex. Here the synthesized type of
/// `g _`, which an unannotated `let` writes into the term, holds that shape. (And a nested
/// record met two projections deep splits twice at a use.)
#[test]
fn a_split_function_field_under_an_application_zonks_to_no_redex() {
    use crate::session::check_file;
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

abbrev g : (p : (ℕ → ℕ) × ℕ) → ((y : ℕ) → IsZero (p.0 y)) → IsZero p.1 → ℕ
g p h w = zero

abbrev use2 : (f0 : ℕ → ℕ) → ((y : ℕ) → IsZero (f0 y)) → ℕ
use2 f0 q = let r = g _ in r (λ y. q y) isZero

abbrev nestE : (p : (ℕ × ℕ) × ℕ) → IsZero p.0.0 → IsZero p.0.1 → IsZero p.1 → ℕ
nestE p a b c = zero

abbrev useN : ℕ
useN = nestE _ isZero isZero isZero
";
    antt_terms::with_large_stack(move |_| {
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{d:?}");
        }
    });
}

/// The same for an EXTENSION application: a path-typed metavariable met under `@ i` in a type the
/// elaborator wrote into the term before the metavariable was solved (by η through that very
/// application, to `⟨i⟩ q i`) zonks to `(⟨i⟩ q i) @ i` unless the zonk β-reduces it — the kernel
/// does not infer an applied abstraction.
#[test]
fn a_path_metavariable_under_an_application_zonks_to_no_redex() {
    use crate::session::check_file;
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev h : (p : Path ℕ zero zero) → ((i : 𝕀) → IsZero (p i)) → ℕ
h p k = zero

abbrev useP : (q : Path ℕ zero zero) (z : (i : 𝕀) → IsZero (q i)) → ℕ
useP q z = let r = h _ in r z
";
    antt_terms::with_large_stack(move |_| {
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{d:?}");
        }
    });
}

/// A type FAMILY implicit met only applied — `{B : ℕ → Type ℓ}` through `B n` — is solved through
/// its application (`?B x̄ n := fam n`), and its universe obligation is recorded at that depth
/// too, so the level `ℓ` is inferred whether the family was met whole or applied (before, only a
/// solution at exactly the telescope's arity owed its universe, and `app0 g` ended "unsolved ℓ"
/// where `app0 (λ n. …)` did not).
#[test]
fn an_applied_type_family_owes_its_universe() {
    use crate::session::check_file;
    let src = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub app0 {ℓ} : {B : ℕ → Type ℓ} → ((n : ℕ) → B n) → B zero
app0 f = f zero

abbrev pub fam : ℕ → Type 0
fam n = ℕ

abbrev pub g : (n : ℕ) → fam n
g n = suc n

abbrev pub «use» : fam zero
«use» = app0 g

abbrev pub use2 : ℕ
use2 = app0 (λ n. suc n)

abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev pub funext {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} (f g : (x : A) → B x) → ((x : A) → Path (B x) (f x) (g x)) → Path ((x : A) → B x) f g
funext f g h = λ i x. h x i

abbrev pub same : Path ((n : ℕ) → fam n) g g
same = funext g g (λ x i. g x)

abbrev pub Pred {ℓ} : Type 0 → Type (ℓ + 1)
Pred A = A → Type ℓ

abbrev pub app1 {ℓ} : {P : Pred {ℓ} ℕ} → ((n : ℕ) → P n) → P zero
app1 f = f zero

abbrev pub useD : fam zero
useD = app1 g
";
    // (`funext`'s {B : A → Type ℓ'} is the library's case: met as `B x` only, ℓ' owed through it;
    // `app1`'s family is declared through a DEFINITION, `Pred ℕ = ℕ → Type ℓ` — the level and
    // the binder's type are read off the type's value, so it owes its universe the same)
    antt_terms::with_large_stack(move |_| {
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{d:?}");
        }
    });
}

/// Surface: an explicit `_` for a FUNCTION into a record, met only as `(f y).0` and `(f y).1`
/// under binders, is inferred; so is one into a record whose field is again a function into a
/// record, met as `((p y).0 z).0` etc. (two splits). (The declaration check still refuses the
/// implicit spelling of this shape — its follow-up.)
#[test]
fn a_function_into_records_met_applied_and_projected_is_inferred() {
    use crate::session::check_file;
    let src = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data IsZero : ℕ → Type 0 where
  isZero : IsZero zero

abbrev pub g : (p : ℕ → ℕ × ℕ) → ((y : ℕ) → IsZero (p y).0) → ((y : ℕ) → IsZero (p y).1) → ℕ
g p h k = zero

abbrev pub «use» : ℕ
«use» = g _ (λ y. isZero) (λ y. isZero)

abbrev pub h : (p : ℕ → (ℕ → ℕ × ℕ) × ℕ) → ((y z : ℕ) → IsZero ((p y).0 z).0) → ((y z : ℕ) → IsZero ((p y).0 z).1) → ((y : ℕ) → IsZero (p y).1) → ℕ
h p a b c = zero

abbrev pub use2 : ℕ
use2 = h _ (λ y z. isZero) (λ y z. isZero) (λ y. isZero)
";
    antt_terms::with_large_stack(move |_| {
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{d:?}");
        }
    });
}
