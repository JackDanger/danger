// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tuple pattern at a type that is not yet known says that the type is a product, where nothing else can decide it any more
//! (spec §4.4, §4.5). And a projection of a variable in a metavariable's spine is a variable of its own (spec §5.3, §5.9).

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file_with};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

plus : ℕ → ℕ → ℕ
plus a b = a

both : {G : Type 0} → (G → ℕ) → (G → ℕ) → ℕ
both f g = zero

app : {A : Type 0} → (A → ℕ) → A → ℕ
app f a = f a

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRELUDE}{src}");
    antt_terms::with_large_stack(move |stack| f(&check_file_with(&src, CheckOptions::on(stack))))
}

fn status(c: &Checked, name: &str) -> Status {
    c.decls.iter().find(|d| d.name == name).expect(name).status
}

fn refused(c: &Checked, name: &str) -> Vec<EK> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    d.errors.iter().map(|e| e.kind.clone()).collect()
}

/// What `name` still owes, as the report describes it.
fn owed(c: &Checked, name: &str) -> Vec<String> {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    (d.obligations.iter().map(|o| o.origin.describe.clone())).collect()
}

/// Nothing but the two patterns says what `{G}` is. Its components' types are then decided by their uses.
#[test]
fn the_pattern_says_that_the_domain_is_a_product() {
    let src = "\
two : ℕ
two = both (λ (x, y). x) (λ (x, y). suc y)

three : ℕ
three = both (λ (x, y, z). plus x z) (λ (x, y, z). y)

nested-first : ℕ
nested-first = both (λ ((x, y), z). plus x z) (λ ((x, y), z). y)

nested-second : ℕ
nested-second = both (λ (z, (x, y)). plus x z) (λ (z, (x, y)). y)

both' {ℓ} : {G : Type ℓ} → (G → ℕ) → (G → ℕ) → ℕ
both' f g = zero

at-a-level-parameter : ℕ
at-a-level-parameter = both' (λ (x, y). x) (λ (x, y). suc y)

a-let-pattern : ℕ
a-let-pattern = both (λ q. let (x, y) = q in x) (λ (x, y). suc y)

outside-any-application : ℕ
outside-any-application = let f : _ → ℕ = λ (x, y). plus x y in f (zero, zero)
";
    with(src, |c| {
        for name in [
            "two",
            "three",
            "nested-first",
            "nested-second",
            "at-a-level-parameter",
            "a-let-pattern",
            "outside-any-application",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?}",
                owed(c, name)
            );
        }
    });
}

/// It waits first. What a later argument or the expected type decides is decided by that, and a clash is told as it was.
#[test]
fn what_else_can_decide_the_domain_decides_it() {
    let src = "\
a-later-argument : ℕ × ℕ → ℕ
a-later-argument p = app (λ (x, y). x) p

a-later-clash : ℕ → ℕ
a-later-clash k = app (λ (x, y). x) k

an-inner-one-waits-for-its-own-call : ℕ × ℕ → ℕ
an-inner-one-waits-for-its-own-call q = both (λ (x, y). app (λ (u, v). u) q) (λ (x, y). plus x y)
";
    with(src, |c| {
        assert_eq!(status(c, "a-later-argument"), Status::Admitted);
        assert_eq!(refused(c, "a-later-clash"), [EK::ExpectedRecord]);
        let inner = "an-inner-one-waits-for-its-own-call";
        assert_eq!(status(c, inner), Status::Admitted, "{:?}", owed(c, inner));
    });
}

/// A component that no use decides is owed, and the report says which it is.
#[test]
fn a_component_that_nothing_decides_is_owed() {
    let src = "\
f : ℕ
f = both (λ (x, y). x) (λ (x, y). suc x)
";
    with(src, |c| {
        assert_eq!(status(c, "f"), Status::Unsolved);
        let owed = owed(c, "f");
        assert!(
            owed.iter().any(|o| o.starts_with("the type of the component `.1` of the implicit argument {G} of `both` (a `×` type of 2 components")),
            "{owed:?}"
        );
    });
}

/// A component's type may hang on an earlier component: `v : ?A₁ p.0` for the pair's unseen variable `p`, and `?A₁ p.0 ≟ Vec ℕ p.0` is
/// solved, since `p.0` has a position in that spine.
#[test]
fn a_components_type_may_hang_on_an_earlier_component() {
    let src = "\
len : (n : ℕ) → Vec ℕ n → ℕ
len n v = n

len₂ : (n m : ℕ) → Vec ℕ (plus n m) → ℕ
len₂ n m v = n

one : {G : Type 0} → (G → ℕ) → ℕ
one f = zero

one' {ℓ} : {G : Type ℓ} → (G → ℕ) → ℕ
one' f = zero

two : ℕ
two = one (λ (n, v). len n v)

at-a-level-parameter : ℕ
at-a-level-parameter = one' (λ (n, v). len n v)

three : ℕ
three = one (λ (n, m, v). len₂ n m v)

nested : ℕ
nested = one (λ ((a, b), c). plus b (len a c))

a-let-pattern : ℕ
a-let-pattern = one (λ q. let (n, v) = q in len n v)

written-as-blanks : ℕ
written-as-blanks = one {G = (n : _) × _} (λ (n, v). len n v)

first : {A : Type 0} → (n : ℕ) → Vec A n → A → A
first n v a = a

beside-an-implicit-made-under-the-pattern : ℕ
beside-an-implicit-made-under-the-pattern = one (λ (n, v). first n v zero)
";
    with(src, |c| {
        for name in [
            "two",
            "at-a-level-parameter",
            "three",
            "nested",
            "a-let-pattern",
            "written-as-blanks",
            "beside-an-implicit-made-under-the-pattern",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
        }
    });
}

/// What the spine does not hold stays out of scope: the variable itself, and another of its projections. Such a pair waits, and nothing is chosen.
#[test]
fn what_the_spine_does_not_hold_is_not_in_scope() {
    let src = "\
data T : ℕ × ℕ → Type 0 where
  mk : (p : ℕ × ℕ) → T p

see : (p : ℕ × ℕ) → T p → ℕ
see p t = zero

pair : (B : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 → ℕ) → ℕ
pair B f = zero

the-variable-itself : ℕ
the-variable-itself = pair _ (λ q b. see q b)

data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

see' : (n : ℕ) → U n → ℕ
see' n u = zero

another-projection : ℕ
another-projection = pair _ (λ q b. see' q.1 b)

-- (and the projection that the spine does hold is)
the-one-that-it-holds : ℕ
the-one-that-it-holds = pair _ (λ q b. see' q.0 b)
";
    with(src, |c| {
        for name in ["T", "see", "pair", "U", "see'"] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?}",
                refused(c, name)
            );
        }
        assert_eq!(status(c, "the-variable-itself"), Status::Unsolved);
        assert_eq!(status(c, "another-projection"), Status::Unsolved);
        assert_eq!(status(c, "the-one-that-it-holds"), Status::Admitted);
    });
}

/// Each projection goes to its own λ. Here two of one type stand in one spine and the right-hand side swaps them, so the solution is `λ a b. R b a`. The last
/// argument is checked at that solution applied to two numbers: one order is admitted and the other refused. (No kernel check would see
/// two stand-ins of one type confused: the outcome would be well typed.)
#[test]
fn each_projection_goes_to_its_own_binder() {
    let src = "\
data R : ℕ → ℕ → Type 0 where
  mk : (a b : ℕ) → R a b

see : (a b : ℕ) → R a b → ℕ
see a b r = zero

one-variable : (B : ℕ → ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 q.1 → ℕ) → B zero (suc zero) → ℕ
one-variable B f b = zero

of-one-variable : ℕ
of-one-variable = one-variable _ (λ q b. see q.1 q.0 b) (mk (suc zero) zero)

of-one-variable-confused : ℕ
of-one-variable-confused = one-variable _ (λ q b. see q.1 q.0 b) (mk zero (suc zero))

two-variables : (B : ℕ → ℕ → Type 0) → ((p q : ℕ × ℕ) → B p.0 q.0 → ℕ) → B zero (suc zero) → ℕ
two-variables B f b = zero

of-two-variables : ℕ
of-two-variables = two-variables _ (λ p q b. see q.0 p.0 b) (mk (suc zero) zero)

of-two-variables-confused : ℕ
of-two-variables-confused = two-variables _ (λ p q b. see q.0 p.0 b) (mk zero (suc zero))

deeper : (B : ℕ → ℕ → Type 0) → ((q : (ℕ × ℕ) × ℕ) → B q.0.0 q.0.1 → ℕ) → B zero (suc zero) → ℕ
deeper B f b = zero

of-a-deeper-path : ℕ
of-a-deeper-path = deeper _ (λ q b. see q.0.1 q.0.0 b) (mk (suc zero) zero)

of-a-deeper-path-confused : ℕ
of-a-deeper-path-confused = deeper _ (λ q b. see q.0.1 q.0.0 b) (mk zero (suc zero))

compared : (B : ℕ → ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 q.1) → B zero (suc zero) → ℕ
compared B f b = zero

swapped : (q : ℕ × ℕ) → R q.1 q.0
swapped q = mk q.1 q.0

of-a-binder-of-conversions : ℕ
of-a-binder-of-conversions = compared _ swapped (mk (suc zero) zero)

of-a-binder-of-conversions-confused : ℕ
of-a-binder-of-conversions-confused = compared _ swapped (mk zero (suc zero))
";
    with(src, |c| {
        for name in [
            "of-one-variable",
            "of-two-variables",
            "of-a-deeper-path",
            "of-a-binder-of-conversions",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
            let confused = format!("{name}-confused");
            assert_eq!(status(c, &confused), Status::Rejected, "{confused}");
        }
    });
}

/// A field of a declared record, or of a record type with labels and no name, gets its own binder in the solution, as a component of a product
/// does: two fields that the right-hand side swaps, as in the test above; a record of one field; a field whose type depends on the field before
/// it. Each `-confused` twin is refused because its last argument is checked at that solution, at other indices.
#[test]
fn a_field_with_a_name_goes_to_its_own_binder_too() {
    let src = "\
data R : ℕ → ℕ → Type 0 where
  mk : (a b : ℕ) → R a b

see : (a b : ℕ) → R a b → ℕ
see a b r = zero

record Two : Type 0 where
  fst : ℕ
  snd : ℕ

declared : (B : ℕ → ℕ → Type 0) → ((q : Two) → B q.fst q.snd → ℕ) → B zero (suc zero) → ℕ
declared B f b = zero

of-a-declared-record : ℕ
of-a-declared-record = declared _ (λ q b. see q.snd q.fst b) (mk (suc zero) zero)

of-a-declared-record-confused : ℕ
of-a-declared-record-confused = declared _ (λ q b. see q.snd q.fst b) (mk zero (suc zero))

labels : (B : ℕ → ℕ → Type 0) → ((q : record { x : ℕ; y : ℕ }) → B q.x q.y → ℕ) → B zero (suc zero) → ℕ
labels B f b = zero

of-labels-alone : ℕ
of-labels-alone = labels _ (λ q b. see q.y q.x b) (mk (suc zero) zero)

of-labels-alone-confused : ℕ
of-labels-alone-confused = labels _ (λ q b. see q.y q.x b) (mk zero (suc zero))

record One : Type 0 where
  only : ℕ

data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

seeU : (n : ℕ) → U n → ℕ
seeU n u = zero

one : (B : ℕ → Type 0) → ((q : One) → B q.only → ℕ) → B (suc zero) → ℕ
one B f b = zero

of-one-field : ℕ
of-one-field = one _ (λ q b. seeU q.only b) (mk' (suc zero))

of-one-field-confused : ℕ
of-one-field-confused = one _ (λ q b. seeU q.only b) (mk' zero)

record Sized : Type 0 where
  len : ℕ
  vec : Vec ℕ len

data S : (n : ℕ) → Vec ℕ n → Type 0 where
  mkS : (n : ℕ) → (v : Vec ℕ n) → S n v

seeS : (n : ℕ) → (v : Vec ℕ n) → S n v → ℕ
seeS n v s = zero

dependent : (B : (n : ℕ) → Vec ℕ n → Type 0) → ((q : Sized) → B q.len q.vec → ℕ) → B zero nil → ℕ
dependent B f b = zero

of-a-field-that-depends-on-another : ℕ
of-a-field-that-depends-on-another = dependent _ (λ q b. seeS q.len q.vec b) (mkS zero nil)

of-a-field-that-depends-on-another-confused : ℕ
of-a-field-that-depends-on-another-confused = dependent _ (λ q b. seeS q.len q.vec b) (mkS (suc zero) (cons zero zero nil))
";
    with(src, |c| {
        for name in [
            "of-a-declared-record",
            "of-labels-alone",
            "of-one-field",
            "of-a-field-that-depends-on-another",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
            let confused = format!("{name}-confused");
            assert_eq!(status(c, &confused), Status::Rejected, "{confused}");
            assert_eq!(refused(c, &confused), [EK::TypeMismatch], "{confused}");
        }
    });
}

/// Other places of such a spine: under a binder that conversion itself goes under; beside an entry whose type hangs on the projection, at a written
/// binder and at one of conversion's; at a metavariable whose own codomain does; two metavariables at one projection; beside a dimension.
#[test]
fn other_places_of_a_projection_in_a_spine() {
    let src = "\
data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

data Id (A : Type 0) (a : A) : A → Type 0 where
  refl : Id A a a

whole : (B : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0) → ℕ
whole B f = zero

h : (q : ℕ × ℕ) → U q.0
h q = mk' q.0

under-a-binder-of-conversions : ℕ
under-a-binder-of-conversions = whole _ h

W : (a : ℕ) → U a → Type 0
W a y = ℕ

seeW : (a : ℕ) → (y : U a) → W a y → ℕ
seeW a y w = zero

dep : (B : (a : ℕ) → U a → Type 0) → ((q : ℕ × ℕ) → (y : U q.0) → B q.0 y → ℕ) → ℕ
dep B f = zero

beside-an-entry-whose-type-hangs-on-it : ℕ
beside-an-entry-whose-type-hangs-on-it = dep _ (λ q y b. seeW q.0 y b)

data Wd : (a : ℕ) → U a → Type 0 where
  mkWd : (a : ℕ) → (y : U a) → Wd a y

depc : (B : (a : ℕ) → U a → Type 0) → ((q : ℕ × ℕ) → (y : U q.0) → B q.0 y) → ℕ
depc B f = zero

hw : (q : ℕ × ℕ) → (y : U q.0) → Wd q.0 y
hw q y = mkWd q.0 y

beside-an-entry-under-a-binder-of-conversions : ℕ
beside-an-entry-under-a-binder-of-conversions = depc _ hw

dv : (x : (a : ℕ) → U a) → ((q : ℕ × ℕ) → Id (U q.0) (x q.0) (mk' q.0)) → ℕ
dv x f = zero

at-a-codomain-that-hangs-on-it : ℕ
at-a-codomain-that-hangs-on-it = dv _ (λ q. refl)

two : (B : ℕ → Type 0) → (C : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 → C q.0) → ((q : ℕ × ℕ) → C q.0 → U q.0) → ℕ
two B C f g = zero

two-metavariables : ℕ
two-metavariables = two _ _ (λ q b. b) (λ q c. c)

P : 𝕀 → ℕ → Type 0
P i n = U n

seeP : (i : 𝕀) → (n : ℕ) → P i n → ℕ
seeP i n b = zero

line : (B : 𝕀 → ℕ → Type 0) → ((i : 𝕀) → (q : ℕ × ℕ) → B i q.0 → ℕ) → ℕ
line B f = zero

beside-a-dimension : ℕ
beside-a-dimension = line _ (λ i q b. seeP i q.0 b)
";
    with(src, |c| {
        for name in [
            "under-a-binder-of-conversions",
            "beside-an-entry-whose-type-hangs-on-it",
            "beside-an-entry-under-a-binder-of-conversions",
            "at-a-codomain-that-hangs-on-it",
            "two-metavariables",
            "beside-a-dimension",
        ] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?} {:?}",
                owed(c, name),
                refused(c, name)
            );
        }
    });
}

/// A tree that doubles at each level, by a `let`: as a value it is a small graph. (For the two tests below.)
const TOWER: &str = "\
data Tr : Type 0 where
  leaf : ℕ → Tr
  node : Tr → Tr → Tr

abbrev tower : ℕ → Tr → (Tr → Type 0) → Type 0
tower zero a Q = Q a
tower (suc n) a Q = let b : Tr = node a a in tower n b Q

data Q : Tr → Type 0 where

record One : Type 0 where

";

fn numeral(n: usize) -> String {
    (0..n).fold("zero".to_string(), |k, _| format!("(suc {k})"))
}

/// Where the projection is the metavariable's own argument, as at a written `(λ n a. _)`, a large solution with a part that is met twice is read back
/// with `let`s. It means what the tree meant: a second comparison, at the other projection, agrees with it, and one at another
/// leaf is refused.
#[test]
fn a_shared_solution_at_a_binder_of_conversions_is_held_to_a_later_comparison() {
    let n = numeral(8);
    let src = format!(
        "{TOWER}abbrev ext : (x : ℕ → ℕ → Tr) → ((n : ℕ) (q : ℕ × ℕ) → Q (x n q.0)) → ((n : ℕ) (q : ℕ × ℕ) → Q (x n q.1)) → One\n\
         ext x w v = record {{}}\n\n\
         the-same-leaf : ((n : ℕ) (q : ℕ × ℕ) → tower {n} (leaf n) Q) → ((n : ℕ) (q : ℕ × ℕ) → tower {n} (leaf n) Q) → One\n\
         the-same-leaf w v = ext (λ n a. _) w v\n\n\
         another-leaf : ((n : ℕ) (q : ℕ × ℕ) → tower {n} (leaf n) Q) → ((n : ℕ) (q : ℕ × ℕ) → tower {n} (leaf (suc n)) Q) → One\n\
         another-leaf w v = ext (λ n a. _) w v\n"
    );
    with(&src, |c| {
        assert_eq!(
            status(c, "the-same-leaf"),
            Status::Admitted,
            "{:?} {:?}",
            owed(c, "the-same-leaf"),
            refused(c, "the-same-leaf")
        );
        assert_eq!(status(c, "another-leaf"), Status::Rejected);
        assert_eq!(refused(c, "another-leaf"), [EK::TypeMismatch]);
    });
}

/// What such a pair may cost. In each text a later comparison, or the folded reading, gives a small solution, and the text is admitted in some thousands of
/// steps. There are four ways of doing more, and each would take 2 ^ (depth) steps on one of these: to take a reading through definitions as the
/// solution; one through solved metavariables; to let every such pair into all the readings; and to put the closed
/// candidate to the kernel under a chain of hypotheses. The two chains are four levels deeper than the towers, since the
/// closed question meets the step limit only there. In the second the projected variable is a binder that conversion itself went under. The last
/// text is [`TOWER`] at such a binder, whose solution written out as a tree would meet the limit.
// (not in the audit build: its questions use the declaration's steps, and here they meet the step limit)
#[test]
fn a_pair_at_a_projection_stays_cheap() {
    const DEPTH: usize = 24;
    let head = "\
data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

see' : (n : ℕ) → U n → ℕ
see' n u = zero

data Pr (A : Type 0) (B : Type 0) : Type 0 where
  pr : A → B → Pr A B

data Id1 (A : Type 1) (a : A) : A → Type 1 where
  refl1 : Id1 A a a

pair : (B : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 → ℕ) → ℕ
pair B f = zero

whole : (B : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0) → ℕ
whole B f = zero

h : (q : ℕ × ℕ) → U q.0
h q = mk' q.0

";
    // `N r` doubles at each level, over a pair; `M a` alike over a number. `base`: what both are at the bottom, of `x`
    let towers = |base: fn(&str) -> String| {
        let mut s = format!(
            "abbrev N0 : ℕ × ℕ → Type 0\nN0 r = {}\n\nabbrev M0 : ℕ → Type 0\nM0 a = {}\n\n",
            base("r.0"),
            base("a")
        );
        for i in 1..=DEPTH {
            let j = i - 1;
            s += &format!(
                "abbrev N{i} : ℕ × ℕ → Type 0\nN{i} r = Pr (N{j} r) (N{j} r)\n\n\
                 abbrev M{i} : ℕ → Type 0\nM{i} a = Pr (M{j} a) (M{j} a)\n\n"
            );
        }
        s + &format!(
            "seeN : (r : ℕ × ℕ) → N{DEPTH} r → ℕ\nseeN r b = zero\n\n\
             pairF : (B : ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 → ℕ) → Id1 (ℕ → Type 0) B M{DEPTH} → ℕ\npairF B f e = zero\n\n"
        )
    };
    let a_tower = "t : ℕ\nt = pairF _ (λ q b. seeN q b) refl1\n";
    let through_definitions = towers(|x| format!("U {x}")) + a_tower;
    let past_the_old_wait = towers(|_| "ℕ".to_string()) + a_tower;
    let dups = (0..DEPTH).fold("(mk' q.0)".to_string(), |e, _| format!("(dup {e})"));
    let through_solved_metavariables = towers(|x| format!("U {x}"))
        + &format!(
            "dup : {{A : Type 0}} → A → Pr A A\ndup a = pr a a\n\nsame : {{A : Type 0}} → A → A → ℕ\nsame a b = zero\n\n\
             t : ℕ\nt = pairF _ (λ q b. same {dups} b) refl1\n"
        );
    let under_a_chain_of_hypotheses = |depth: usize, body: &str| {
        let number = numeral(depth);
        let hypotheses: Vec<String> = (1..=depth).map(|i| format!("h{i}")).collect();
        format!(
            "data P : ℕ → Type 0 where\n  mkP : (n : ℕ) → P n\n\ng : ℕ → ℕ → ℕ\ng a b = a\n\n\
             abbrev Tel : ℕ → ℕ → Type 0\nTel zero s = ℕ\nTel (suc n) s = P s → Tel n (g s s)\n\n\
             t : (s : ℕ) → Tel {number} s\nt = λ s {}. {body}\n",
            hypotheses.join(" ")
        )
    };
    let at_a_written_binder = under_a_chain_of_hypotheses(DEPTH + 4, "pair _ (λ q b. see' q.0 b)");
    let at_a_binder_of_conversions = under_a_chain_of_hypotheses(DEPTH + 4, "whole _ h");
    let a_shared_solution = format!(
        "{TOWER}abbrev ext : (x : ℕ → ℕ → Tr) → ((n : ℕ) (q : ℕ × ℕ) → Q (x n q.0)) → One\next x w = record {{}}\n\n\
         t : ((n : ℕ) (q : ℕ × ℕ) → tower {} (leaf n) Q) → One\nt w = ext (λ n a. _) w\n",
        numeral(DEPTH)
    );
    for (what, text) in [
        ("through definitions", through_definitions),
        ("past the old wait", past_the_old_wait),
        ("through solved metavariables", through_solved_metavariables),
        ("under a chain of hypotheses", at_a_written_binder),
        (
            "under a chain, at a binder of conversion's",
            at_a_binder_of_conversions,
        ),
        (
            "a shared solution at a binder of conversion's",
            a_shared_solution,
        ),
    ] {
        with(&format!("{head}{text}"), move |c| {
            assert_eq!(
                status(c, "t"),
                Status::Admitted,
                "{what}: {:?} {:?}",
                owed(c, "t"),
                refused(c, "t")
            );
        });
    }
}

/// The projections have positions only where they are distinct variables after the η-step. One projection twice, one beside the variable itself, and one
/// that begins with another leave more than one solution, so such a pair waits.
#[test]
fn projections_that_overlap_have_no_position() {
    let src = "\
data U : ℕ → Type 0 where
  mk' : (n : ℕ) → U n

see' : (n : ℕ) → U n → ℕ
see' n u = zero

twice : (B : ℕ → ℕ → Type 0) → ((q : ℕ × ℕ) → B q.0 q.0 → ℕ) → ℕ
twice B f = zero

one-projection-twice : ℕ
one-projection-twice = twice _ (λ q b. see' q.0 b)

beside : (B : ℕ × ℕ → ℕ → Type 0) → ((q : ℕ × ℕ) → B q q.0 → ℕ) → ℕ
beside B f = zero

beside-the-variable-itself : ℕ
beside-the-variable-itself = beside _ (λ q b. see' q.0 b)

within : (B : ℕ × ℕ → ℕ → Type 0) → ((q : (ℕ × ℕ) × ℕ) → B q.0 q.0.1 → ℕ) → ℕ
within B f = zero

one-that-begins-with-another : ℕ
one-that-begins-with-another = within _ (λ q b. see' q.0.1 b)
";
    with(src, |c| {
        for name in [
            "one-projection-twice",
            "beside-the-variable-itself",
            "one-that-begins-with-another",
        ] {
            assert_eq!(status(c, name), Status::Unsolved, "{name}");
        }
    });
}

/// Only where `?m x̄` says something of `?m`: at a spine that is no pattern, and under a face of the metavariable's own cube, that the type is a product
/// there forces nothing elsewhere. Refused as before.
#[test]
fn at_a_spine_that_does_not_invert_it_is_refused_as_before() {
    let src = "\
at-a-constructor : ℕ
at-a-constructor = let h : (n : ℕ) → _ → ℕ = λ n z. zero in both (h (suc zero)) (λ (x, y). x)

under : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ
under φ f = zero

under-a-face : 𝕀 → ℕ
under-a-face i = let h : _ → ℕ = λ z. zero in under (i = 0) (both h (λ (x, y). x))
";
    with(src, |c| {
        assert_eq!(refused(c, "at-a-constructor"), [EK::CannotInfer]);
        assert_eq!(refused(c, "under-a-face"), [EK::CannotInfer]);
    });
}

/// Not in a text that is elaborated by itself, whose refusal need not end the declaration: a tactic's argument. Also where the check
/// around such a text has its last try. Nor under an `unfold … in` that unfolds something new, which decides no blank from outside.
#[test]
fn in_a_text_that_is_elaborated_by_itself_it_is_refused_as_before() {
    let src = "\
infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

abbrev refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x
refl {x = x} = λ _. x

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

+-zero : (n : ℕ) → n + zero ≡ n
unfolding ◌+◌
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

in-an-unfold : ℕ
in-an-unfold = both (λ q. unfold ◌+◌ in let (x, y) = q in x + y) (λ r. zero)

in-an-unfold-outside-any-application : ℕ
in-an-unfold-outside-any-application = let f : _ → ℕ = λ q. unfold ◌+◌ in let (x, y) = q in x + y in f (zero, zero)

proved : {G : Type 0} → (k : ℕ) → ((g : G) → k + zero ≡ k) → ℕ
proved k f = zero

in-a-tactics-argument : ℕ → ℕ
in-a-tactics-argument k = proved k (λ q. rw (let (x, y) = q in let u : ℕ = x + y in +-zero k) refl)
";
    with(src, |c| {
        for (name, kind) in [
            ("in-an-unfold", EK::CannotInfer),
            ("in-an-unfold-outside-any-application", EK::CannotInfer),
            ("in-a-tactics-argument", EK::RewriteUndetermined),
        ] {
            assert_eq!(refused(c, name), [kind], "{name}");
        }
    });
}

/// A hole's type is not the pattern's to say: refused as before, in the words that say whose the type is and what to write.
#[test]
fn at_a_hole_it_is_refused_as_before() {
    let src = "\
f : ℕ
f = both {G = ?g} (λ (x, y). x) (λ (x, y). y)
";
    with(src, |c| {
        assert_eq!(refused(c, "f"), [EK::CannotInfer]);
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let (found, advice) = (d.errors[0].message.finding(), d.errors[0].advice());
        assert!(
            found.starts_with("this tuple pattern's components cannot be bound: its type is not yet determined here — it depends on ?0 (a hole)"),
            "{found}"
        );
        assert!(
            advice
                .as_ref()
                .is_some_and(|a| a.starts_with("fill the hole at ")),
            "{advice:?}"
        );
    });
}

/// Two projections of one variable are not taken for equal: `?F q.0 ≟ ?F q.1` waits, and is refused by the elaborator once `?F` is known.
#[test]
fn two_projections_in_two_spines_are_not_equal_by_congruence() {
    let src = "\
data T : ℕ → Type 0 where
  mk : (n : ℕ) → T n

pick : {F : ℕ → Type 0} → (p : ℕ × ℕ) → (F p.0 → F p.1) → ((n : ℕ) → F n) → ℕ
pick p f k = zero

f : ℕ × ℕ → ℕ
f q = pick q (λ x. x) (λ n. mk n)
";
    with(src, |c| {
        assert_eq!(refused(c, "f"), [EK::TypeMismatch]);
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let found = d.errors[0].message.finding();
        assert!(found.starts_with("`q.0` ≟ `q.1`: does not hold"), "{found}");
    });
}

/// The unifier's part by itself: with the domain written as a product of blanks, `y : ?B p.0` for the pair's unseen variable `p`, and
/// `?B p.0 ≟ ℕ` is solved, since ℕ does not use `p`.
#[test]
fn a_right_hand_side_that_does_not_use_the_projected_variable_solves() {
    let src = "\
plain : ℕ
plain = both {G = _ × _} (λ (x, y). x) (λ (x, y). suc y)

named : ℕ
named = both {G = (a : _) × _} (λ (x, y). x) (λ (x, y). suc y)
";
    with(src, |c| {
        for name in ["plain", "named"] {
            assert_eq!(
                status(c, name),
                Status::Admitted,
                "{name}: {:?}",
                owed(c, name)
            );
        }
    });
}
