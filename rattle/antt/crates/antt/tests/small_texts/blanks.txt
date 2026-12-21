=== 01/antt-project.json
{"name": "unify", "src": "src", "native-extensions": ["nat"], "axioms": ["unify.Base.ax"]}
=== 01/src/Base.antt
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Bool : Type 0 where
  true : Bool
  false : Bool

pub data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

pub data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

pub data Ring : Type 0 where
  here : Ring
  round : (i : 𝕀) → Ring [ i = 0 ↦ here | i = 1 ↦ here ]

pub data Quo : Type 0 where
  cls : ℕ → Quo
  glue : (a b : ℕ) (i : 𝕀) → Quo [ i = 0 ↦ cls a | i = 1 ↦ cls b ]

pub data One : Type 0 where
  one : One

pub data Two (a b : ℕ) : Type 0 where
  two : Two a b

pub data Pair : Type 0 where
  pair : ℕ → ℕ → Pair

pub record Pt : Type 0 where
  pub x : ℕ
  pub y : ℕ

pub record Sig : Type 0 where
  pub n : ℕ
  pub v : Vec ℕ n

abbrev pub U : Type 0
U = Unit {0}

abbrev pub Line : Type 0
Line = (i : 𝕀) → ℕ [ ]

abbrev pub K : ℕ → ℕ → ℕ
K a b = a

abbrev pub idn : ℕ → ℕ
idn a = a

abbrev pub idm : ℕ → ℕ
idm a = a

abbrev pub s : ℕ → ℕ
s n = suc n

abbrev pub pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev pub nil_or : ℕ → ℕ
nil_or zero = zero
nil_or (suc n) = zero

abbrev pub dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

abbrev pub add : ℕ → ℕ → ℕ
add zero m = m
add (suc n) m = suc (add n m)

abbrev pub cond : Bool → ℕ → ℕ → ℕ
cond true a b = a
cond false a b = b

abbrev pub and : Bool → Bool → Bool
and true y = y
and false y = false

abbrev pub len : List ℕ → ℕ
len nil = zero
len (cons a l) = suc (len l)

abbrev pub app : List ℕ → List ℕ → List ℕ
app nil k = k
app (cons a l) k = cons a (app l k)

abbrev pub take : ℕ → List ℕ → List ℕ
take zero l = nil
take (suc n) nil = nil
take (suc n) (cons a l) = cons a (take n l)

abbrev pub get_or : List ℕ → ℕ → ℕ → ℕ
get_or nil i d = d
get_or (cons a l) zero d = a
get_or (cons a l) (suc i) d = get_or l i d

abbrev pub vlen : (n : ℕ) → Vec ℕ n → ℕ
vlen _ vnil = zero
vlen _ (vcons a v) = suc (vlen _ v)

abbrev pub wind : Ring → ℕ
wind here = zero
wind (round i) = zero

abbrev pub F : ℕ → Type 0
F zero = ℕ → ℕ
F (suc n) = ℕ

abbrev pub T : Bool → Type 0
T true = U
T false = ℕ

abbrev pub Drops : ℕ → Type 0
Drops n = ℕ

pub data D (n : ℕ) (x : F n) : Type 0 where
  d : D n x

abbrev pub first : ℕ × ℕ → ℕ
first p = p.0

abbrev pub both : ℕ → ℕ → ℕ × ℕ
both a b = (a, b)

abbrev pub at : (ℕ → ℕ) → ℕ → ℕ
at f a = f a

abbrev pub feed : ℕ → (ℕ → ℕ) → ℕ
feed a = λ g. g a

abbrev pub through : (U → ℕ) → (ℕ → U) → ℕ → ℕ
through g f a = g (f a)

abbrev pub glued : ℕ → ℕ → 𝕀 → Quo
glued a b i = glue a b i

abbrev pub to_unit : Bool → U
to_unit true = tt
to_unit false = tt

abbrev pub pick : Bool → ℕ → ℕ
pick true = λ a. suc a
pick false = λ a. zero

abbrev pub ph {ℓ} : ℕ
ph = zero

unfoldable pub shut : ℕ → ℕ
shut n = zero

unfoldable pub shut_id : ℕ → ℕ
shut_id n = n

unfoldable pub shut_s : ℕ → ℕ
shut_s n = suc n

pub shut_l : ℕ → List ℕ
shut_l n = nil

-- axiom
axiom pub ax : ℕ → ℕ

abbrev pub idf {ℓ} : {A : Type ℓ} → A → A
idf a = a

abbrev pub id0 : {A : Type 0} → A → A
id0 a = a

abbrev pub drop0 : {A : Type 0} → A → ℕ
drop0 a = zero

abbrev pub apply : {A B : Type 0} → (A → B) → A → B
apply f a = f a
=== 01/src/BesideAHole.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

abbrev Fst : ℕ → ℕ → Type 0
Fst a b = F a

ft : {m : ℕ} → Fst m 2 → ℕ
ft _ = zero

-- has-holes
in_a_pair_that_waits : (i : 𝕀) → ℕ
in_a_pair_that_waits i =
    let h : ℕ = ? in
    let u : Fst h _ → ℕ = λ v. ft v in
    zero
=== 01/src/Bounds.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

abbrev same {ℓ} : Type ℓ → Type ℓ → ℕ
same A B = zero

record Up {ℓ} (A : Type ℓ) : Type (ℓ + 1) where

record Join {ℓ κ} (A : Type ℓ) (B : Type κ) : Type (ℓ ⊔ κ) where

abbrev above {ℓ (h ≥ ℓ)} : Type ℓ → Type h
above A = Unit {h}

abbrev raise {ℓ (h ≥ ℓ)} : Type ℓ → Type h → ℕ
raise A B = zero

bound_met_first {κ μ} : ℕ
bound_met_first =
    let At = Join (Type 0) (Unit {μ}) in
    let A = above (Type 0) in
    let e = raise (Up At) (Up A) in
    let e = same At A in
    zero

bound_met_last {κ μ} : ℕ
bound_met_last =
    let At = Join (Type 0) (Unit {μ}) in
    let A = above (Type 0) in
    let e = same At A in
    let e = raise (Up At) (Up A) in
    zero

two_bounds {κ μ} : ℕ
two_bounds =
    let A = above (Unit {κ}) in
    let B = above (Unit {μ}) in
    let e = same A B in
    let e = same A (Join (Unit {κ}) (Unit {μ})) in
    zero

between {κ μ} : ℕ
between =
    let A = Unit in
    let e = same A (Join A (Type 0)) in
    let e = raise A (Type 0) in
    zero

between_bounded {κ μ} : ℕ
between_bounded =
    let A = above (Unit {κ}) in
    let e = same (Join A (Type κ)) A in
    let e = same (Type κ) (Join A (Type κ)) in
    zero
=== 01/src/Cycle.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

data Tg (A : Type 0) (x : A) : Type 0 where
  tg : Tg A x

abbrev untg : {m : ℕ} → Tg ℕ m → ℕ
untg {m = m} _ = m

f : {m : ℕ} → (h : Tg ℕ m → ℕ) → Id ℕ m (suc (h tg)) → ℕ
f _ _ = zero

-- rejected CannotInfer type-depends-on-the-term-itself
through_the_goal : ℕ
through_the_goal =
    let A : Type 0 = _ in
    let p : A = _ in
    let e : ℕ = f (let (a, b) = p in untg) refl in
    let q : Id (Type 0) A (ℕ × ℕ) = refl in
    let q : Id A p ((1, 2)) = refl in
    zero

-- rejected CannotInfer type-depends-on-the-term-itself
through_a_variable : ℕ
through_a_variable =
    let A : Type 0 = _ in
    let p : A = _ in
    let e : ℕ = f (λ t. let (a, b) = p in untg t) refl in
    let q : Id (Type 0) A (ℕ × ℕ) = refl in
    let q : Id A p ((1, 2)) = refl in
    zero

abbrev use_f : (n : ℕ) → F n → ℕ
use_f zero h = h 1
use_f (suc n) x = x
=== 01/src/Fit.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

abbrev from2 : {X Y : Type 0} → ((X → Y) → ℕ) → ℕ
from2 f = zero

abbrev fam_i : {B : (i : 𝕀) → Type 0} → ((i : 𝕀) → B i) → ℕ
fam_i f = zero

-- rejected TypeMismatch type-of-a-term
off_its_face : (i : 𝕀) → (h : ([ i = 0 ∨ i = 1 ] → [ i = 0 ↦ ℕ | i = 1 ↦ Bool ]) → ℕ) → ℕ
off_its_face i h =
    let e : ℕ = from2 h in
    zero

family_over_a_dimension : (q : Line) → (h : (i : 𝕀) → Vec ℕ (q i)) → ℕ
family_over_a_dimension q h =
    let e : ℕ = fam_i h in
    zero
=== 01/src/FormBesideAHole.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

-- rejected CannotInfer unfold-in-mentions-something-open
its_own_blank : ℕ
its_own_blank =
    let h : ℕ = ? in
    let m : ℕ = unfold shut in _ in
    zero

-- rejected CannotInfer unfold-in-mentions-something-open
a_later_blank : ℕ
a_later_blank =
    let h : ℕ = ? in
    let m : ℕ = _ in
    let e : Id ℕ m m = unfold shut in refl in
    zero
=== 01/src/FormNumber.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

unfoldable up : ℕ → ℕ
unfolding shut
up n = shut n

nested : ℕ
nested =
    let e : ℕ = unfold up in (let z : ℕ = unfold shut in shut 3 in suc z) in
    e
=== 01/src/Home.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

Ks : ℕ → ℕ
Ks x = x

record Em : Type 0 where

abbrev em : Em
em = record {}

data Eq {ℓ} {A : Type ℓ} (a : A) : A → Type ℓ where
  rf : Eq a a

under_lets : (x : ℕ) (P : ℕ → Type 0) (Q : Em → Type 0) → ℕ
under_lets x P Q =
    let h : ℕ = Ks x in
    let e : Eq {A = Type 0} (P h → Q em) (P (Ks x) → Q em) = unfold Ks in rf in
    h

-- unsolved
told_after_eta : (φ : 𝔽) → ℕ
told_after_eta φ =
    let h : ℕ = _ in
    let n : ℕ → ℕ = _ in
    let e : [ φ ] → Eq {A = ℕ → ℕ} (K h) n = rf in
    h
=== 01/src/LastWord.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

-- rejected CannotInfer tuple-pattern-at-an-open-type
along_a_line : ℕ
along_a_line =
    let L : (i : 𝕀) → Type 0 [ ] = _ in
    let f : (i : 𝕀) → L i → ℕ = λ i (a, b). add a b in
    zero

-- rejected CannotInfer tuple-pattern-at-an-open-type
along_a_path : ℕ
along_a_path =
    let L : Path (Type 0) (ℕ × ℕ) (ℕ × ℕ) = _ in
    let f : (i : 𝕀) → L i → ℕ = λ i (a, b). add a b in
    zero

-- rejected CannotInfer tuple-pattern-at-an-open-type
applied : ℕ
applied =
    let G : ℕ → Type 0 = _ in
    let f : (x : ℕ) → G x → ℕ = λ x (a, b). add a b in
    zero

a_field : ℕ
a_field =
    let p : (A : Type 0) × A = _ in
    let f : p.0 → ℕ = λ (a, b). add a b in
    let e : Id p.0 p.1 ((1, 2)) = refl in
    zero
=== 01/src/LateUnderAForm.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

-- rejected TypeMismatch comparison-failed-after-waiting
fails_late_under_a_form : ℕ
fails_late_under_a_form =
    let m : ℕ = _ in
    let e : Id ℕ m 1 = unfold shut in refl in
    let q : Id ℕ m 2 = refl in
    zero
=== 01/src/Lib.antt
mod Base
mod PastAProof
mod Fit
mod Shown
mod Bounds
mod Cycle
mod Repeated
mod OneElement
mod LastWord
mod FormNumber
mod Steps
mod Home
mod LateUnderAForm
mod WherePlace
mod SystemAtACofibration
mod FormBesideAHole
mod LookUpBesideAHole
mod BesideAHole
mod ReadAKanRule
=== 01/src/LookUpBesideAHole.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

record Cl (A : Type 0) : Type 0 where
  tag : ℕ

abbrev cl_at : {A : Type 0} ⦃c : Cl A⦄ → A → ℕ
cl_at ⦃c⦄ a = c.tag
=== 01/src/OneElement.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}
=== 01/src/PastAProof.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

shp : (φ : 𝔽) → ℕ → ℕ → [ φ ] → ℕ
shp φ n m = n

Bx : (φ : 𝔽) → (ℕ → [ φ ] → ℕ) → Type 0
Bx φ p = ℕ

-- unsolved
false_face : ℕ
false_face =
    let n : ℕ = _ in
    let e : Bx (0 = 1) (shp (0 = 1) n) → Bx (0 = 1) (shp (0 = 1) 3) = λ x. x in
    zero

-- unsolved
variable : (φ : 𝔽) → (h : ℕ → ℕ → [ φ ] → ℕ) → ℕ
variable φ h =
    let n : ℕ = _ in
    let e : Bx φ (h n) → Bx φ (h 3) = λ x. x in
    zero

later : (φ : 𝔽) → (u : ℕ [ φ ↦ 3 ]) → (h : ℕ → ℕ → [ φ ] → ℕ) → ℕ
later φ u h =
    let n : ℕ = _ in
    let e : Bx φ (h n) → Bx φ (h 3) = λ x. x in
    let q : Id ℕ n u = refl in
    zero
=== 01/src/ReadAKanRule.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

abbrev KT : Type 0 → ℕ → Type 0
KT A n = A

along_a_composite_type : (k : 𝕀) → (f : ℕ) → ℕ
along_a_composite_type k f =
    let m : hcom 0 1 ℕ [ k = 0 ↦ _. ℕ ] = _ in
    let q : (x : ℕ) → Id (hcom 0 1 ℕ [ k = 0 ↦ _. ℕ ]) m (coe 0 1 (i. KT (hcom 0 i ℕ [ k = 0 ↦ _. ℕ ]) x) f) = λ x. refl in
    zero
=== 01/src/Repeated.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

under_a_case : (b : ℕ) → (xs : List ℕ) → ℕ
under_a_case b xs =
    let m : ℕ → List ℕ = _ in
    let e : Id ℕ (len (m b)) (len xs) = refl in
    zero
=== 01/src/Shown.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

-- unsolved
under_eta : ℕ
under_eta =
    let m : (x : 𝕀) → ℕ → Type 0 = λ x. _ in
    let e : Id (ℕ → Type 0) (m 1) (λ z. U) = refl in
    zero
=== 01/src/Steps.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

-- rejected Scope already-a-name-of-this-module
first : (a : ℕ) → ℕ
first a =
    let p : Sig = record { n = 1; v = vcons a vnil } in
    zero

second : (a : ℕ) → ℕ
second a =
    let p : (n : ℕ) × Vec ℕ n = (1, vcons a vnil) in
    zero

third : (a : ℕ) → ℕ
third a =
    let p : Vec ℕ 2 = vcons a (vcons a vnil) in
    zero
=== 01/src/SystemAtACofibration.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

G : 𝔽 → Type 0
G _ = ℕ

in_a_form : (i j : 𝕀) → (φ : 𝔽) → ℕ
in_a_form i j φ =
    let e : [ φ ∨ i = 1 ] → G (j = j) → G (j = j) = unfold shut_id in λ w. w in
    zero

in_a_solution : (i : 𝕀) → (φ : 𝔽) → (by : (ψ : 𝔽) → ([ ψ ] → ℕ) → ℕ) → (kc : 𝔽 → ℕ) → ℕ
in_a_solution i φ by kc =
    let m : (j : 𝕀) → ℕ = λ j. _ in
    let e : (y : 𝕀) → Id ℕ (m y) (by (φ ∨ i = 1) (kc (y = y))) = λ y. refl in
    zero

a_dimension : (i : 𝕀) → (φ : 𝔽) → (by : (ψ : 𝔽) → ([ ψ ] → ℕ) → ℕ) → (q : (j : 𝕀) → ℕ) → ℕ
a_dimension i φ by q =
    let m : (j k : 𝕀) → ℕ = λ j k. _ in
    let e : (y z : 𝕀) → Id ℕ (m z y) (by (y = 0 ∨ z = 1) (q y)) = λ y z. refl in
    zero

in_a_let : (i j : 𝕀) → (φ : 𝔽) → (h : (k : 𝕀) → [ φ ∨ i = 1 ] → G (k = k) → ℕ) → ℕ
in_a_let i j φ h =
    let e = λ (x : ℕ). drop0 {A = ℕ} x in
    let g : (k : 𝕀) → ([ φ ∨ i = 1 ] → G (k = k) → ℕ) → ℕ = λ k w. zero in
    let z = g j in
    zero
=== 01/src/WherePlace.antt
use unify.Base.{ℕ, zero, suc, Bool, true, false, List, nil, cons, Vec, vnil, vcons, Ring, here, round, Quo, cls, glue, One, one, Two, two, Pair, pair, Pt, Sig, U, Line, K, idn, idm, s, pred, nil_or, dbl, add, cond, and, len, app, take, get_or, vlen, wind, F, T, Drops, D, d, first, both, at, feed, through, glued, to_unit, pick, ph, shut, shut_id, shut_s, shut_l, ax, idf, id0, drop0, apply}

-- rejected CannotInfer not-determined-by-the-where-block
two_open : ℕ
two_open = zero
  where
    g : ℕ
    g = let m : ℕ = _ in let n : ℕ = _ in add m n
=== 02/antt-project.json
{"name": "small", "src": "."}
=== 02/Lib.antt
data N : Type 0 where
  z : N
  s : N → N
data Tag (n : N) : Type 0 where
  tag : Tag n
data Is {A : Type 0} (a : A) : Type 0 where
  is : Is a
abbrev dbl : N → N
dbl z = z
dbl (s n) = s (s (dbl n))
abbrev ex : N → N
ex z = s z
ex (s n) = dbl (ex n)
abbrev last : N → N → N
last z m = m
last (s n) m = last n m
abbrev T : N → Type 0
T z = N
T (s n) = T n
abbrev idn : N → N
idn n = n
weigh : {n : N} → Tag n → N
weigh p = z
abbrev h : Tag (idn z) → N → N → N
h p z a = last (ex 22) a
h p (s n) a = h p n (weigh p)

a_share_spent_before_a_case : (g : N → T (ex 15)) (p q : Tag z) (b : N) (a : N) → N
a_share_spent_before_a_case g p q b a =
  let d : N = _ in
  let c : N = _ in
  let e : Is (h p d a) → Is (h p b a) = λ x. x in
  let i : Is (g (h q c a)) → Is (g (h q b a)) = λ x. x in
  let k : Is c → Is b = λ x. x in
  let j : Is d → Is b = λ x. x in
  z

short : (g : N → T (ex 4)) (p q : Tag z) (b : N) (a : N) → N
short g p q b a =
  let d : N = _ in
  let c : N = _ in
  let e : Is (h p d a) → Is (h p b a) = λ x. x in
  let i : Is (g (h q c a)) → Is (g (h q b a)) = λ x. x in
  let k : Is c → Is b = λ x. x in
  let j : Is d → Is b = λ x. x in
  z
