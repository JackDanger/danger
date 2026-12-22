-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- std.Former: type formers that hold finitely many children, such as List, Option, or a record with fields of these.
-- A value of `Of X` is a shape, which knows nothing of X, with a row of as many X as the shape counts (a finitary container, after Abbott, Altenkirch and
-- Ghani, "Containers: constructing strictly positive types", TCS 2005). So a type that is to hold itself under a former is declared with its shape and
-- a row of its own, which a `data` declaration allows:
--   mutual
--     data Rose : Type 0 where
--       rose : (a : list this .Shape) → Roses (arity (list this) a) → Rose
--     data Roses : Count → Type 0 where
--       nil : Roses none_left
--       cons : {n : Count} → Rose → Roses n → Roses (one_more n)
-- Declared as one indexed family, as std.Mu's Tree is, it can be matched several constructors deep; a `mutual` pair goes one constructor at a time.
-- A shape holds every field that is no child. Rows nest, `(a, (b, tt))`. A numeral is a Count. Children of two types take a former and a row each, or std.Sorted.
-- Everything that holds data computes: `build`, `children` and `map` compute on constructors. The proof field of `such` does not. The laws hold by paths.
-- A former has a large normal form, dear where it stands whole as an argument: give each type sealed readers and makers of its own.
-- std.Mu has the fixed point. crates/antt/tests/formers/ has worked files.
--   Row, over, All, At, nth      rows at any level, and their positions
--   Former                       put and get work inside a longer row, so that formers compose in linear time. The formers below use its front;
--                                that is no law of the record, so a former of your own may place its children otherwise
--   const, this, pair, or, option, list, row, comp, via, such     the formers
--   arity, children, build       the two halves of Of X ≃ (a : Shape) × Row X (arity a)     build-children, children-build
--   map-build, map-id, map-map, build-one     map is a functor that commutes with build; build is one to one under a code
--   positions, with_proofs, lift     a value over its own positions; a value whose children carry proofs
--   emptied                      Shape ≃ Of Unit     shape-emptied, emptied-shape
from std.HLevel use is_prop→PathP
from std.List use List, [], map as list_map, ◌∷◌
from std.Logic use inl, inr, ◌⊎◌
from std.Option use Option, none, some
from std.Path use PathP, ap, path_j, refl, subst, sym, ◌∙◌, ◌≡◌

pub data Count : Type 0 where
  none_left : Count
  one_more : Count → Count

abbrev pub Row {ℓ} : Type ℓ → Count → Type ℓ
Row X none_left = Unit
Row X (one_more n) = X × Row X n

abbrev pub over {ℓ κ} : {X : Type ℓ} {Y : Type κ} → (X → Y) → (n : Count) → Row X n → Row Y n
over h none_left _ = tt
over h (one_more n) v = (h v.0, over h n v.1)

pub over-id {ℓ} : (X : Type ℓ) (n : Count) (v : Row X n) → over (λ (x : X). x) n v ≡ v
over-id X none_left v = refl
over-id X (one_more n) v = λ i. (v.0, over-id X n v.1 i)

pub over-over {ℓ κ μ} :
    (X : Type ℓ) (Y : Type κ) (Z : Type μ) (h : X → Y) (k : Y → Z) (n : Count) (v : Row X n)
    → over k n (over h n v) ≡ over (λ (x : X). k (h x)) n v
over-over X Y Z h k none_left v = refl
over-over X Y Z h k (one_more n) v = λ i. (k (h v.0), over-over X Y Z h k n v.1 i)

abbrev pub All {ℓ κ} : {X : Type ℓ} → (X → Type κ) → (n : Count) → Row X n → Type κ
All P none_left _ = Unit
All P (one_more n) v = P v.0 × All P n v.1

-- rows with one image are equal, if the function is one to one at each entry of the first
pub over-one {ℓ κ} : (X : Type ℓ) (Y : Type κ) (h : X → Y) (n : Count) (v w : Row X n)
    → All (λ x. (y : X) → h x ≡ h y → x ≡ y) n v
    → over h n v ≡ over h n w
    → v ≡ w
over-one X Y h none_left v w one e = refl
over-one X Y h (one_more n) v w one e =
    λ i. (one.0 w.0 (λ j. (e j).0) i, over-one X Y h n v.1 w.1 one.1 (λ j. (e j).1) i)

-- a position in a row
pub data At {ℓ} : Count → Type ℓ where
  first : {n : Count} → At (one_more n)
  later : {n : Count} → At n → At (one_more n)

abbrev pub nth {ℓ κ} : (X : Type κ) (n : Count) → Row X n → At {ℓ} n → X
nth X _ v first = v.0
nth X _ v (later p) = nth X _ v.1 p

-- the row whose entry at each position is `h` of it
abbrev pub tabulate {ℓ κ} : (X : Type κ) (n : Count) → (At {ℓ} n → X) → Row X n
tabulate X none_left h = tt
tabulate X (one_more n) h = (h first, tabulate X n λ p. h (later p))

pub tabulate-nth {ℓ κ} :
    (X : Type κ) (n : Count) (v : Row X n) → tabulate {ℓ, κ} X n (nth X n v) ≡ v
tabulate-nth X none_left v = refl
tabulate-nth X (one_more n) v = λ i. (v.0, tabulate-nth X n v.1 i)

pub over-tabulate {ℓ κ μ} : (X : Type κ) (Y : Type μ) (h : X → Y) (n : Count) (k : At {ℓ} n → X)
    → over h n (tabulate X n k) ≡ tabulate Y n λ p. h (k p)
over-tabulate X Y h none_left k = refl
over-tabulate X Y h (one_more n) k = λ i. (h (k first), over-tabulate X Y h n (λ p. k (later p)) i)

pub All-nth {ℓ κ μ} : (X : Type κ) (P : X → Type μ) (n : Count) (v : Row X n)
    → All P n v
    → (p : At {ℓ} n) → P (nth X n v p)
All-nth X P _ v a first = a.0
All-nth X P _ v a (later p) = All-nth X P _ v.1 a.1 p

pub nth-All {ℓ κ μ} : (X : Type κ) (P : X → Type μ) (n : Count) (v : Row X n)
    → ((p : At {ℓ} n) → P (nth X n v p))
    → All P n v
nth-All X P none_left v h = tt
nth-All X P (one_more n) v h = (h first, nth-All X P n v.1 λ p. h (later p))

pub All-map {ℓ κ μ} : (X : Type ℓ) (P : X → Type κ) (Q : X → Type μ)
    → ((x : X) → P x → Q x)
    → (n : Count) (v : Row X n) → All P n v
    → All Q n v
All-map X P Q h none_left v a = tt
All-map X P Q h (one_more n) v a = (h v.0 a.0, All-map X P Q h n v.1 a.1)

abbrev pub proved {ℓ κ} :
    (X : Type ℓ) (P : X → Type κ) (n : Count) (v : Row X n) → All P n v → Row ((x : X) × P x) n
proved X P none_left v a = tt
proved X P (one_more n) v a = ((v.0, a.0), proved X P n v.1 a.1)

pub over-proved {ℓ κ} : (X : Type ℓ) (P : X → Type κ) (n : Count) (v : Row X n) (a : All P n v)
    → over (λ (e : (x : X) × P x). e.0) n (proved X P n v a) ≡ v
over-proved X P none_left v a = refl
over-proved X P (one_more n) v a = λ i. (v.0, over-proved X P n v.1 a.1 i)

pub units_equal {ℓ} : (n : Count) (v w : Row (Unit {ℓ}) n) → v ≡ w
units_equal none_left v w = refl
units_equal (one_more n) v w = λ i. (tt, units_equal n v.1 w.1 i)

pub record Former {ℓ} : Type (ℓ + 1) where
  pub Of : Type ℓ → Type ℓ
  pub Shape : Type ℓ
  -- n plus the number of the shape's children
  pub count : Shape → Count → Count
  pub shape : (X : Type ℓ) → Of X → Shape
  pub put : (X : Type ℓ) (x : Of X) (n : Count) → Row X n → Row X (count (shape X x) n)
  pub get : (X : Type ℓ) (a : Shape) (n : Count) → Row X (count a n) → Of X × Row X n
  pub map : (X Y : Type ℓ) → (X → Y) → Of X → Of Y
  pub get-put :
      (X : Type ℓ) (x : Of X) (n : Count) (t : Row X n) → get X (shape X x) n (put X x n t) ≡ (x, t)
  pub put-get : (X : Type ℓ) (a : Shape) (n : Count) (v : Row X (count a n))
      → ◌≡◌ {A = (b : Shape) × Row X (count b n)}
          (shape X (get X a n v).0, put X (get X a n v).0 n (get X a n v).1)
          (a, v)
  pub get-map : (X Y : Type ℓ) (h : X → Y) (a : Shape) (n : Count) (v : Row X (count a n))
      → get Y a n (over h (count a n) v) ≡ (map X Y h (get X a n v).0, over h n (get X a n v).1)

mod _ {ℓ} (f : Former {ℓ}) where
  abbrev pub arity : f.Shape → Count
  arity a = f.count a none_left

  abbrev pub children : (X : Type ℓ) (x : f.Of X) → Row X (arity (f.shape X x))
  children X x = f.put X x none_left tt

  abbrev pub build : (X : Type ℓ) (a : f.Shape) → Row X (arity a) → f.Of X
  build X a v = (f.get X a none_left v).0

  pub build-children : (X : Type ℓ) (x : f.Of X) → build X (f.shape X x) (children X x) ≡ x
  build-children X x = λ i. (f.get-put X x none_left tt i).0

  pub children-build : (X : Type ℓ) (a : f.Shape) (v : Row X (arity a))
      → ◌≡◌ {A = (b : f.Shape) × Row X (arity b)}
          (f.shape X (build X a v), children X (build X a v))
          (a, v)
  children-build X a v = f.put-get X a none_left v

  pub map-build : (X Y : Type ℓ) (h : X → Y) (a : f.Shape) (v : Row X (arity a))
      → f.map X Y h (build X a v) ≡ build Y a (over h (arity a) v)
  map-build X Y h a v = λ i. (sym (f.get-map X Y h a none_left v) i).0

  pub map-children : (X Y : Type ℓ) (h : X → Y) (x : f.Of X)
      → f.map X Y h x ≡ build Y (f.shape X x) (over h (arity (f.shape X x)) (children X x))
  map-children X Y h x =
      ap (f.map X Y h) (sym (build-children X x)) ∙ map-build X Y h (f.shape X x) (children X x)

  pub shape-map : (X Y : Type ℓ) (h : X → Y) (x : f.Of X) → f.shape Y (f.map X Y h x) ≡ f.shape X x
  shape-map X Y h x = ap (f.shape Y) (map-children X Y h x) ∙ λ i.
      (children-build Y (f.shape X x) (over h (arity (f.shape X x)) (children X x)) i).0

  pub map-id : (X : Type ℓ) (x : f.Of X) → f.map X X (λ y. y) x ≡ x
  map-id X x =
      map-children X X (λ y. y) x
      ∙ ap (build X (f.shape X x)) (over-id X (arity (f.shape X x)) (children X x))
      ∙ build-children X x

  pub map-map : (X Y Z : Type ℓ) (h : X → Y) (k : Y → Z) (x : f.Of X)
      → f.map Y Z k (f.map X Y h x) ≡ f.map X Z (λ y. k (h y)) x
  map-map X Y Z h k x =
      ap (f.map Y Z k) (map-children X Y h x)
      ∙ map-build Y Z k (f.shape X x) (over h (arity (f.shape X x)) (children X x))
      ∙ ap (build Z (f.shape X x)) (over-over X Y Z h k (arity (f.shape X x)) (children X x))
      ∙ sym (map-children X Z (λ y. k (h y)) x)

  -- if a code is one to one on the children, two values with one code have one shape and one row
  pub build-one :
      (X C : Type ℓ) (c : X → C) (a b : f.Shape) (v : Row X (arity a)) (w : Row X (arity b))
      → All (λ x. (y : X) → c x ≡ c y → x ≡ y) (arity a) v
      → build C a (over c (arity a) v) ≡ build C b (over c (arity b) w)
      → ◌≡◌ {A = (s : f.Shape) × Row X (arity s)} (a, v) (b, w)
  build-one X C c a b v w one e =
      let split : ◌≡◌ {A = (s : f.Shape) × Row C (arity s)} (a, over c (arity a) v)
          (b, over c (arity b) w) =
        sym (children-build C a (over c (arity a) v))
        ∙ ap (λ (x : f.Of C). (f.shape C x, children C x)) e
        ∙ children-build C b (over c (arity b) w) in
      path_j
        (λ s p.
          (u : Row X (arity s))
          → PathP (λ i. Row C (arity (p i))) (over c (arity a) v) (over c (arity s) u)
          → ◌≡◌ {A = (t : f.Shape) × Row X (arity t)} (a, v) (s, u))
        (λ u q i. (a, over-one X C c (arity a) v u one q i)) (λ i. (split i).0) w λ i. (split i).1

  -- the value of a shape whose children are their own positions
  abbrev pub positions : (a : f.Shape) → f.Of (At (arity a))
  positions a = build (At (arity a)) a (tabulate (At (arity a)) (arity a) λ p. p)

  pub map-positions : (X : Type ℓ) (a : f.Shape) (v : Row X (arity a))
      → f.map (At (arity a)) X (nth X (arity a) v) (positions a) ≡ build X a v
  map-positions X a v =
      map-build (At (arity a)) X (nth X (arity a) v) a (tabulate (At (arity a)) (arity a) λ p. p)
      ∙ ap (build X a) (
          over-tabulate (At (arity a)) X (nth X (arity a) v) (arity a) (λ p. p)
          ∙ tabulate-nth X (arity a) v)

  -- from a proof for each child, the same value with each child beside its proof
  pub with_proofs : (X : Type ℓ) (P : X → Type ℓ) (a : f.Shape) (v : Row X (arity a))
      → All P (arity a) v
      → (y : f.Of ((x : X) × P x)) × (f.map ((x : X) × P x) X (λ e. e.0) y ≡ build X a v)
  with_proofs X P a v all = (build ((x : X) × P x) a (proved X P (arity a) v all),
      map-build ((x : X) × P x) X (λ e. e.0) a (proved X P (arity a) v all)
        ∙ ap (build X a) (over-proved X P (arity a) v all))

  pub lift : (X : Type ℓ) (P : X → Type ℓ) (x : f.Of X)
      → All P (arity (f.shape X x)) (children X x)
      → (y : f.Of ((x : X) × P x)) × (f.map ((x : X) × P x) X (λ e. e.0) y ≡ x)
  lift X P x all = ((with_proofs X P (f.shape X x) (children X x) all).0,
      (with_proofs X P (f.shape X x) (children X x) all).1 ∙ build-children X x)

  -- a shape is a value with nothing in it
  abbrev pub emptied : f.Shape → f.Of Unit
  emptied a = build Unit a (tabulate {ℓ, ℓ} Unit (arity a) λ _. tt)

  pub shape-emptied : (a : f.Shape) → f.shape Unit (emptied a) ≡ a
  shape-emptied a = λ i. (children-build Unit a (tabulate Unit (arity a) λ _. tt) i).0

  pub emptied-shape : (x : f.Of Unit) → emptied (f.shape Unit x) ≡ x
  emptied-shape x =
      ap (build Unit (f.shape Unit x)) (
        units_equal (arity (f.shape Unit x)) (tabulate Unit (arity (f.shape Unit x)) λ _. tt)
          (children Unit x))
      ∙ build-children Unit x

-- no child
abbrev pub const {ℓ} : Type ℓ → Former {ℓ}
const A = record {
  Of = λ _. A;
  Shape = A;
  count = λ _ n. n;
  shape = λ X x. x;
  put = λ X x n t. t;
  get = λ X a n v. (a, v);
  map = λ X Y h x. x;
  get-put = λ X x n t. refl;
  put-get = λ X a n v. refl;
  get-map = λ X Y h a n v. refl;
}

-- one child
abbrev pub this {ℓ} : Former {ℓ}
this = record {
  Of = λ X. X;
  Shape = Unit;
  count = λ _ n. one_more n;
  shape = λ X x. tt;
  put = λ X x n t. (x, t);
  get = λ X a n v. v;
  map = λ X Y h x. h x;
  get-put = λ X x n t. refl;
  put-get = λ X a n v. refl;
  get-map = λ X Y h a n v. refl;
}

mod _ {ℓ} (f g : Former {ℓ}) where
  abbrev pub pair_then : (X : Type ℓ) (b : g.Shape) (n : Count)
      → f.Of X × Row X (g.count b n)
      → (f.Of X × g.Of X) × Row X n
  pair_then X b n r = ((r.0, (g.get X b n r.1).0), (g.get X b n r.1).1)

  pub pair-get-put : (X : Type ℓ) (p : f.Of X × g.Of X) (n : Count) (t : Row X n)
      → pair_then X (g.shape X p.1) n (
          f.get X
            (f.shape X p.0)
            (g.count (g.shape X p.1) n)
            (f.put X p.0 (g.count (g.shape X p.1) n) (g.put X p.1 n t)))
        ≡ (p, t)
  pair-get-put X p n t =
      ap (pair_then X (g.shape X p.1) n)
        (f.get-put X p.0 (g.count (g.shape X p.1) n) (g.put X p.1 n t))
      ∙ λ i. ((p.0, (g.get-put X p.1 n t i).0), (g.get-put X p.1 n t i).1)

  abbrev pub pair_under : (X : Type ℓ) (n : Count)
      → f.Of X
      → (b : g.Shape) × Row X (g.count b n)
      → (b : f.Shape × g.Shape) × Row X (f.count b.0 (g.count b.1 n))
  pair_under X n x e = ((f.shape X x, e.0), f.put X x (g.count e.0 n) e.1)

  pub pair-put-get :
      (X : Type ℓ) (a : f.Shape) (b : g.Shape) (n : Count) (v : Row X (f.count a (g.count b n)))
      → let r : f.Of X × Row X (g.count b n) = f.get X a (g.count b n) v in
        pair_under X n r.0
          (g.shape X (g.get X b n r.1).0, g.put X (g.get X b n r.1).0 n (g.get X b n r.1).1)
        ≡ ((a, b), v)
  pair-put-get X a b n v =
      ap (pair_under X n (f.get X a (g.count b n) v).0)
        (g.put-get X b n (f.get X a (g.count b n) v).1)
      ∙ λ i. (((f.put-get X a (g.count b n) v i).0, b), (f.put-get X a (g.count b n) v i).1)

  pub pair-get-map :
      (X Y : Type ℓ) (h : X → Y) (a : f.Shape) (b : g.Shape) (n : Count)
      (v : Row X (f.count a (g.count b n)))
      → let r : (f.Of X × g.Of X) × Row X n = pair_then X b n (f.get X a (g.count b n) v) in
        pair_then Y b n (f.get Y a (g.count b n) (over h (f.count a (g.count b n)) v))
        ≡ ((f.map X Y h r.0.0, g.map X Y h r.0.1), over h n r.1)
  pair-get-map X Y h a b n v = ap (pair_then Y b n) (f.get-map X Y h a (g.count b n) v) ∙ λ i.
      ((f.map X Y h (f.get X a (g.count b n) v).0,
          (g.get-map X Y h b n (f.get X a (g.count b n) v).1 i).0),
        (g.get-map X Y h b n (f.get X a (g.count b n) v).1 i).1)

  abbrev pub pair : Former {ℓ}
  pair = record {
    Of = λ X. f.Of X × g.Of X;
    Shape = f.Shape × g.Shape;
    count = λ a n. f.count a.0 (g.count a.1 n);
    shape = λ X p. (f.shape X p.0, g.shape X p.1);
    put = λ X p n t. f.put X p.0 (g.count (g.shape X p.1) n) (g.put X p.1 n t);
    get = λ X a n v. pair_then X a.1 n (f.get X a.0 (g.count a.1 n) v);
    map = λ X Y h p. (f.map X Y h p.0, g.map X Y h p.1);
    get-put = pair-get-put;
    put-get = λ X a. pair-put-get X a.0 a.1;
    get-map = λ X Y h a. pair-get-map X Y h a.0 a.1;
  }

  abbrev pub or_count : f.Shape ⊎ g.Shape → Count → Count
  or_count (inl a) n = f.count a n
  or_count (inr b) n = g.count b n

  abbrev pub or_shape : (X : Type ℓ) → f.Of X ⊎ g.Of X → f.Shape ⊎ g.Shape
  or_shape X (inl x) = inl (f.shape X x)
  or_shape X (inr y) = inr (g.shape X y)

  abbrev pub or_put :
      (X : Type ℓ) (x : f.Of X ⊎ g.Of X) (n : Count) → Row X n → Row X (or_count (or_shape X x) n)
  or_put X (inl x) n t = f.put X x n t
  or_put X (inr y) n t = g.put X y n t

  abbrev pub or_get : (X : Type ℓ) (a : f.Shape ⊎ g.Shape) (n : Count)
      → Row X (or_count a n)
      → (f.Of X ⊎ g.Of X) × Row X n
  or_get X (inl a) n v = let r : f.Of X × Row X n = f.get X a n v in (inl r.0, r.1)
  or_get X (inr b) n v = let r : g.Of X × Row X n = g.get X b n v in (inr r.0, r.1)

  abbrev pub or_map : (X Y : Type ℓ) → (X → Y) → f.Of X ⊎ g.Of X → f.Of Y ⊎ g.Of Y
  or_map X Y h (inl x) = inl (f.map X Y h x)
  or_map X Y h (inr y) = inr (g.map X Y h y)

  pub or_get-put : (X : Type ℓ) (x : f.Of X ⊎ g.Of X) (n : Count) (t : Row X n)
      → or_get X (or_shape X x) n (or_put X x n t) ≡ (x, t)
  or_get-put X (inl x) n t = λ i. (inl (f.get-put X x n t i).0, (f.get-put X x n t i).1)
  or_get-put X (inr y) n t = λ i. (inr (g.get-put X y n t i).0, (g.get-put X y n t i).1)

  pub or_put-get : (X : Type ℓ) (a : f.Shape ⊎ g.Shape) (n : Count) (v : Row X (or_count a n))
      → ◌≡◌ {A = (b : f.Shape ⊎ g.Shape) × Row X (or_count b n)}
          (or_shape X (or_get X a n v).0, or_put X (or_get X a n v).0 n (or_get X a n v).1)
          (a, v)
  or_put-get X (inl a) n v = λ i. (inl (f.put-get X a n v i).0, (f.put-get X a n v i).1)
  or_put-get X (inr b) n v = λ i. (inr (g.put-get X b n v i).0, (g.put-get X b n v i).1)

  pub or_get-map :
      (X Y : Type ℓ) (h : X → Y) (a : f.Shape ⊎ g.Shape) (n : Count) (v : Row X (or_count a n))
      → or_get Y a n (over h (or_count a n) v)
        ≡ (or_map X Y h (or_get X a n v).0, over h n (or_get X a n v).1)
  or_get-map X Y h (inl a) n v = λ i. (inl (f.get-map X Y h a n v i).0, (f.get-map X Y h a n v i).1)
  or_get-map X Y h (inr b) n v = λ i. (inr (g.get-map X Y h b n v i).0, (g.get-map X Y h b n v i).1)

  abbrev pub or : Former {ℓ}
  or = record {
    Of = λ X. f.Of X ⊎ g.Of X;
    Shape = f.Shape ⊎ g.Shape;
    count = or_count;
    shape = or_shape;
    put = or_put;
    get = or_get;
    map = or_map;
    get-put = or_get-put;
    put-get = or_put-get;
    get-map = or_get-map;
  }

-- A type that is isomorphic to f's at each X, such as a record of fields or a data type of cases. Its shapes are f's.
-- Nothing asks that split and join be natural in X: `children` and `map` are what split says. With `lem` it can turn on X, as by
-- swapping the values of each type that has two, and then a box that holds `true` has the child `false`. So read the split.
mod _ {ℓ} (f : Former) (R : Type ℓ → Type ℓ) (split : (X : Type ℓ) → R X → f.Of X)
    (join : (X : Type ℓ) → f.Of X → R X)
    (join-split : (X : Type ℓ) (r : R X) → join X (split X r) ≡ r)
    (split-join : (X : Type ℓ) (x : f.Of X) → split X (join X x) ≡ x) where
  abbrev pub via_then : (X : Type ℓ) (n : Count) → f.Of X × Row X n → R X × Row X n
  via_then X n r = (join X r.0, r.1)

  abbrev pub via : Former {ℓ}
  via = record {
    Of = R;
    Shape = f.Shape;
    count = f.count;
    shape = λ X r. f.shape X (split X r);
    put = λ X r. f.put X (split X r);
    get = λ X a n v. via_then X n (f.get X a n v);
    map = λ X Y h r. join Y (f.map X Y h (split X r));
    get-put =
        λ X r n t. ap (via_then X n) (f.get-put X (split X r) n t) ∙ λ i. (join-split X r i, t);
    put-get = λ X a n v.
        (λ i. (f.shape X (split-join X (f.get X a n v).0 i),
          f.put X (split-join X (f.get X a n v).0 i) n (f.get X a n v).1))
        ∙ f.put-get X a n v;
    get-map = λ X Y h a n v. ap (via_then Y n) (f.get-map X Y h a n v) ∙ λ i.
        (join Y (f.map X Y h (sym (split-join X (f.get X a n v).0) i)), over h n (f.get X a n v).1);
  }

-- a path between two pairs with a proof, from a path between the two without
pub along {ℓ} : (A B : Type ℓ) (C : A → Type ℓ)
    → ((a : A) → IsProp (C a))
    → (u w : ((a : A) × C a) × B) → ◌≡◌ {A = A × B} (u.0.0, u.1) (w.0.0, w.1)
    → u ≡ w
along A B C prop u w e =
    λ i. (((e i).0, is_prop→PathP (λ j. C (e j).0) (λ j. prop (e j).0) u.0.1 w.0.1 i), (e i).1)

-- The values of f of which a proposition holds that goes by the shape alone: P at a value is Q at its shape.
mod _ {ℓ} (f : Former) (P : (X : Type ℓ) → f.Of X → Type ℓ) (Q : f.Shape → Type ℓ)
    (P_prop : (X : Type ℓ) (x : f.Of X) → IsProp (P X x)) (Q_prop : (a : f.Shape) → IsProp (Q a))
    (to : (X : Type ℓ) (x : f.Of X) → P X x → Q (f.shape X x))
    (back : (X : Type ℓ) (x : f.Of X) → Q (f.shape X x) → P X x) where
  pub such_got :
      (X : Type ℓ) (a : f.Shape) (n : Count) (v : Row X (f.count a n)) → Q a → P X (f.get X a n v).0
  such_got X a n v q = back X (f.get X a n v).0 (subst Q (λ i. (sym (f.put-get X a n v) i).0) q)

  pub such_mapped : (X Y : Type ℓ) (h : X → Y) (x : f.Of X) → P X x → P Y (f.map X Y h x)
  such_mapped X Y h x p = back Y (f.map X Y h x) (subst Q (sym (shape-map f X Y h x)) (to X x p))

  abbrev pub such_get : (X : Type ℓ) (a : (b : f.Shape) × Q b) (n : Count)
      → Row X (f.count a.0 n)
      → ((x : f.Of X) × P X x) × Row X n
  such_get X a n v =
      let r : f.Of X × Row X n = f.get X a.0 n v in ((r.0, such_got X a.0 n v a.1), r.1)

  abbrev pub such : Former {ℓ}
  such = record {
    Of = λ X. (x : f.Of X) × P X x;
    Shape = (a : f.Shape) × Q a;
    count = λ a. f.count a.0;
    shape = λ X x. (f.shape X x.0, to X x.0 x.1);
    put = λ X x. f.put X x.0;
    get = such_get;
    map = λ X Y h x. (f.map X Y h x.0, such_mapped X Y h x.0 x.1);
    get-put = λ X x n t. along (f.Of X) (Row X n) (P X) (P_prop X) _ _ (f.get-put X x.0 n t);
    put-get = λ X a n v i. (((f.put-get X a.0 n v i).0,
          is_prop→PathP (λ j. Q (f.put-get X a.0 n v j).0) (λ j. Q_prop (f.put-get X a.0 n v j).0)
            (to X (f.get X a.0 n v).0 (such_got X a.0 n v a.1)) a.1 i),
        (f.put-get X a.0 n v i).1);
    get-map =
        λ X Y h a n v. along (f.Of Y) (Row Y n) (P Y) (P_prop Y) _ _ (f.get-map X Y h a.0 n v);
  }

mod _ {ℓ} (g : Former {ℓ}) where
  abbrev pub option_split : (X : Type ℓ) → Option (g.Of X) → Unit {ℓ} ⊎ g.Of X
  option_split X none = inl tt
  option_split X (some y) = inr y

  abbrev pub option_join : (X : Type ℓ) → Unit {ℓ} ⊎ g.Of X → Option (g.Of X)
  option_join X (inl _) = none
  option_join X (inr y) = some y

  pub option_join-split : (X : Type ℓ) (o : Option (g.Of X)) → option_join X (option_split X o) ≡ o
  option_join-split X none = refl
  option_join-split X (some y) = refl

  pub option_split-join : (X : Type ℓ) (x : Unit ⊎ g.Of X) → option_split X (option_join X x) ≡ x
  option_split-join X (inl _) = refl
  option_split-join X (inr y) = refl

  abbrev pub option : Former {ℓ}
  option =
      via (or (const Unit) g) (λ X. Option (g.Of X)) option_split option_join option_join-split
        option_split-join

  abbrev pub list_count : List g.Shape → Count → Count
  list_count [] n = n
  list_count (a ∷ as') n = g.count a (list_count as' n)

  abbrev pub list_put : (X : Type ℓ) (ys : List (g.Of X)) (n : Count)
      → Row X n
      → Row X (list_count (list_map (g.shape X) ys) n)
  list_put X [] n t = t
  list_put X (y ∷ ys) n t = g.put X y (list_count (list_map (g.shape X) ys) n) (list_put X ys n t)

  abbrev pub push :
      (X : Type ℓ) (n : Count) → g.Of X → List (g.Of X) × Row X n → List (g.Of X) × Row X n
  push X n y r = (y ∷ r.0, r.1)

  abbrev pub list_get : (X : Type ℓ) (as' : List g.Shape) (n : Count)
      → Row X (list_count as' n)
      → List (g.Of X) × Row X n
  list_get X [] n v = ([], v)
  list_get X (a ∷ as') n v =
      let r : g.Of X × Row X (list_count as' n) = g.get X a (list_count as' n) v in
      push X n r.0 (list_get X as' n r.1)

  pub list_get-put : (X : Type ℓ) (ys : List (g.Of X)) (n : Count) (t : Row X n)
      → list_get X (list_map (g.shape X) ys) n (list_put X ys n t) ≡ (ys, t)
  list_get-put X [] n t = refl
  list_get-put X (y ∷ ys) n t =
      ap (λ r. push X n r.0 (list_get X (list_map (g.shape X) ys) n r.1))
        (g.get-put X y (list_count (list_map (g.shape X) ys) n) (list_put X ys n t))
      ∙ ap (push X n y) (list_get-put X ys n t)

  abbrev pub atop : (X : Type ℓ) (n : Count)
      → g.Of X
      → (b : List g.Shape) × Row X (list_count b n)
      → (b : List g.Shape) × Row X (list_count b n)
  atop X n y e = (g.shape X y ∷ e.0, g.put X y (list_count e.0 n) e.1)

  pub list_put-get : (X : Type ℓ) (as' : List g.Shape) (n : Count) (v : Row X (list_count as' n))
      → ◌≡◌ {A = (b : List g.Shape) × Row X (list_count b n)}
          (list_map (g.shape X) (list_get X as' n v).0,
            list_put X (list_get X as' n v).0 n (list_get X as' n v).1)
          (as', v)
  list_put-get X [] n v = refl
  list_put-get X (a ∷ as') n v =
      ap (atop X n (g.get X a (list_count as' n) v).0)
        (list_put-get X as' n (g.get X a (list_count as' n) v).1)
      ∙ λ i.
          ((g.put-get X a (list_count as' n) v i).0 ∷ as', (g.put-get X a (list_count as' n) v i).1)

  pub list_get-map :
      (X Y : Type ℓ) (h : X → Y) (as' : List g.Shape) (n : Count) (v : Row X (list_count as' n))
      → list_get Y as' n (over h (list_count as' n) v)
        ≡ (list_map (g.map X Y h) (list_get X as' n v).0, over h n (list_get X as' n v).1)
  list_get-map X Y h [] n v = refl
  list_get-map X Y h (a ∷ as') n v =
      ap (λ r. push Y n r.0 (list_get Y as' n r.1)) (g.get-map X Y h a (list_count as' n) v)
      ∙ ap (push Y n (g.map X Y h (g.get X a (list_count as' n) v).0))
          (list_get-map X Y h as' n (g.get X a (list_count as' n) v).1)

  abbrev pub list : Former {ℓ}
  list = record {
    Of = λ X. List (g.Of X);
    Shape = List g.Shape;
    count = list_count;
    shape = λ X. list_map (g.shape X);
    put = list_put;
    get = list_get;
    map = λ X Y h. list_map (g.map X Y h);
    get-put = list_get-put;
    put-get = list_put-get;
    get-map = list_get-map;
  }

  abbrev pub row_count : (m : Count) → Row g.Shape m → Count → Count
  row_count none_left _ n = n
  row_count (one_more m) as' n = g.count as'.0 (row_count m as'.1 n)

  abbrev pub row_put : (X : Type ℓ) (m : Count) (ys : Row (g.Of X) m) (n : Count)
      → Row X n
      → Row X (row_count m (over (g.shape X) m ys) n)
  row_put X none_left _ n t = t
  row_put X (one_more m) ys n t =
      g.put X ys.0 (row_count m (over (g.shape X) m ys.1) n) (row_put X m ys.1 n t)

  abbrev pub more : (X : Type ℓ) (m n : Count)
      → g.Of X
      → Row (g.Of X) m × Row X n
      → Row (g.Of X) (one_more m) × Row X n
  more X m n y r = ((y, r.0), r.1)

  abbrev pub row_get : (X : Type ℓ) (m : Count) (as' : Row g.Shape m) (n : Count)
      → Row X (row_count m as' n)
      → Row (g.Of X) m × Row X n
  row_get X none_left _ n v = (tt, v)
  row_get X (one_more m) as' n v =
      let r : g.Of X × Row X (row_count m as'.1 n) = g.get X as'.0 (row_count m as'.1 n) v in
      more X m n r.0 (row_get X m as'.1 n r.1)

  pub row_get-put : (X : Type ℓ) (m : Count) (ys : Row (g.Of X) m) (n : Count) (t : Row X n)
      → row_get X m (over (g.shape X) m ys) n (row_put X m ys n t) ≡ (ys, t)
  row_get-put X none_left ys n t = refl
  row_get-put X (one_more m) ys n t =
      ap (λ r. more X m n r.0 (row_get X m (over (g.shape X) m ys.1) n r.1))
        (g.get-put X ys.0 (row_count m (over (g.shape X) m ys.1) n) (row_put X m ys.1 n t))
      ∙ ap (more X m n ys.0) (row_get-put X m ys.1 n t)

  abbrev pub row_atop : (X : Type ℓ) (m n : Count)
      → g.Of X
      → (b : Row g.Shape m) × Row X (row_count m b n)
      → (b : Row g.Shape (one_more m)) × Row X (row_count (one_more m) b n)
  row_atop X m n y e = ((g.shape X y, e.0), g.put X y (row_count m e.0 n) e.1)

  pub row_put-get :
      (X : Type ℓ) (m : Count) (as' : Row g.Shape m) (n : Count) (v : Row X (row_count m as' n))
      → ◌≡◌ {A = (b : Row g.Shape m) × Row X (row_count m b n)}
          (over (g.shape X) m (row_get X m as' n v).0,
            row_put X m (row_get X m as' n v).0 n (row_get X m as' n v).1)
          (as', v)
  row_put-get X none_left as' n v = refl
  row_put-get X (one_more m) as' n v =
      ap (row_atop X m n (g.get X as'.0 (row_count m as'.1 n) v).0)
        (row_put-get X m as'.1 n (g.get X as'.0 (row_count m as'.1 n) v).1)
      ∙ λ i. (((g.put-get X as'.0 (row_count m as'.1 n) v i).0, as'.1),
          (g.put-get X as'.0 (row_count m as'.1 n) v i).1)

  pub row_get-map :
      (X Y : Type ℓ) (h : X → Y) (m : Count) (as' : Row g.Shape m) (n : Count)
      (v : Row X (row_count m as' n))
      → row_get Y m as' n (over h (row_count m as' n) v)
        ≡ (over (g.map X Y h) m (row_get X m as' n v).0, over h n (row_get X m as' n v).1)
  row_get-map X Y h none_left as' n v = refl
  row_get-map X Y h (one_more m) as' n v =
      ap (λ r. more Y m n r.0 (row_get Y m as'.1 n r.1))
        (g.get-map X Y h as'.0 (row_count m as'.1 n) v)
      ∙ ap (more Y m n (g.map X Y h (g.get X as'.0 (row_count m as'.1 n) v).0))
          (row_get-map X Y h m as'.1 n (g.get X as'.0 (row_count m as'.1 n) v).1)

  -- exactly m of g's, as an array holds them
  abbrev pub row : Count → Former {ℓ}
  row m = record {
    Of = λ X. Row (g.Of X) m;
    Shape = Row g.Shape m;
    count = row_count m;
    shape = λ X. over (g.shape X) m;
    put = λ X. row_put X m;
    get = λ X. row_get X m;
    map = λ X Y h. over (g.map X Y h) m;
    get-put = λ X. row_get-put X m;
    put-get = λ X. row_put-get X m;
    get-map = λ X Y h. row_get-map X Y h m;
  }

-- f's children are g's values
mod _ {ℓ} (f g : Former {ℓ}) where
  abbrev pub close : (X : Type ℓ) (a : f.Shape) (n : Count)
      → Row (g.Of X) (arity f a) × Row X n
      → f.Of (g.Of X) × Row X n
  close X a n r = (build f (g.Of X) a r.0, r.1)

  abbrev pub opened : (X : Type ℓ) (n : Count)
      → Row X n
      → (a : f.Shape) × Row (g.Of X) (arity f a)
      → (b : (a : f.Shape) × Row g.Shape (arity f a)) × Row X ((row g (arity f b.0)).count b.1 n)
  opened X n t e = ((e.0, over (g.shape X) (arity f e.0) e.1), (row g (arity f e.0)).put X e.1 n t)

  abbrev pub comp : Former {ℓ}
  comp = record {
    Of = λ X. f.Of (g.Of X);
    Shape = (a : f.Shape) × Row g.Shape (arity f a);
    count = λ a. (row g (arity f a.0)).count a.1;
    shape = λ X x. (f.shape (g.Of X) x,
        over (g.shape X) (arity f (f.shape (g.Of X) x)) (children f (g.Of X) x));
    put = λ X x. (row g (arity f (f.shape (g.Of X) x))).put X (children f (g.Of X) x);
    get = λ X a n v. close X a.0 n ((row g (arity f a.0)).get X a.1 n v);
    map = λ X Y h. f.map (g.Of X) (g.Of Y) (g.map X Y h);
    get-put = λ X x n t.
        ap (close X (f.shape (g.Of X) x) n)
          ((row g (arity f (f.shape (g.Of X) x))).get-put X (children f (g.Of X) x) n t)
        ∙ λ i. (build-children f (g.Of X) x i, t);
    put-get = λ X a n v.
        ap (opened X n ((row g (arity f a.0)).get X a.1 n v).1)
          (children-build f (g.Of X) a.0 ((row g (arity f a.0)).get X a.1 n v).0)
        ∙ λ i. ((a.0, ((row g (arity f a.0)).put-get X a.1 n v i).0),
            ((row g (arity f a.0)).put-get X a.1 n v i).1);
    get-map = λ X Y h a n v. ap (close Y a.0 n) ((row g (arity f a.0)).get-map X Y h a.1 n v) ∙ λ i.
        (sym
            (map-build f (g.Of X) (g.Of Y) (g.map X Y h) a.0
              ((row g (arity f a.0)).get X a.1 n v).0)
            i,
          over h n ((row g (arity f a.0)).get X a.1 n v).1);
  }
