-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- (A case that no clause reaches, and that its own index equations do not refute, wants its
-- absurd clause written: matches §4.8. So each function has the clause for its path constructor written, as `g (merid a i) x = elim x [
-- ]`, and `fe`, `fe2` the case; such a clause is a split of the function's own tree with no case, and meets the cube's faces by its type (§3.8,
-- §14.6). antt's spelling is no longer to omit the clause. Where the words below tell how such a match is compiled, they tell of the compiler before
-- that.)
-- An OWED argument — one after the higher-inductive argument, which the path constructor's
-- pending cube re-binds beneath its dimension — that is EMPTY where the cube binds it needs no
-- clause for the path constructor, exactly as its `⊥` twin never did
-- (`EmptyOwedArgumentBeneathPendingCube`): the zero-row discharge opens the cubes owing the
-- variable and makes the empty eliminator — index equations, no-confusion methods and all — on
-- the variable as re-bound inside, INTO the cube's own type `Ext i. Π Ω. G [faces]` as it stood
-- before opening, then takes that at the cube's dimension and re-bound members; at each face the
-- application is the neighboring point case by the extension type's boundary equation, so the
-- case passes by computation and mentions nothing of the variable outside the cube
-- (matches §4.5, §6.5; docs/kernel/
-- extension-types.md §2). A FREE owed empty variable (`Fin zero`, `⊥`, `Le (suc
-- n) zero` here) goes the way every free owed split goes — the cube commuted, the empty eliminator
-- made at the commuted cube type (matches §6.5) — when
-- the innermost pending cube alone owes it and outside a `mutual` block; one empty INSIDE the cube
-- alone (`gC`, `gB`: its type mentions the dimension there), one owed by an outer cube with another
-- pending beneath (`f6`), and the `mutual` members still go through; the verdicts are the same
-- either way. An owed variable of an indexed family once stood inside the
-- opened cube as the plain eliminator, stuck on the variable at the faces: the `Fin zero`, `Le`
-- and `IsZ` functions here were each a BoundaryMismatch while `IndexedEmptyFieldBeneathCube`
-- (the same families as the path constructor's own FIELD) and the `⊥` versions outside a
-- `mutual` block were admitted; the variables empty only INSIDE the cube (`gC`, `gB` below,
-- with values at the poles) had no admissible spelling at all; and in a `mutual` block both
-- members were refused with a blanked term, the `⊥` version included (`fa⊥`/`fb⊥`).
-- Cubical Agda (2.8.0) accepts `g`, `g5`, `g9`, `k`, `f6`, written with an absurd clause
-- `g (merid a i) ()` or with that clause omitted.
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊥ : Type 0 where
data Bool : Type 0 where
  true false : Bool
data Fin : ℕ → Type 0 where
  fz : {n : ℕ} → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
data Le : ℕ → ℕ → Type 0 where
  le-z : {n : ℕ} → Le zero n
  le-s : {m n : ℕ} → Le m n → Le (suc m) (suc n)
data IsZ (A : Type 0) : ℕ → Type 0 where
  isz : IsZ A zero
data Susp (A : Type 0) : Type 0 where
  north south : Susp A
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
data J : Type 0 where
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
-- the follow-up's own example
abbrev g : Susp Bool → Fin zero → J
g north x = ja
g south x = jb
g (merid a i) x = elim x [ ]
-- owed arguments before and after the empty one, the faces naming them
abbrev g4 : ℕ → Susp Bool → ℕ → Fin zero → ℕ → ℕ
g4 a north b x c = a
g4 a south b x c = c
g4 a (merid d i) b x c = elim x [ ]
-- the empty argument LEFT of the higher-inductive one
abbrev g7 : Fin zero → Susp Bool → ℕ → ℕ
g7 x north n = n
g7 x south n = suc n
g7 x (merid d i) n = elim x [ ]
-- its type names an EARLIER owed argument, which the cube re-binds (at the same type): empty at
-- either binding, found so at the outer one
abbrev g5 : Susp Bool → (n : ℕ) → Le (suc n) zero → ℕ
g5 north n l = n
g5 south n l = suc n
g5 (merid d i) n l = elim l [ ]
-- the empty family's PARAMETER is an owed argument
abbrev g9 : Susp Bool → (A : Type 0) → IsZ A (suc zero) → ℕ
g9 north A z = zero
g9 south A z = suc zero
g9 (merid d i) A z = elim z [ ]
-- a LATER owed argument typed by the empty one
abbrev P : Fin zero → Type 0
P x = ℕ
abbrev g8 : Susp Bool → (x : Fin zero) → P x → ℕ
g8 north x p = p
g8 south x p = zero
g8 (merid d i) x p = elim x [ ]
-- the empty argument owed by `T n`'s path constructor, its indices naming a constructor FIELD of
-- the split above
abbrev T : ℕ → Type 0
T zero = ℕ
T (suc n) = J
abbrev k : (n : ℕ) → T n → Le (suc n) zero → J
k zero t l = ja
k (suc n) ja l = ja
k (suc n) jb l = jb
k (suc n) (jp i) l = elim l [ ]
-- beneath TWO pending cubes
abbrev f6 : Susp (Susp Bool) → Fin zero → J
f6 north x = ja
f6 south x = jb
f6 (merid north i) x = jp i
f6 (merid south i) x = jp i
f6 (merid (merid d j) i) x = elim x [ ]
-- its type naming the matched argument only through a phantom definition: `Fin zero` by
-- conversion at either binding
abbrev K : Type 0 → Susp Bool → Type 0
K A s = A
abbrev g3 : (s : Susp Bool) → K (Fin zero) s → ℕ → ℕ
g3 north x n = n
g3 south x n = suc n
g3 (merid d i) x n = elim x [ ]
-- empty only INSIDE the cube, with VALUES at the poles: `E s` is `⊥` clause by clause, `Fin (cnt s)`
-- has no constructor only at `cnt (merid b i) ↦ zero` — no variable of an empty type exists outside
-- the cube, and the eliminator inside passes the faces only by going through the cube
abbrev E : Susp Bool → Type 0
E north = ⊥
E south = ⊥
E (merid b i) = ⊥
abbrev gC : (s : Susp Bool) → E s → J
gC north e = ja
gC south e = jb
gC (merid d i) e = elim e [ ]
abbrev cnt : Susp Bool → ℕ
cnt north = zero
cnt south = zero
cnt (merid b i) = zero
abbrev gB : (s : Susp Bool) → Fin (cnt s) → J
gB north y = ja
gB south y = jb
gB (merid d i) y = elim y [ ]
-- beneath a RECURSIVE higher inductive type's cube, with a structural call that changes the later
-- arguments: the clause equations hold judgmentally only because the path case captures nothing
-- of `n`, `l` outside the cube (the outside eliminator captured them, and matches §13's
-- confirmation failed on `h3`/`g1`, or — `g6` — on the re-bound stale `n`)
data M : Type 0 where
  m0 : M
  m1 : M → M
  mp : (m : M) (i : 𝕀) → M [ i = 0 ↦ m1 m | i = 1 ↦ m ]
abbrev g6 : M → (n : ℕ) → ⊥ → ℕ
g6 m0 n l = n
g6 (m1 m) n l = g6 m (suc n) l
g6 (mp m i) n l = elim l [ ]
abbrev h3 : M → (n : ℕ) → ⊥ → ℕ
h3 m0 n l = n
h3 (m1 m) n l = h3 m (suc n) (elim l [ ])
h3 (mp m i) n l = elim l [ ]
abbrev g1 : M → (n : ℕ) → Le (suc n) zero → ℕ
g1 m0 n l = n
g1 (m1 m) n l = g1 m (suc n) (elim l [ ])
g1 (mp m i) n l = elim l [ ]
-- a dependent sibling FIELD owed through its type (`e : E s` after the matched `s` inside a
-- constructor pattern), by clauses and by an `elim` expression — the expression's compiler shares
-- the discharge and its cubes
data W : Type 0 where
  w : (s : Susp Bool) → E s → W
abbrev fw : W → J
fw (w north e) = ja
fw (w south e) = jb
fw (w (merid d i) e) = elim e [ ]
abbrev fe : W → J
fe t = elim t [ w north e ↦ ja | w south e ↦ jb | w (merid d i) e ↦ elim e [ ] ]
data W2 : Type 0 where
  w2 : Susp Bool → Fin zero → W2
abbrev fe2 : W2 → J
fe2 t = elim t [ w2 north x ↦ ja | w2 south x ↦ jb | w2 (merid d i) x ↦ elim x [ ] ]
-- in a `mutual` function block, at a member's ROOT split: the method travels to the sibling closed
-- at the block's base, which it is only because it mentions no outer binding of `x` (the
-- outside eliminator on the `⊥` version did, and both members were refused with a blanked term)
mutual
  data NodeH : Type 0 where
    lf : NodeH
    wrap : ChainH → NodeH
  data ChainH : Type 0 where
    nl : ChainH
    lk : (c : NodeH) (i : 𝕀) → ChainH [ i = 0 ↦ nl | i = 1 ↦ nl ]
abbrev mutual
  fa : NodeH → Bool → Fin zero → ℕ
  fa lf b x = zero
  fa (wrap c) b x = fb c b x
  fb : ChainH → Bool → Fin zero → ℕ
  fb nl b x = zero
  fb (lk c i) b x = elim x [ ]
abbrev mutual
  fa⊥ : NodeH → Bool → ⊥ → ℕ
  fa⊥ lf b x = zero
  fa⊥ (wrap c) b x = fb⊥ c b x
  fb⊥ : ChainH → Bool → ⊥ → ℕ
  fb⊥ nl b x = zero
  fb⊥ (lk c i) b x = elim x [ ]
