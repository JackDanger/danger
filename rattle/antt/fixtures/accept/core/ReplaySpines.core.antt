-- expect: accept
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Evaluation — the postponed replay of argument frames over a glued value, across the shapes
-- it can meet (the bulk append): glued heads whose unfolding is
-- glued again, neutral heads carrying extension / unstable / eliminator / projection frames,
-- composition heads — each applied through a definition so that the arguments arrive by the
-- Elims replay, and each compared against the directly written term, often under a face
-- assumed after the value was built.
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m

one : ℕ
one = suc zero
two : ℕ
two = suc one
three : ℕ
three = suc two

F : Type 0
F = ℕ → ℕ → ℕ

F3 : Type 0
F3 = ℕ → ℕ → ℕ → ℕ

idf : (A : Type 0) → A → A
idf = λ A x. x

-- (1) glued over glued over λ-telescope
add3 : F3
add3 = λ a b c. add a (add b c)
add3' : F3
add3' = add3
add3'' : F3
add3'' = idf F3 add3'
add3''' : F3
add3''' = idf F3 (idf F3 add3'')

six : ℕ
six = add3''' one two three
sixIs : Path ℕ six (suc (suc (suc three)))
sixIs = ⟨_⟩ six
open3 : (x y z : ℕ) → Path ℕ (add3''' x y z) (add x (add y z))
open3 = λ x y z. ⟨_⟩ add3''' x y z
eta3 : (x y : ℕ) → Path (ℕ → ℕ) (add3''' x y) (λ z. add x (add y z))
eta3 = λ x y. ⟨_⟩ add3''' x y
partial1 : (x : ℕ) → Path F (add3''' x) (add3 x)
partial1 = λ x. ⟨_⟩ add3''' x

-- (2) neutral head: a variable
ap2 : F → F
ap2 = λ f. f
ap2' : F → F
ap2' = idf (F → F) ap2
t1 : (f : F) (x y : ℕ) → Path ℕ (ap2' f x y) (f x y)
t1 = λ f x y. ⟨_⟩ f x y

-- (3) neutral head with an extension frame, the face assumed before and after the value is built
ap2p : (f g : F) (p : Path F f g) (i : 𝕀) → F
ap2p = λ f g p (i : 𝕀). ap2' (p @ i)
t2a : (f g : F) (p : Path F f g) (i : 𝕀) (x y : ℕ) → [i = 0] → Path ℕ (ap2p f g p i x y) (f x y)
t2a = λ f g p (i : 𝕀) x y. λ [i = 0]. ⟨_⟩ f x y
t2b : (f g : F) (p : Path F f g) (i : 𝕀) (x y : ℕ) → [i = 1] → Path ℕ (ap2p f g p i x y) (g x y)
t2b = λ f g p (i : 𝕀) x y. let v : ℕ = ap2p f g p i x y in λ [i = 1]. ⟨_⟩ v
t2c : (f g : F) (p : Path F f g) (i : 𝕀) (x y : ℕ) → Path ℕ (ap2p f g p i x y) ((p @ i) x y)
t2c = λ f g p (i : 𝕀) x y. ⟨_⟩ ap2p f g p i x y
nf2 : (f g : F) (p : Path F f g) (i : 𝕀) → ℕ → ℕ → ℕ
nf2 = λ f g p (i : 𝕀) x. let h : ℕ → ℕ = ap2p f g p i x in λ y. h (h y)

-- (4) unstable heads of function type: out_s under a cofibration variable, vproj at both ends
t3 : (φ : 𝔽) (f : [φ] → F) (u : Sub F [φ ↦ f *]) (x y : ℕ) → [φ] → Path ℕ (ap2' (out_s u) x y) (f * x y)
t3 = λ (φ : 𝔽) f u x y. let v : ℕ = ap2' (out_s u) x y in λ [φ]. ⟨_⟩ v
t4a : (e : Equiv {0} F F) (i : 𝕀) (w : V i F F e) (x y : ℕ) → [i = 1] → Path ℕ (ap2' (vproj i [] F [] w) x y) (w x y)
t4a = λ e (i : 𝕀) w x y. let v : ℕ = ap2' (vproj i F F e w) x y in λ [i = 1]. ⟨_⟩ v
t4b : (e : Equiv {0} F F) (i : 𝕀) (w : V i F F e) (x y : ℕ) → [i = 0] → Path ℕ (ap2' (vproj i F F e w) x y) (e.0 w x y)
t4b = λ e (i : 𝕀) w x y. let v : ℕ = ap2' (vproj i F F e w) x y in λ [i = 0]. ⟨_⟩ v

-- (5) a composition at Π as the head (a Val::HCom, not neutral or glued: must still go frame by frame)
hc : (i : 𝕀) (t : 𝕀 → F) (f : Sub F [i = 1 ↦ t 0]) → F
hc = λ (i : 𝕀) t f. ap2' (hcom 0 1 F [ i = 1 ↦ z. t z ] (out_s f))
t5a : (i : 𝕀) (t : 𝕀 → F) (f : Sub F [i = 1 ↦ t 0]) (x y : ℕ)
    → Path ℕ (hc i t f x y) (hcom 0 1 ℕ [ i = 1 ↦ z. t z x y ] (out_s f x y))
t5a = λ (i : 𝕀) t f x y. ⟨_⟩ hc i t f x y
t5b : (i : 𝕀) (t : 𝕀 → F) (f : Sub F [i = 1 ↦ t 0]) (x y : ℕ) → [i = 1] → Path ℕ (hc i t f x y) (t 1 x y)
t5b = λ (i : 𝕀) t f x y. let v : ℕ = hc i t f x y in λ [i = 1]. ⟨_⟩ v
hcd : (r s : 𝕀) (i : 𝕀) (t : 𝕀 → F) (f : Sub F [i = 1 ↦ t r]) → F
hcd = λ (r s i : 𝕀) t f. ap2' (hcom r s F [ i = 1 ↦ z. t z ] (out_s f))
t5c : (r s i : 𝕀) (t : 𝕀 → F) (f : Sub F [i = 1 ↦ t r]) (x y : ℕ) → [r = s] → Path ℕ (hcd r s i t f x y) (out_s f x y)
t5c = λ (r s i : 𝕀) t f x y. let v : ℕ = hcd r s i t f x y in λ [r = s]. ⟨_⟩ v

-- (6) an eliminator short of its scrutinee as the head, then a neutral scrutinee, then two more arguments
ap4 : F3 → F3
ap4 = λ f. f
ap4' : F3 → F3
ap4' = idf (F3 → F3) ap4
addE : F3
addE = elim ℕ {0} (λ _. F) (λ y w. add y w) (λ k ih y w. suc (ih y w))
t6a : (n y w : ℕ) → Path ℕ (ap4' addE n y w) (elim ℕ {0} (λ _. F) (λ y w. add y w) (λ k ih y w. suc (ih y w)) n y w)
t6a = λ n y w. ⟨_⟩ ap4' addE n y w
t6b : Path ℕ (ap4' addE two one three) six
t6b = ⟨_⟩ six
t6c : (n y w : ℕ) → Path ℕ (ap4' (elim ℕ {0} (λ _. F) (λ y w. add y w) (λ k ih y w. suc (ih y w))) (suc n) y w) (suc (ap4' addE n y w))
t6c = λ n y w. ⟨_⟩ suc (ap4' addE n y w)

-- (7) a projection frame already on the neutral before the run of arguments
R : Type 0
R = {fn : F; k : ℕ}
idR : R → R
idR = λ r. r
t7 : (r : R) (x y : ℕ) → Path ℕ ((idR r).fn x y) (r.fn x y)
t7 = λ r x y. ⟨_⟩ (idR r).fn x y
t7b : (r : R) (x : ℕ) → Path (ℕ → ℕ) ((idR (idR r)).fn x) (r.fn x)
t7b = λ r x. ⟨_⟩ r.fn x
mkR : F → R
mkR = λ f. record { fn = f; k = zero }
t7c : (x y : ℕ) → Path ℕ ((idR (mkR (add3'' one))).fn x y) (suc (add x y))
t7c = λ x y. ⟨_⟩ (idR (mkR (add3'' one))).fn x y

-- (8) an extension frame after the run: a glued head applied, then @
idP : (f g : F) → Path F f g → Path F f g
idP = λ f g p. p
t8 : (f g : F) (p : Path F f g) (i : 𝕀) (x : ℕ) → [i = 0] → Path (ℕ → ℕ) ((idf (Path F f g) (idP f g p) @ i) x) (f x)
t8 = λ f g p (i : 𝕀) x. let h : ℕ → ℕ = (idf (Path F f g) (idP f g p) @ i) x in λ [i = 0]. ⟨_⟩ h


-- (9) the ForceTree shape in small: every node's "and L R" is a replay meeting a glued head under more arguments
CB : Type 1
CB = (B : Type 0) → B → B → B
ctrue : CB
ctrue = λ B t f. t
cand : CB → CB → CB
cand = λ a b B t f. a B (b B t f) f
CN : Type 3
CN = (N : Type 2) → (N → N) → N → N
c4 : CN
c4 = λ N s z. s (s (s (s z)))
CT : Type 2
CT = (T : Type 1) → (T → T → T) → T → T
cleaf : CT
cleaf = λ T n l. l
cnode : CT → CT → CT
cnode = λ t1 t2 T n l. n (t1 T n l) (t2 T n l)
cfull : CN → CT
cfull = λ n. n CT (λ t. cnode t t) cleaf
cforce : CT → CB
cforce = λ t. t CB cand ctrue
CEq : CB → CB → Type 2
CEq = λ x y. (P : CB → Type 1) → P x → P y
forced4 : CEq (cforce (cfull c4)) ctrue
forced4 = λ P px. px
t4tree : CT
t4tree = cfull c4
t4treeb : CT
t4treeb = cnode (cfull (λ N s z. s (s (s z)))) (cfull (λ N s z. s (s (s z))))
conv4 : (P : CT → Type 1) → P t4tree → P t4treeb
conv4 = λ P p. p
