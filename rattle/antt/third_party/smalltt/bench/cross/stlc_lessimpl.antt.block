-- Modified by Anthropic, 2026-12-13

-- smalltt bench/stlc_lessimpl.stt (András Kovács) in antt's surface language; see stlc_small.block.antt.
abbrev Ty§ : Type 1
Ty§ = (T : Type 0) (nat top bot : T) (arr prod sum : T → T → T) → T

abbrev nat§ : Ty§
nat§ = λ T n t b a p s. n
abbrev top§ : Ty§
top§ = λ T n t b a p s. t
abbrev bot§ : Ty§
bot§ = λ T n t b a p s. b

abbrev arr§ : Ty§ → Ty§ → Ty§
arr§ = λ A B T n t b a p s. a (A T n t b a p s) (B T n t b a p s)

abbrev prod§ : Ty§ → Ty§ → Ty§
prod§ = λ A B T n t b a p s. p (A T n t b a p s) (B T n t b a p s)

abbrev sum§ : Ty§ → Ty§ → Ty§
sum§ = λ A B T n t b a p s. s (A T n t b a p s) (B T n t b a p s)

abbrev Con§ : Type 1
Con§ = (C : Type 0) (n : C) (s : C → Ty§ → C) → C

abbrev nil§ : Con§
nil§ = λ C n s. n

abbrev snoc§ : Con§ → Ty§ → Con§
snoc§ = λ Γ A C n s. s (Γ C n s) A

abbrev Var§ : Con§ → Ty§ → Type 1
Var§ = λ Γ A.
   (W : Con§ → Ty§ → Type 0)
   (z : (Γ : Con§) (A : Ty§) → W (snoc§ Γ A) A)
   (s : (Γ : Con§) (B A : Ty§) → W Γ A → W (snoc§ Γ B) A)
 → W Γ A

abbrev vz§ : {Γ : Con§} {A : Ty§} → Var§ (snoc§ Γ A) A
vz§ = λ W z s. z _ _

abbrev vs§ : {Γ : Con§} {B A : Ty§} → Var§ Γ A → Var§ (snoc§ Γ B) A
vs§ = λ x W z s. s _ _ _ (x W z s)

abbrev Tm§ : Con§ → Ty§ → Type 1
Tm§ = λ Γ A.
   (R  : Con§ → Ty§ → Type 0)
   (v  : (Γ : Con§) (A : Ty§) → Var§ Γ A → R Γ A)
   (l  : (Γ : Con§) (A B : Ty§) → R (snoc§ Γ A) B → R Γ (arr§ A B))
   (p  : (Γ : Con§) (A B : Ty§) → R Γ (arr§ A B) → R Γ A → R Γ B)
   (o  : (Γ : Con§) → R Γ top§)
   (pr : (Γ : Con§) (A B : Ty§) → R Γ A → R Γ B → R Γ (prod§ A B))
   (f1 : (Γ : Con§) (A B : Ty§) → R Γ (prod§ A B) → R Γ A)
   (f2 : (Γ : Con§) (A B : Ty§) → R Γ (prod§ A B) → R Γ B)
   (le : (Γ : Con§) (A B : Ty§) → R Γ A → R Γ (sum§ A B))
   (ri : (Γ : Con§) (A B : Ty§) → R Γ B → R Γ (sum§ A B))
   (cs : (Γ : Con§) (A B C : Ty§) → R Γ (sum§ A B) → R Γ (arr§ A C) → R Γ (arr§ B C) → R Γ C)
   (ze : (Γ : Con§) → R Γ nat§)
   (su : (Γ : Con§) → R Γ nat§ → R Γ nat§)
   (rc : (Γ : Con§) (A : Ty§) → R Γ nat§ → R Γ (arr§ nat§ (arr§ A A)) → R Γ A → R Γ A)
 → R Γ A

abbrev var§ : {Γ : Con§} {A : Ty§} → Var§ Γ A → Tm§ Γ A
var§ = λ x R v l p o pr f1 f2 le ri cs ze su rc. v _ _ x

abbrev lam§ : {Γ : Con§} {A B : Ty§} → Tm§ (snoc§ Γ A) B → Tm§ Γ (arr§ A B)
lam§ = λ t R v l p o pr f1 f2 le ri cs ze su rc. l _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc)

abbrev app§ : {Γ : Con§} {A B : Ty§} → Tm§ Γ (arr§ A B) → Tm§ Γ A → Tm§ Γ B
app§ = λ t u R v l p o pr f1 f2 le ri cs ze su rc. p _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc) (u R v l p o pr f1 f2 le ri cs ze su rc)

abbrev tt§ : {Γ : Con§} → Tm§ Γ top§
tt§ = λ R v l p o pr f1 f2 le ri cs ze su rc. o _

abbrev pair§ : {Γ : Con§} {A B : Ty§} → Tm§ Γ A → Tm§ Γ B → Tm§ Γ (prod§ A B)
pair§ = λ t u R v l p o pr f1 f2 le ri cs ze su rc. pr _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc) (u R v l p o pr f1 f2 le ri cs ze su rc)

abbrev fst§ : {Γ : Con§} {A B : Ty§} → Tm§ Γ (prod§ A B) → Tm§ Γ A
fst§ = λ t R v l p o pr f1 f2 le ri cs ze su rc. f1 _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc)

abbrev snd§ : {Γ : Con§} {A B : Ty§} → Tm§ Γ (prod§ A B) → Tm§ Γ B
snd§ = λ t R v l p o pr f1 f2 le ri cs ze su rc. f2 _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc)

abbrev left§ : {Γ : Con§} {A B : Ty§} → Tm§ Γ A → Tm§ Γ (sum§ A B)
left§ = λ t R v l p o pr f1 f2 le ri cs ze su rc. le _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc)

abbrev right§ : {Γ : Con§} {A B : Ty§} → Tm§ Γ B → Tm§ Γ (sum§ A B)
right§ = λ t R v l p o pr f1 f2 le ri cs ze su rc. ri _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc)

abbrev case§ : {Γ : Con§} {A B C : Ty§} → Tm§ Γ (sum§ A B) → Tm§ Γ (arr§ A C) → Tm§ Γ (arr§ B C) → Tm§ Γ C
case§ = λ t u w R v l p o pr f1 f2 le ri cs ze su rc. cs _ _ _ _ (t R v l p o pr f1 f2 le ri cs ze su rc) (u R v l p o pr f1 f2 le ri cs ze su rc) (w R v l p o pr f1 f2 le ri cs ze su rc)

abbrev zero§ : {Γ : Con§} → Tm§ Γ nat§
zero§ = λ R v l p o pr f1 f2 le ri cs ze su rc. ze _

abbrev suc§ : {Γ : Con§} → Tm§ Γ nat§ → Tm§ Γ nat§
suc§ = λ t R v l p o pr f1 f2 le ri cs ze su rc. su _ (t R v l p o pr f1 f2 le ri cs ze su rc)

abbrev rec§ : {Γ : Con§} {A : Ty§} → Tm§ Γ nat§ → Tm§ Γ (arr§ nat§ (arr§ A A)) → Tm§ Γ A → Tm§ Γ A
rec§ = λ t u w R v l p o pr f1 f2 le ri cs ze su rc. rc _ _ (t R v l p o pr f1 f2 le ri cs ze su rc) (u R v l p o pr f1 f2 le ri cs ze su rc) (w R v l p o pr f1 f2 le ri cs ze su rc)

abbrev v0§ : {Γ : Con§} {A : Ty§} → Tm§ (snoc§ Γ A) A
v0§ = var§ vz§

abbrev v1§ : {Γ : Con§} {A B : Ty§} → Tm§ (snoc§ (snoc§ Γ A) B) A
v1§ = var§ (vs§ vz§)

abbrev v2§ : {Γ : Con§} {A B C : Ty§} → Tm§ (snoc§ (snoc§ (snoc§ Γ A) B) C) A
v2§ = var§ (vs§ (vs§ vz§))

abbrev v3§ : {Γ : Con§} {A B C D : Ty§} → Tm§ (snoc§ (snoc§ (snoc§ (snoc§ Γ A) B) C) D) A
v3§ = var§ (vs§ (vs§ (vs§ vz§)))

abbrev tbool§ : Ty§
tbool§ = sum§ top§ top§

abbrev true§ : {Γ : Con§} → Tm§ Γ tbool§
true§ = left§ tt§

abbrev tfalse§ : {Γ : Con§} → Tm§ Γ tbool§
tfalse§ = right§ tt§

abbrev ifthenelse§ : {Γ : Con§} {A : Ty§} → Tm§ Γ (arr§ tbool§ (arr§ A (arr§ A A)))
ifthenelse§ = lam§ (lam§ (lam§ (case§ v2§ (lam§ v2§) (lam§ v1§))))

abbrev times4§ : {Γ : Con§} {A : Ty§} → Tm§ Γ (arr§ (arr§ A A) (arr§ A A))
times4§ = lam§ (lam§ (app§ v1§ (app§ v1§ (app§ v1§ (app§ v1§ v0§)))))

abbrev add§ : {Γ : Con§} → Tm§ Γ (arr§ nat§ (arr§ nat§ nat§))
add§ = lam§ (rec§ v0§
       (lam§ (lam§ (lam§ (suc§ (app§ v1§ v0§)))))
       (lam§ v0§))

abbrev mul§ : {Γ : Con§} → Tm§ Γ (arr§ nat§ (arr§ nat§ nat§))
mul§ = lam§ (rec§ v0§
       (lam§ (lam§ (lam§ (app§ (app§ add§ (app§ v1§ v0§)) v0§))))
       (lam§ zero§))

abbrev fact§ : {Γ : Con§} → Tm§ Γ (arr§ nat§ nat§)
fact§ = lam§ (rec§ v0§ (lam§ (lam§ (app§ (app§ mul§ (suc§ v1§)) v0§)))
           (suc§ zero§))
