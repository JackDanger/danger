# The theory of AnTT: telescopes, records, data

*Sections 14 and 17 to 23 of AnTT's theory. `theory.md` has sections 0 to 13 and says how the tables are read; `theory-universe.md` has sections 15 and 16. Pointed at from `theory.md`, sections 0, 8, 9, 10, 12 and 13.*

*What this file is.* What the annotated form of a data declaration is, when it is admitted, which constants and equations it adds, and how the kernel's raw terms are read as terms of that theory. It says in `theory.md`'s own terms what `signatures.md`, `eliminators.md`, `hits.md`, `indexed-families.md` and `kan-data.md` say on raw terms. Tables: M (telescopes), S (the declaration), B (boundary terms), BT (boundary terms, typed), N (what a declaration adds), E (eliminators), G (Kan operations at data). Rows R8 to R13, K7 to K10, K13, Δ3a and Δ4a continue tables of `theory.md`.

*How it was checked.* In three readings. One opened every cited page of the thesis, of Cavallo–Harper and of Angiuli's thesis as an image. One attacked the rows with programs and on paper, and read the kernel and the reference checker for rules without a row. After the letters were changed, one compared the new text with the reviewed one row by row. (`theory.md`, section 0, says what "both checkers" are.)

*Tags.* [RUN]: a program gave it on both checkers. A name after RUN is a program of section 23, not a row, even where it begins like one: B5a, G1p, K7a, R11a, X01 and H1-accept-… are programs. [READ]: the code or document named was read. [ARGUED]: reasoning that no program has checked. How each page of a source was seen is in 22.2.

**Words.** A **face** of a constructor is a pair `ξ_h ↦ m_h`: its **equation** and its **term**. A **sort** is one family of a declaration, as in `signatures.md`. (The thesis's "sort" is any judgment `J : □`: `theory.md`, section 0, "form".) "R1" to "R6" without a file's name are `theory.md`'s rows. `signatures.md`'s restrictions are written "sig-R1" to "sig-R6".

**Letters.** A table to look things up in. Pass over it at a first reading: each section says what its letters are.

| letter | stands for |
|---|---|
| k; n | the number of an entry of a telescope, or of a field of a constructor (the fields are a telescope); the length of a telescope |
| σ, τ | sorts of a declaration |
| j; c, c′ | the number of a constructor in its declaration; a constructor, and an earlier one |
| h, g | the numbers of a constructor's faces, or of a composite's tubes |
| `ī`, `r̄`, `∣ī∣` | a constructor's dimension parameters; dimensions put for them; how many there are |
| z, w | the bound variable of a line (of types, of parameters, of indices) |
| y | the bound variable of a tube |
| v, `v̄` | variables over infinitary domains |
| `r ⇝ s`; `r′ ⇝ s′` | the direction of the operation that a row is about; the direction of a composite or a formal coercion that it meets |
| t, `t̄`; b, `b̄` | an element, a tuple of elements (`t_k` its k-th entry); in `⟨φ ↦ y. t⟩(b)`, t is the tube and b the cap; in a list of tubes, `t₁`, `t₂`, … are the tubes |
| d, `d̄` | cap and tube packed into one partial element (20.1) |
| `p̄`; x, `x̄`, `xᴰ`; `ā` | parameters; the variables of a telescope, a constructor's fields above all, and the hypothesis for a recursive one; the arguments given, in a boundary term, to an earlier constructor or to a recursive field |
| `f_k`, `t.f̄` | a field of a constructor or of a record; the tuple of a record's projections |
| i, i′ | two of the dimensions `ī` |
| `ē`; `ē′`; `δ̄` | THE target indices of the constructor at hand; the indices of a recursive field; any other tuple of indices |
| m, m′, `m_h` | boundary terms |
| `q_c`, `q̄` | a method, all the methods. (`eliminators.md` writes `m_c`) |
| `P_τ`; `C_τ`, `R_c`; `R{ū}` | a motive; a family and a case (19.4); a declared record's former (`theory.md`'s letter) |
| μ | a mark: `hcom` or `com` |
| ū, `ℓ̄`; ℓ, κ, ν, `ℓ_k` | level parameters (as in `theory.md`), levels put for them; a declaration's universe level, the motives' level, the level of an external field, of a telescope's entry |
| ξ; φ, ψ | the equation of a face; other cofibrations |
| Θ; `Γ_P`, `Δ_σ`, Φ, Ψ, Ψ′ | a telescope; the parameters, a sort's indices, a constructor's fields, a recursive field's infinitary domains, what is left of those after some arguments |
| Σ, 𝒟, 𝒞 | the table before the declaration; a declaration; a constructor's data |

Sections 15 and 16 keep the letters of Angiuli's App. B, which differ: there `r ⇝ r′` is the operation at a composite, and `s ⇝ s′` the composite's own direction. Each file's letters hold within that file.

**Several tubes.** `hcom^{r⇝s}_A⟨φ₁ ↦ y. t₁ ∣ φ₂ ↦ y. t₂ ∣ …⟩(b)`, with any number of tubes, possibly none, abbreviates H1's one cofibration and one partial element: `φ = φ₁ ∨ φ₂ ∨ …` (⊥ when there is no tube), and the tube is the split `[φ₁ ↦ t₁ ∣ φ₂ ↦ t₂ ∣ …]`. It presupposes that the tubes agree where two of their cofibrations hold. The same for `com`. B5 and G8 use it.

## 14. Telescopes

Data declarations, records and the Kan operations at both speak of lists of types, each over the earlier ones. This section fixes the notation once. Nothing in it is a new constant: every row is an abbreviation over sections 5 to 8.

| # | notion | definition |
|---|---|---|
| M1 | **telescope of types** | `Γ ⊢ Θ tele`, for `Θ = (x₁ : A₁ @ ℓ₁) … (xₙ : Aₙ @ ℓₙ)` with n ≥ 0, means `Γ, x₁ : tm(A₁), …, x_{k−1} : tm(A_{k−1}) ⊢ A_k : tp_{ℓ_k}` for each k. Every entry is a TYPE: no entry is one of the forms J2 to J7, and none is 𝕀, 𝔽 or `[φ]`. `Θ ≤ ℓ` means `ℓ_k ≤ ℓ` for each k (section 5's ≤). The raw telescope drops the `@ ℓ_k` (R6) |
| M2 | **tuple** | `Γ ⊢ t̄ : Θ` means `Γ ⊢ t_k : tm(A_k[t̄_{<k}/x̄_{<k}])` for each k. `t̄ = t̄′ : Θ` is componentwise. `Γ, x̄ : Θ` is Γ extended by the n variables. `{φ}Θ` and `(z : 𝕀) ⇒ Θ` are read componentwise too: a partial tuple, a line of tuples |
| M3 | **iterated Π and product** | for `Γ, x̄ : Θ ⊢ B : tp_ℓ`: `Π*(Θ; B) := Π(A₁, x₁ ↦ Π(A₂, x₂ ↦ … B))`, a type at `ℓ₁ ⊔ … ⊔ ℓₙ ⊔ ℓ` (P1). `Π*(·; B) = B`. `lam*(x̄ ↦ t)` is the iterated `lam`. `f t̄` is the iterated `app(f)(t)`. For a form J, `(x̄ : Θ) ⇒ J` is J2 iterated, with the framework's own abstraction and application |
| M4 | **coercion of a tuple**, `mcoe` | for `Γ, z : 𝕀 ⊢ Θ tele`, `r, s : 𝕀` and `t̄ : Θ[r/z]`, the tuple `mcoe^{r⇝s}_{z.Θ}(t̄) : Θ[s/z]` is defined entry by entry: `mcoe^{r⇝s}_{z.Θ}(t̄)_k := coe^{r⇝s}_{w. A_k[w/z][mcoe^{r⇝w}_{z.Θ}(t̄)_{<k}/x̄_{<k}]}(t_k)`. Each entry goes along its own type, taken at the line and at the FILLERS of the earlier entries. By H5, `mcoe^{r⇝r}(t̄) = t̄`. The levels `ℓ_k` cannot mention z: a level is in no context (section 5) |
| M5 | **composition of a tuple**, `fill` | Given: `Γ ⊢ Θ tele`; marks `μ̄ ∈ {hcom, com}ⁿ`, where `μ_k = hcom` is allowed only if `Γ ⊢ A_k : tp_{ℓ_k}` holds without the earlier variables; `r, s : 𝕀`; `φ : 𝔽`; `b̄ : Θ`; and `t̄ : (y : 𝕀) ⇒ {φ}Θ` with `t̄(r)(*) = b̄` under φ. The tuple `fill^{r⇝s}_{Θ;μ̄}(φ; t̄; b̄) : Θ` is defined entry by entry. (`t̄` is the function of y, not an open term.) Where `μ_k = hcom`: `fill^{r⇝s}_k := hcom^{r⇝s}_{A_k}⟨φ ↦ y. t_k(y)(*)⟩(b_k)`. Where `μ_k = com`: `fill^{r⇝s}_k := com^{r⇝s}_{w. A_k[fill^{r⇝w}_{<k}/x̄_{<k}]}⟨φ ↦ y. t_k(y)(*)⟩(b_k)`, with `com` as H3 defines it. It is well formed because, under φ, the earlier fillers at w are the earlier tubes at w (H5) |
| M6 | **the two Kan equations at records** (P3's) | `coe^{r⇝s}_{z.Rec(Θ)}(t) = rec(mcoe^{r⇝s}_{z.Θ}(t.f̄))` and `hcom^{r⇝s}_{Rec(Θ)}⟨φ ↦ y.t⟩(b) = rec(fill^{r⇝s}_{Θ;(hcom,com,…,com)}(φ; (y ↦ [φ] ↦ t.f̄); b.f̄))`, where `t.f̄` is the tuple of t's projections. The marks go by position alone: the first field by `hcom`, every later one by `com`, whatever its type says. The same at a declared record (Δ4a). With n = 0 both right sides are `rec()` [RUN: M6-accept-records, M6-accept-declared-record] |

## 17. Data: the declaration

This section says when a data declaration is admitted (table Δ3), in the terms of sections 2 to 8. The thesis has no schema. Its booleans come with Martin-Löf type theory (Fig. 1.1, p. 46, by "include ML_base", (6.4∗1), p. 139), and (6.4∗5), pp. 139-140, adds the equations for their `coe` and `hcom`. It then adds "a single higher inductive type, the circle" ((6.4∗6), p. 140) (D12). What follows is Cavallo–Harper's schema (CH Def. 3.1 and 3.2, pp. 8-9; Fig. 2, p. 10) in the thesis's style: a declaration is a piece of syntax, and section 18 says which constants and equations it adds to the theory.

### 17.1 Its annotated form

```
𝒟  ::=  data {ū}  Γ_P ▷ ℓ ;   (X_σ : Δ_σ)_σ ;   c₁ : 𝒞₁, c₂ : 𝒞₂, …          at least one sort; any number of constructors, in order
𝒞  ::=  ( Φ ; ī ; σ ; ē ; ξ₁ ↦ m₁, ξ₂ ↦ m₂, … )                             any number of dimensions and of faces
Φ  ::=  f₁, f₂, …                                                           any number of fields
f  ::=  ext (x : A @ ν)^μ    ∣    rec (x : (v̄ : Ψ) → X_τ ē′)^μ               μ ∈ {hcom, com}
```

| part | what it is |
|---|---|
| `ū` | the level parameters (T5, D6) |
| `Γ_P` | the **parameters**, a telescope of types. They are the same throughout the declaration |
| `ℓ` | the **universe level**, one level expression over ū for all the sorts |
| `X_σ : Δ_σ` | a **sort** with its **index telescope** |
| `c : 𝒞` | a **constructor**: its fields Φ, its dimension parameters `ī`, the sort σ it constructs, its **target indices** `ē`, and its faces |
| `ext (x : A @ ν)` | an **external field**: a field of a type A, at level ν, that was there before the declaration |
| `rec (x : (v̄ : Ψ) → X_τ ē′)` | a **recursive field**: a family of elements of the sort τ at the indices `ē′`, over the telescope Ψ of **infinitary domains** (empty for an ordinary recursive field) |
| `μ` | the field's **mark**: how `hcom` composes it under the constructor (G1). It matters only in a plain declaration |
| `ξ_h ↦ m_h` | a **face**: its equation, between dimensions, and its term, a **boundary term** (17.3) |

- A constructor with no dimension parameter is a **point constructor**. One with at least one is a **path constructor**, whether or not it has faces.
- `ext(Φ)` is the telescope of Φ's external fields, in order.
- `X_σ` and `c` are new constants. What tells two declarations apart is their place in the table, not a name. The rules on names (`signatures.md`, "Names") are about text and are no part of the theory.
- **What the raw declaration keeps.** The kernel is handed this structure (`DataSig` in `data.rs`) without the levels `@ ν` of the entries and without the marks. R13 says how both are recovered.

### 17.2 When it is admitted

Σ is the table before the declaration. `⊢_Σ` is a judgment over Σ alone: none of the declaration's own constants exists there. All judgments take ū as symbols (section 5, "Levels"). `Σ₀ ⊆ Σ₁ ⊆ Σ₂ ⊆ … ⊆ Σ + 𝒟` are the stages of 18.1.

| # | part | condition | `signatures.md` |
|---|---|---|---|
| S1 | parameters | `· ⊢_Σ Γ_P tele`. Their levels are not bounded by ℓ | sig-R3 |
| S2 | sorts | `p̄ : Γ_P ⊢_Σ Δ_σ tele` and `Δ_σ ≤ ℓ`, for each σ | sig-R6 |
| S3 | external field `f_k` | `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ A : tp_ν` and `ν ≤ ℓ` | sig-R1, sig-R6 |
| S4 | recursive field `f_k` | `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ Ψ tele`, `Ψ ≤ ℓ`, and `p̄ : Γ_P, ext(f_{<k}), v̄ : Ψ ⊢_Σ ē′ : Δ_τ` | sig-R1, sig-R6 |
| S5 | target | `p̄ : Γ_P, ext(Φ) ⊢_Σ ē : Δ_σ` | sig-R1 |
| S6 | faces: their equations | each `ξ_h` is ONE equation `i = 0`, `i = 1` or `i = i′`, with i and i′ two different dimensions of `ī`. No equation is given twice, in either orientation. A point constructor has no face | sig-R4 |
| S7 | faces: the grammar | each `m_h` is a boundary term of the constructor (17.3) | sig-R2 |
| S8 | faces: typed | for the j-th constructor: `p̄ : Γ_P, x̄ : ⟦Φ⟧, ī : 𝕀, [ξ_h] ⊢_j m_h ∷ σ @ ē`, the judgment of 17.4, which types `m_h` node by node. It gives `m_h : tm_ℓ(X_σ p̄ ē)` over `Σ_{j−1}` | sig-R4 |
| S9 | faces: they agree | `p̄ : Γ_P, x̄ : ⟦Φ⟧, ī : 𝕀, [ξ_h ∧ ξ_g] ⊢_{Σ_{j−1}} m_h = m_g : tm_ℓ(X_σ p̄ ē)`, for each h and g | sig-R4 |
| S10 | marks | `μ_k = hcom` only if the type of field k in `⟦Φ⟧` is a type over `p̄ : Γ_P` alone | `kan-data.md` |

- **`⟦Φ⟧`, the fields as a telescope** over `p̄ : Γ_P` in Σ₀. An external field gives `(x : A @ ν)`. A recursive field gives `(x : Π*(Ψ; X_τ p̄ ē′) @ ℓ)`. Its level is ℓ because `Ψ ≤ ℓ` (M3).
- **Strict positivity is S3, S4 and S5.** They are judged over Σ, and in a context without the recursive fields. So a sort can stand only at the end of a recursive field's type. There is no positivity check, because there is nothing to check (`signatures.md`, "Why strict positivity cannot be violated").
- **Every parameter, index, field and infinitary domain is a type** (M1). So `(f : 𝕀 → A)` is no field, and 𝕀 is no infinitary domain [RUN: S1-reject-param-line, S3-reject-field-line].
- **A recursive field and a target name their sort bare:** at the declaration's own ū and `p̄`. That is why neither is written in 𝒞.
- **Dimensions come last,** after all fields. No field's type, no index term and no infinitary domain can mention one. A boundary term can.
- **Not imposed:** CH's condition that the list of faces be "either empty or valid" (Def. 3.2 B(d), p. 8) (D15).
- **Not expressible:** sorts indexed over sorts or constructors of the same declaration, a sort under another type former (`List (X ē)`), a recursive field of path type, induction-recursion (sig-R5).
- **S8 and S9 over `Σ_{j−1}`.** That stage has the formers, `fcoe`, and the earlier constructors with their boundaries, and none of the declaration's Kan equations (18.1). The kernel types the faces with the WHOLE declaration in view. That judges the same. By S7 a face mentions no later constructor and no eliminator, so evaluation never meets one [ARGUED; READ: `data.rs`, the grammar of faces and their typing]. Nor does it meet the left side of a G row: G1 speaks of plain declarations, and one with a face is not plain; G2 states no equation; G3 to G8 have `coe` or `tcoe` at the head of their left sides, the grammar admits neither, and no rule that fires on a boundary term makes one [ARGUED]. What does fire: N4 of the earlier constructors, N5's end, H5, β and η at Π, the framework's rules under the hypotheses (C4; L2 on B5's tubes, which are a split), and Σ's own equations on the external terms [RUN: seven faces that would agree only by a G row, or by a rule that `fcoe` does not have, are refused by both checkers].
- **S11, the self-check.** The kernel also types everything that sections 18 and 19 derive from the declaration, and compares the two sides of E1 and E2, before it admits the declaration (`eliminators.md`, "the installation self-check"). **Only a build of the old kernel with debug assertions does**; the main kernel does in every build. A build without them admits on S1 to S10, and takes what sections 18 and 19 derive as its own code made it. A failure is reported as a fault of the kernel (`Internal`), not of the declaration. If K7 holds, what is derived is always well formed IN THE THEORY. Earlier the self-check could still fail, on raw text: one family of cases is known, a composition inside an index term of a face's composition. It is set out below this list. Now no case is known.
- **Refusals at admission that have no S row** are about raw text: names, holes and metavariables, the bound on written levels, resource limits, the grammar of raw terms (`raw-terms.md`).

**The case where S11 would earlier refuse what S1 to S10 admit**.

```
data Two : Type 0 where
  a : Two
  b : Two
data D : (x : Two) → Type 0 where
  p : D a
  m : (k : 𝕀) → (i : 𝕀) → D a
        [i = 0 ↦ hcom 0 1 (D (hcom 0 1 Two [k = 1 ↦ _. a] a)) [k = 0 ↦ _. p] p]
```

The face's term is a composite (B5) at the index `hcom 0 1 Two [k = 1 ↦ _. a] a`, which equals `a` (G1). S1 to S10 hold. The derived type of m's method reads that composite in the motive (19.2, B5), by a `com` whose line mentions the index term. `com` is no raw term (H3): lowered to `hcom` and `coe`, its line is written again under each tube. So the index term is copied, as raw text, under the tube's `k = 0`. There the index's own tube, on `k = 1`, stands in a dead position, where raw text had to be `[]` (D22 as it stood). So the derived raw type did not check, and both checkers refused D as `Internal`. With the index `a`, or with the inner tube on `k = 0`, both accepted [RUN: `s11/`]. Now nothing is typed in a dead position (R3, "No visit"), the copy is a raw term like its original, and D is admitted as it stands [RUN on a scratch build of the kernel, which had the walk's classes and not 17.3's lengths: this text, and 1,643 generated declarations of the family].

**Two properties of a declaration** decide which Kan equations it gets (section 20). Both are read off 𝒟 as a whole, never off one sort or one type.

| property | means |
|---|---|
| **plain** | no constructor has a dimension parameter, and every `Δ_σ` is empty |
| **closed** | `Γ_P` is empty, and every `Δ_σ` is empty. (Level parameters do not count. Path constructors do not count) |

### 17.3 Boundary terms

A boundary term of the j-th constructor is an annotated term like any other. The grammar cuts out those on which the eliminator's methods can be stated (19.2). Its variables are `p̄`, the fields `x̄`, the dimensions `ī`, and whatever B4 to B6 bind on the way.

An **external term** is a term over Σ that mentions no recursive field. It may mention the parameters, the external fields, the variables bound by B4, and the dimensions in scope. It is a TERM: on raw text, of `raw-terms.md`'s class t, so no dimension, no cofibration and not `*`, though it stands as the argument of an application, where the walk alone would take those. This grammar holds it to that (`InvalidSignature`; earlier, S8's typing did). So `f 0`, with f a field of one domain, is no boundary term.

| # | boundary term | where | conditions of shape |
|---|---|---|---|
| B1 | `x ā` | x a recursive field | `ā` external terms, possibly none, and no more than x has infinitary domains |
| B2 | `c′(p̄; ā)` | c′ an earlier point constructor | at the declaration's own ū and `p̄`. At an external field of c′ an external term; at a recursive field a boundary term |
| B3 | `c′(p̄)(ā)(r̄)` | c′ an earlier path constructor | the same, fully applied. Each of `r̄` is 0, 1 or a dimension in scope: a variable of the class dimension. This grammar tests that (`InvalidSignature`), since the walk would take any argument there |
| B4 | `lam(v ↦ m)` | at a length above 0 (below) | m a boundary term. On raw text it is `λx. m` alone: `λ𝕀`, `λ𝔽`, `λ[φ].` and `⟨i⟩` begin no boundary term |
| B5 | `hcom^{r′⇝s′}_{X_τ p̄ δ̄}⟨ψ₁ ↦ y. m′₁ ∣ ψ₂ ↦ y. m′₂ ∣ …⟩(m)`, with any number of tubes, possibly none | at a sort of the declaration, at its own `p̄` | m and each `m′` boundary terms, each tube with its own; `δ̄` external, and as many as `Δ_τ` is long; r′ and s′ are 0, 1 or dimensions in scope; each ψ is built from ⊤, ∧, ∨ and equations between such (on raw text the walk tests that, as `IllSorted`: a face's context has no cofibration variable; this grammar adds, and tests first, that ψ is external in what it mentions, so no recursive field and no sort, constructor or eliminator of the declaration, and that it holds no proposition symbol: `InvalidSignature`). (`⊥` is the equation `0 = 1`, by C8, so it may be written too: both checkers took `j = 0 ∨ ⊥` [RUN]. Alone it is a tube that cannot hold: the bullet of that name under this table) |
| B6 | `fcoe^{r′⇝s′}_{z. X_τ p̄ δ̄(z)}(m)` | at a sort with `Δ_τ` not empty | m a boundary term; `δ̄` external, and as many as `Δ_τ` is long; r′ and s′ as in B5 |

- **Each boundary term is read at a length** (that arities are counted is ruled, that they are counted in this form is ours): the number of arguments that it still takes, which is the length of its position's telescope Ψ′ in 17.4. All of it is counted on the text, and nothing is computed.
  - A face's term, B5's m and each m′, and B6's m are read at 0.
  - In B2 and B3 the argument at a recursive field with n infinitary domains is read at n.
  - B4 at n + 1 has its m at n. At 0 there is no B4.
  - B1 at n is a field with `n + |ā|` infinitary domains.
  - B2, B3, B5 and B6 stand at 0 only.

  So `f` alone, with f a field of one domain, is a boundary term at 1 (`node f`) and none at 0. In a dead tube nothing is typed, so the counts are the grammar's own.
- Nothing else is a boundary term: no eliminator, no `coe`, no defined function applied to an element of a sort, no later constructor and not the constructor itself [RUN: B-reject-coe-in-face, B-reject-elim-in-face, B-reject-later-constructor, B-reject-itself].
- **B5's tubes are a list, not a split.** In an annotated term the several tubes ARE one split (H1; "Several tubes" above). The grammar looks through that one split and asks each component to be a boundary term. A tube on a ψ with several disjuncts counts as one tube for each disjunct, all with the one raw body (R3): the grammar and 19.2 look through that split too [RUN: B-accept-tube-faces-or-and]. A split anywhere else is no boundary term, and a split WRITTEN as one tube's body is refused [RUN: B5e three tubes and B5d none accepted, B5f refused]. CH's globular torus (`accept/hits/GlobularTorus`) has two tubes with different bodies.
- **A tube that cannot hold** under the face's own equation and the enclosing tubes may be written. Its body is a boundary term at 0 and a raw term, like any tube's, and S8 types nothing in it (R3, "No visit"). 19.2 reads it like any tube, and writes what it reads under that tube's own ψ, so what is dead stays dead. In the theory such a tube is no tube. (Without "No visit" it could not be written: its raw text would have to be `[]`, and `[]` is no boundary term [RUN: B5a, B5b, B5c refused].)
- **Narrower than CH's grammar in one place.** CH Def. 3.1, p. 8, has application `app(m, M)` of any boundary term m to an ordinary term M. AnTT has it only with a field variable at the head (B1): `(the (S → Q) (λv. f v)) s` is refused [RUN: `fixtures/reject/theory/B1OnlyAFieldVariableIsApplied`]. Nothing is lost: CH's Fig. 2, p. 10, has the rule →-β, and the reduct is in the grammar.
- A declaration that has a face has a path constructor, so it is not plain, and `hcom` at its sorts is never computed away (G2). That is what makes B5's reading in the motive (19.2) agree with what the term is.

### 17.4 Boundary terms, typed

S8 types a face's term ALONG the grammar, node by node. CH too give boundary terms a judgment of their own (Fig. 2, p. 10, "Boundary term typing rules") [IMAGE, two readers]. Theirs is binary, `M ≡ M′ : B`, with rules of computation of its own; this table is its unary half, and the last bullet but one below says what that leaves owed. One typing at the root would not do. That `mᴰ` has its type (19.2, K7) needs a fit at every node: `q_{c′} ā⁺` lands in the motive at c′'s OWN target indices, so those must equal the indices asked at that place. From a typing at the root that would follow only by inverting an equation of forms, `tm(X_τ′ p̄ ē_{c′}) = tm(X_τ p̄ δ̄)`, to `τ′ = τ` and `ē_{c′} = δ̄`. The theory does not assert that (J8; K0's (I) and K9 are not proved).

**Contexts.** Ξ is the face's context, `p̄ : Γ_P, x̄ : ⟦Φ⟧, ī : 𝕀, [ξ_h]`, with what B4 and B5 bind on the way: `v : A`, and `y : 𝕀, [ψ]`. **`Ξᵉ` is Ξ without the recursive fields.** It is a context over Σ, and external terms are judged there.

**Positions.** A position over Ξ is `(v̄ : Ψ′) ▷ τ @ δ̄`: a telescope with `Ξᵉ ⊢_Σ Ψ′ tele` and `Ψ′ ≤ ℓ`, a sort τ of 𝒟, and `Ξᵉ, v̄ : Ψ′ ⊢_Σ δ̄ : Δ_τ[p̄]`. It stands for the type `Π*(v̄ : Ψ′; X_τ p̄ δ̄)`. With Ψ′ empty it is written `τ @ δ̄`.

**The judgment** `Ξ ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄`: m is a boundary term of the j-th constructor at that position. Two telescopes are equal, `Ψ = Ψ′ tele`, when they have one length and the same levels, and their entries are equal types, each over the earlier ones. (`∷`, `▷` and `@` are used so in this subsection only. `w̄` here names the variables of a field's own domains, to keep them apart from the position's `v̄`. `ē_{c′}` is the target of c′.)

| # | m | the position | premises |
|---|---|---|---|
| BT1 | `x ā`, with `rec (x : (w̄ : Ψ) → X_τ ē′)` a field of Φ and `ā` of length k, at most that of Ψ | `(v̄ : Ψ′) ▷ τ @ δ̄`, at the field's own sort | `Ξᵉ ⊢_Σ ā : Ψ_{≤k}`; `Ξᵉ ⊢_Σ Ψ_{>k}[ā] = Ψ′ tele`; `Ξᵉ, v̄ : Ψ′ ⊢_Σ ē′[ā, v̄] = δ̄ : Δ_τ[p̄]` |
| BT2 | `c′(p̄; ā)`, with c′ an earlier point constructor `(Φ′; ; τ; ē_{c′}; )` | `τ @ δ̄`, at the sort c′ constructs | at an external field `(x′ : A′)` of Φ′: `Ξᵉ ⊢_Σ a : tm(A′[p̄, āᵉ])`. At a recursive field `(x′ : (w̄ : Ψ″) → X_τ″ ē″)`: `Ξ ⊢_j a ∷ (w̄ : Ψ″[p̄, āᵉ]) ▷ τ″ @ ē″[p̄, āᵉ, w̄]`. And `Ξᵉ ⊢_Σ ē_{c′}[p̄, āᵉ] = δ̄ : Δ_τ[p̄]` |
| BT3 | `c′(p̄)(ā)(r̄)`, with c′ an earlier path constructor `(Φ′; ī′; τ; ē_{c′}; …)` | as in BT2 | BT2's three. `r̄` has the length of `ī′` |
| BT4 | `lam(v ↦ m)` | `(v : A, v̄ : Ψ′) ▷ τ @ δ̄` | `Ξ, v : A ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄`. The `lam` is P1's at the position's own A and codomain |
| BT5 | `hcom^{r′⇝s′}_{X_τ p̄ δ̄′}⟨ψ_g ↦ y. m′_g⟩(m)` | `τ @ δ̄` | `Ξᵉ ⊢_Σ δ̄′ = δ̄ : Δ_τ[p̄]`; `Ξ ⊢_j m ∷ τ @ δ̄′`; `Ξ, y : 𝕀, [ψ_g] ⊢_j m′_g ∷ τ @ δ̄′` for each g. And H1's two premises, over `Σ_{j−1}`: `m′_g[r′/y] = m` under `[ψ_g]`, and `m′_g = m′_{g′}` under `y : 𝕀, [ψ_g ∧ ψ_{g′}]` |
| BT6 | `fcoe^{r′⇝s′}_{z. X_τ p̄ δ̄′(z)}(m)` | `τ @ δ̄` | `Ξᵉ, z : 𝕀 ⊢_Σ δ̄′(z) : Δ_τ[p̄]`; `Ξ ⊢_j m ∷ τ @ δ̄′(r′)`; `Ξᵉ ⊢_Σ δ̄′(s′) = δ̄ : Δ_τ[p̄]` |

- `āᵉ` is the arguments at c′'s external fields. By S3 to S5 nothing else enters a field's type or a target index, and into a field's type only the earlier ones.
- An equation presupposes its sides, so `δ̄′ = δ̄ : Δ_τ[p̄]` says that `δ̄′` is typed.
- **A position's formation is a presupposition of the judgment, not a premise of a row**. Every position that a derivation from S8's root meets is formed, by induction [ARGUED]. At the root it is the constructor's own target, formed by S5 and weakened to the face's context (J9.w). At BT1 there is nothing to pass on (and Ψ′ and δ̄ are sides of its two equations). At a recursive argument of BT2 and BT3 it is c′'s own field, formed by S4 of the EARLIER constructor and substituted (J9); the bound `Ψ″ ≤ ℓ` is untouched by a substitution of terms. At BT4 it is a part of a formed position. At BT5, δ̄′ is a side of `δ̄′ = δ̄`, and for the tubes it is weakened (J9.w). At BT6, `δ̄′(z)` is typed by the first premise, and `δ̄′(r′)` is its instance (J9). A family of derivations over raw syntax that wants the formation as a premise may add it, as with `φ : 𝔽` (section 6, "Presuppositions").
- **Every premise that is not the judgment itself is about external terms and is judged over Σ, but for H1's two.** Its context keeps the hypotheses `[ξ_h]` and `[ψ]`: an index may fit only where the face's equation holds.
- **The typing at the root follows.** If `Ξ ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄` then `Ξ ⊢_{Σ_{j−1}} m : tm_ℓ(Π*(v̄ : Ψ′; X_τ p̄ δ̄))`, by induction: N2, N3, N5, H1 and P1 type each node at its own indices, and the premises carry it to the position's by congruence and J8's conversion [ARGUED]. The converse is the inversion above, and is not claimed.
- **With it, the fits that K7's clause on `mᴰ` needs are premises** [ARGUED]. At BT2, `q_{c′} ā⁺ : tm(P_τ ē_{c′}[p̄, āᵉ] (c′(p̄; ā)))`, and the last premise carries it to `P_τ δ̄`. BT1, BT3, BT4 and BT6 go the same way.
- **One thing is still owed: ᴰ respects equality.** "If m and m′ are boundary terms at one position and `m = m′` over `Σ_{j−1}`, then `mᴰ = m′ᴰ`." It is needed in two places. At BT5, `com` in the motive is formed only if the dependent tubes meet the dependent cap and one another, and H1's two premises say that of `m′_g` and m, not of `m′_gᴰ` and `mᴰ`. And `Meth_c` is a type only if `m_hᴰ = m_gᴰ` under `ξ_h ∧ ξ_g` (P4: the faces are one split), where S9 gives `m_h = m_g`. No row gives it: the table is unary, and a derivation of `m = m′` may pass through terms outside the grammar.
  - *CH have it* because their judgment is binary: Lemma 6.27, pp. 27-28, concludes an EQUALITY of the two dependent readings, by induction on Fig. 2's rules [IMAGE, two readers].
  - *Each equation that fires on a face has a dependent twin:* N4, the boundary of `Meth_{c′}`'s extension type; H5, `com`'s own ends and faces; N5's end, `coe`'s H5; β and η, themselves; Σ's equations, congruence. So for the equality that the kernel DECIDES the lemma is an induction on the run [ARGUED]. G1 to G8 have no twin in 19.2: with them in the stages, as until E-7, it would have been out of reach.
  - *The kernel decides each instance, with debug assertions alone*. In a build with debug assertions S11 types N7's form for every declaration, with κ a symbol. **So a theorem about declarations that such a build has checked and admitted may take this as a hypothesis beside S1 to S10:** "for each constructor, `Meth_c` is a type over `p̄`, `P̄` and the earlier methods". (One gap even there: a self-check that meets a limit in its own store says nothing, and the declaration is admitted undecided.) **A build without debug assertions decides it for no declaration.** A theorem about what such a build admits may not assume the hypothesis. It has to prove it from S1 to S10, and that is the lemma owed above. So here the check stood in for an unproved lemma of the theory as well as for the kernel's own code.
- **What the kernel does.** It types a face with its ordinary checker (`data.rs`, `check_boundaries`), which goes down the raw term. A point constructor is checked against the sort and indices asked (R9's premise is BT2's last). A field applied, a path constructor, an `hcom` and an `fcoe` are inferred, and the type inferred is compared with the type asked by a conversion that, at two data formers, compares sort, parameters and indices one by one, and at two Π types the domains and then the codomains. So where it accepts it has decided the premises above [READ `data.rs`, `check_con`, `conv.rs`; ARGUED]. It decides them in Ξ with 𝒟 in view, where the table asks them in `Ξᵉ` over Σ. That is the same, because the terms compared mention no recursive field and no constant of 𝒟 (`mentions`, `data.rs`), and the type of an `hcom` or `fcoe` in a face must be the former at the parameter variables, as written. On 32 programs made to part the table from the two checkers, none did [RUN].

## 18. Data: what a declaration adds

### 18.1 The stages

A face of a constructor mentions the sorts and the earlier constructors, so the constants come in stages. Whether 𝒟 is plain, and whether it is closed, is known from the start.

| stage | is |
|---|---|
| `Σ₀` | Σ with N1 and N5 |
| `Σ_j`, for the j-th constructor | `Σ_{j−1}` with that constructor (N2 or N3) and its equations N4 |
| `Σ + 𝒟` | the last `Σ_j` with N6, the eliminators (N7), G1 to G8 and E1 to E5 |

`hcom` and `coe` are there at every stage, at the new sorts as at every type (H4), with H5. What the stages leave to the end is every equation that COMPUTES them at a sort. So a model of stage j − 1, in which S8 and S9 are read for the j-th constructor, owes no Kan equation of the unfinished declaration.

### 18.2 The constants

Every constant is schematic in ū. Its instance at levels `ℓ̄` has `ℓ̄` put for ū throughout (Δ1's rule). **Bold** marks the arguments that the raw form keeps, as in section 8.

| # | constant | its form | arguments |
|---|---|---|---|
| N1 | the **former** of each sort | `X_σ{ū} : tm(Π*(Γ_P; Π*(Δ_σ; Type ℓ)))`. A constant at a TYPE (D16). So `X_σ{ℓ̄} p̄ δ̄` is an element of `tm(Type ℓ)`, that is, of `tp_ℓ` (T4) | **ℓ̄**; then ordinary application (P1) to **p̄**, **δ̄** |
| N2 | a **point constructor** | `c{ū} : (p̄ : Γ_P) ⇒ (x̄ : ⟦Φ⟧) ⇒ tm_ℓ(X_σ p̄ ē)`, written `c(p̄; x̄)`. In a raw term it is always applied to all its fields | ℓ̄, p̄, **x̄** |
| N3 | a **path constructor** | `c{ū} : (p̄ : Γ_P) ⇒ (x̄ : ⟦Φ⟧) ⇒ (ī : 𝕀) ⇒ tm_ℓ(X_σ p̄ ē)`, written `c(p̄)(x̄)(r̄)`. A constant at a FORM (J2 and J3 iterated). It may stand bare or partly applied | **ℓ̄**, **p̄**, **x̄**, **r̄** |
| N4 | its **boundary** | `c(p̄)(x̄)(r̄) = m_h[r̄/ī] : tm_ℓ(X_σ p̄ ē)` wherever `ξ_h[r̄/ī]` is true, for each face h | |
| N5 | **formal coercion between indices**, for each sort with `Δ_σ` not empty | `fcoe_σ{ū} : (p̄ : Γ_P) ⇒ (δ̄ : (z : 𝕀) ⇒ Δ_σ) ⇒ (r s : 𝕀) ⇒ (t : tm_ℓ(X_σ p̄ δ̄(r))) ⇒ {tm_ℓ(X_σ p̄ δ̄(s)) ∣ r = s ↪ t}`, an extent (J6). Written `fcoe^{r⇝s}_{z. X_σ p̄ δ̄(z)}(t)` | all kept: the raw form writes the whole line **z. X_σ{ℓ̄} p̄ δ̄(z)**, and **r**, **s**, **t** |
| N6 | **total-space coercion**, for each sort with `Δ_σ` not empty | `tcoe_σ{ū} : (p̄ : (z : 𝕀) ⇒ Γ_P) ⇒ (r s : 𝕀) ⇒ (δ̄ : Δ_σ[p̄(r)]) ⇒ (t : tm_ℓ(X_σ p̄(r) δ̄)) ⇒ {tm_ℓ(X_σ p̄(s) mcoe^{r⇝s}_{z.Δ_σ[p̄(z)]}(δ̄)) ∣ r = s ↪ t}`, an extent (J6). Written `tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨δ̄⟩(t)` | all kept: the line **z. X_σ{ℓ̄} p̄(z)**, **r**, **s**, **δ̄**, **t** |
| N7 | the **eliminator** of each sort | 19.1. A constant at a TYPE (D16) | **ℓ̄**, **κ**; then ordinary application |

- In N2 and N3 the target indices `ē`, which S5 types over `ext(Φ)`, are read over all of `x̄`.
- `fcoe` and `tcoe` land in extents. As with `coe` (H5), the written forms above mean `out_s` of the constant's result: R11 and R12 add the two to R5's list. So `fcoe^{r⇝r}(t) = t` and `tcoe^{r⇝r}⟨δ̄⟩(t) = t`.
- N6's extent is well formed: where `r = s`, `p̄(s) = p̄(r)` (C4) and `mcoe^{r⇝s}(δ̄) = δ̄` (M4).
- **There is no constant `fhcom`.** "`fhcom`" in `kan-data.md`, `hits.md` and CH is `hcom` (H4) at a sort of a declaration that is not plain, where no equation computes it (G2).
- **The thesis puts a path constructor's boundary in its form:** `loop : ∏_{i:𝕀} {S¹ ∣ ∂i ↪ base}` ((6.4∗6), p. 140), with a silent projection. N3 with N4 has the same content (D21; Δ3).

## 19. Data: the eliminators

### 19.1 Motives, methods, the eliminator's type

Fix `p̄ : Γ_P`. κ is one more level parameter, the motives' level. It is any level: elimination into a larger universe is allowed.

| notion | definition |
|---|---|
| **motive type** of the sort τ | `Mot_τ := Π*(δ̄ : Δ_τ; Π(X_τ p̄ δ̄, x ↦ Type κ))`, a type at `ℓ ⊔ (κ + 1)`. A motive is a variable `P_τ : tm(Mot_τ)`, and `P_τ δ̄ t : tp_κ` |
| **hypothesis type** of a recursive field `x : (v̄ : Ψ) → X_τ ē′` | `Hyp(x) := Π*(v̄ : Ψ; P_τ ē′ (x v̄))`, a type at the ⊔ of Ψ's levels and κ |
| **`Φ⁺`**, fields with hypotheses | `⟦Φ⟧` with `(xᴰ : Hyp(x))` put directly after each recursive field x |
| **method type** of a point constructor | `Meth_c := Π*(x̄⁺ : Φ⁺; P_σ ē c(p̄; x̄))` |
| **method type** of a path constructor | `Meth_c := Π*(x̄⁺ : Φ⁺; Ext^{∣ī∣}_κ(ī ↦ P_σ ē c(p̄)(x̄)(ī); ξ_h ↦ m_hᴰ))`: ONE extension type (P4) over all the dimensions. Its faces have the constructor's own equations, and their terms are the dependent readings of the constructor's (19.2). With no face it is `Ext^{∣ī∣}_κ(…; )`, the type of cubes |
| its level | `Meth_c` is a type at the ⊔ of the levels of `Φ⁺`'s entries and κ (M3) |

`Meth_c` stands over `p̄`, all the motives `P̄`, and the methods `q_{c′}` of the EARLIER constructors, which `m_hᴰ` mentions.

**N7.** `elim_σ{ū, κ} : tm(Π*(Γ_P; Π*(P̄ : Mot; Π*(q̄ : Meth; Π*(δ̄ : Δ_σ; Π(X_σ p̄ δ̄, x ↦ P_σ δ̄ x))))))`. There is one eliminator for each sort. All take the same parameters, ALL the motives in the order of the sorts, and ALL the methods in the order of the constructors, whichever sorts those construct [RUN]. Below, `elim_σ(δ̄; t)` abbreviates `elim_σ{ℓ̄, κ} p̄ P̄ q̄ δ̄ t` for fixed `p̄`, `P̄`, `q̄`.

*Against the thesis.* `ind_{S¹} : ∏_{C:S¹→tp} ∏_{c_b:C(base)} ∏_{c_l:∏_{i:𝕀}{C(loop(i)) ∣ ∂i ↪ c_b}} ∏_{x:S¹} C(x)` ((6.4∗6), p. 140): the motive is a framework family into `tp`, and the method for `loop` a framework line into an extent. In AnTT every one of these products is the type former Π, the motive lands in a universe `Type κ`, and the method is an element of an extension type (D16). 19.4 gives the dictionary.

### 19.2 The dependent reading of a boundary term

`mᴰ` is defined by recursion on 17.3's grammar, over `p̄`, `P̄`, the earlier methods, `x̄⁺`, `ī` and the variables that B4 to B6 bind. If `Ξ ⊢_j m ∷ (v̄ : Ψ′) ▷ τ @ δ̄` (17.4) then `mᴰ : tm(Π*(v̄ : Ψ′; P_τ δ̄ (m v̄)))` (K7). It is CH Def. 6.24, pp. 26-27 (22.2 sets the six clauses beside the six rows).

| # | m | `mᴰ` |
|---|---|---|
| B1 | `x ā` | `xᴰ ā` |
| B2 | `c′(p̄; ā)` | `q_{c′} ā⁺`, where `ā⁺` is `ā` with the dependent reading of each argument at a recursive field put directly after it |
| B3 | `c′(p̄)(ā)(r̄)` | `(q_{c′} ā⁺) @ r̄`, one application (P4's `eapp`, through `out_s`) at all the dimensions |
| B4 | `lam(v ↦ m)` | `lam(v ↦ mᴰ)` |
| B5 | `hcom^{r′⇝s′}_{X_τ p̄ δ̄}⟨ψ_g ↦ y. m′_g⟩(m)` | `com^{r′⇝s′}_{w. P_τ δ̄ (hcom^{r′⇝w}_{X_τ p̄ δ̄}⟨ψ_g ↦ y. m′_g⟩(m))}⟨ψ_g ↦ y. m′_gᴰ⟩(mᴰ)`, tube by tube: `com` in the motive along the composite's own filler |
| B6 | `fcoe^{r′⇝s′}_{z. X_τ p̄ δ̄(z)}(m)` | `coe^{r′⇝s′}_{w. P_τ δ̄(w) (fcoe^{r′⇝w}_{z. X_τ p̄ δ̄(z)}(m))}(mᴰ)`: `coe` in the motive along the coercion's own filler |

*What the kernel writes* [READ] (the kernel's map, at this row). Where the rows substitute, the raw type that it derives for a method binds nothing: at B1 what stands for the field, and its hypothesis, are variables, applied to the arguments; at B2 and at B3 the method is applied to the arguments as they stand (`hits.md`, "External arguments are bound"). (The other spelling binds by a `let` at B1, where the computation rule's right side has a λ for a hypothesis, and at B3, an external argument that is no variable and the dependent reading of a recursive argument that c′'s faces mention.) By Δ2 the two spellings are equal.

### 19.3 The equations

`act(x)` is the hypothesis that the eliminator itself supplies for a recursive field `x : (v̄ : Ψ) → X_τ ē′`: `act(x) := lam*(v̄ ↦ elim_τ(ē′; x v̄))`. `x̄^{act}` is `x̄` with `act(x)` put directly after each recursive field.

| # | equation | holds at | the thesis |
|---|---|---|---|
| E1 | `elim_σ(ē; c(p̄; x̄)) = q_c x̄^{act}` | every point constructor | `ind_{S¹}(C, c_b, c_l, base) = c_b` ((6.4∗6)) |
| E2 | `elim_σ(ē; c(p̄)(x̄)(r̄)) = (q_c x̄^{act}) @ r̄` | every path constructor, at EVERY `r̄` | `ind_{S¹}(C, c_b, c_l, loop(i)) = c_l(i)` ((6.4∗6)) |
| E3 | `elim_σ(δ̄; hcom^{r⇝s}_{X_σ p̄ δ̄}⟨φ ↦ y.t⟩(b)) = com^{r⇝s}_{w. P_σ δ̄ (hcom^{r⇝w}_{X_σ p̄ δ̄}⟨φ ↦ y.t⟩(b))}⟨φ ↦ y. elim_σ(δ̄; t)⟩(elim_σ(δ̄; b))` | every sort of a declaration that is NOT plain | the last equation of (6.4∗6), and of (6.4∗5) for `bool` |
| E4 | `elim_σ(δ̄(s); fcoe^{r⇝s}_{z. X_σ p̄ δ̄(z)}(t)) = coe^{r⇝s}_{w. P_σ δ̄(w) (fcoe^{r⇝w}_{z. X_σ p̄ δ̄(z)}(t))}(elim_σ(δ̄(r); t))` | every sort with `Δ_σ` not empty | none: the thesis has no indexed type |
| E5 | `t = u`, for `t u : tm_ℓ(X_σ p̄)` | every sort of a declaration with no constructor and no index | none. After `sEmpty` of Gilbert, Cockx, Sozeau and Tabareau (POPL 2019, §3.3), where irrelevance is a sort; its results leave the Kan operations out (`../sources.md`) |

- **There is no other equation about an eliminator.** In particular none on `hcom` at a sort of a PLAIN declaration: the second equation of (6.4∗5) is not AnTT's there (D14). And none on `tcoe` or `coe` of a variable.
- **E5** is η for an empty type, for its own elements alone: an element in the context makes no other terms equal. By congruence `elim_σ(t) = elim_σ(u)`, and by η at Π and at records `¬ P` and records of such have any two elements equal. It holds in a model, where the type has no element, and adds no reduction. With an index E4 would compute on one side only. A term that is equal to its copy at a new variable of such a type need not be equal to one without it.
  *Why it can be decided* [ARGUED]. Nothing computes on an element of such a type: E1 and E2 have no constructor, the declaration is plain (no E3, G2 or G6; G1 has nothing to fire on), and G7 wants an index. So `hcom` there is stuck but for H5, `coe` is the identity (G3) or stuck, and every element is neutral. Read all these neutrals as one token: `elim_σ` has it for its head, functions and records reach it by their η, and to have the same normal form is an equivalence. Its premises are typings alone, so substitution keeps each instance.
- **E2 on a face.** Where `ξ_h[r̄]` holds, the left side is `elim_σ(ē; m_h)` by N4, and the right side is `m_hᴰ` at `x̄^{act}` by the boundary of the method's type (P4). So E2 forces `elim_σ(ē; m) = mᴰ[act(x)/xᴰ]` for the term m of each face. That equation is already derivable from E1, E3, E4 and E2 at EARLIER constructors, by induction on m. (At a function type it reads `lam*(v̄ ↦ elim(…; m v̄)) = mᴰ[act]`, by η.) It is CH's property ElimBnd (Def. 6.33, p. 31), which their Lemma 6.35, p. 32, proves in one induction with Lemma 6.34 [ARGUED for AnTT]. So E2 identifies nothing new. The kernel checks it for every declaration at admission (S11; `eliminators.md`, "The rule on a constructor with dimensions is typed as a cube"), with debug assertions alone.
- **E1 at the identity family** `Id` (parameters `A`, `a`; one index; `refl : Id A a a`) is J's exact computation rule on `refl` (D12). CH §7.6, p. 36: "The eliminator satisfies a β-rule for refl up to exact equality." CH's own family has TWO indices, and its `refl` takes a field. AnTT's built-in module `Prim` declares the based variant.

### 19.4 The saturated form, and the dictionary to it

CH have eliminators as SATURATED formers that bind their motives and cases, and the thesis's `ind` is a constant at a framework product. AnTT has a constant at a type, applied by Π's application (D16). This section defines the saturated form in AnTT's theory, so that the dictionary is written once. It adds no constant and no equation.

Fix `p̄ : Γ_P` and levels `ℓ̄`, κ.

| notion | definition |
|---|---|
| **family** for the sort τ | `C_τ : (δ̄ : Δ_τ) ⇒ (x : tm_ℓ(X_τ p̄ δ̄)) ⇒ tp_κ`, an element of a framework product |
| **case** for a point constructor | `R_c : (x̄⁺ : Φ⁺) ⇒ tm_κ(C_σ(ē)(c(p̄; x̄)))` |
| **case** for a path constructor | `R_c : (x̄⁺ : Φ⁺) ⇒ (ī : 𝕀) ⇒ {tm_κ(C_σ(ē)(c(p̄)(x̄)(ī))) ∣ ξ_h ↪ m_hᴰ}`, the extent over all the faces together (one partial element, the split `[ξ_h ↦ m_hᴰ]` under their join, as P4's u; 15.0) |
| in `Φ⁺`, `Hyp` and `mᴰ` | read `C_τ(δ̄)(t)` for `P_τ δ̄ t`; `R_{c′}(ā⁺)` for `q_{c′} ā⁺`; and `out_s(R_{c′}(ā⁺)(r̄))` for `(q_{c′} ā⁺) @ r̄` |
| **`Elim_σ(C̄; R̄; δ̄; t)`** | `:= elim_σ{ℓ̄, κ} p̄ P̄° q̄° δ̄ t`, with `P°_τ := lam*(δ̄, x ↦ C_τ(δ̄)(x))`; `q°_c := lam*(x̄⁺ ↦ R_c(x̄⁺))` at a point constructor; `q°_c := lam*(x̄⁺ ↦ elam(ī ↦ R_c(x̄⁺)(ī)))` at a path constructor |

- `P°_τ : tm(Mot_τ)`, because `tp_κ = tm(Type κ)` (T4). `q°_c : tm(Meth_c)` at `P̄°` and the earlier `q̄°`, by β at Π and at `Ext`.
- **From saturated to constant:** the definition above.
- **From constant to saturated:** `elim_σ{ℓ̄, κ} p̄ P̄ q̄ δ̄ t = Elim_σ(C̄; R̄; δ̄; t)` with `C_τ := δ̄, x ↦ P_τ δ̄ x`; `R_c := x̄⁺ ↦ q_c x̄⁺` at a point constructor; `R_c := x̄⁺, ī ↦ eapp(q_c x̄⁺)(ī)` at a path constructor. By η at Π (P1) and at `Ext` (P4).
- **E1 to E4, saturated.** Put `P̄°`, `q̄°` in 19.3 and β-reduce: `Elim_σ(…; ē; c(p̄; x̄)) = R_c(x̄^{act})`; `Elim_σ(…; ē; c(p̄)(x̄)(r̄)) = out_s(R_c(x̄^{act})(r̄))`; E3 and E4 with `C_σ(δ̄)(−)` for `P_σ δ̄ −`. At the circle these are the thesis's equations (22.1), up to three things: the level κ (D5), cap and tube apart (D20), and the written `out_s` (D21).
- **A head applied to fewer arguments** (`elim_σ{ℓ̄, κ} p̄ P̄`, say, or a bare `X_σ{ℓ̄}`) is an element of a Π type like any other. Its image in a theory that has saturated formers only is the η-expansion: `lam*` over the missing arguments of the saturated form. The two are equal here by η (P1).
- The same for a former: the saturated `X_σ{ℓ̄}(p̄; δ̄) : tp_ℓ` is `X_σ{ℓ̄} p̄ δ̄`.

## 20. Data: the Kan operations

`coe` and `hcom` are H4's constants. This section gives their equations at `X_σ{ℓ̄} p̄ δ̄`. All results are taken through `out_s` (H5), so the boundary equations of H5 hold at data types as everywhere: `coe^{r⇝r}(t) = t`, `hcom^{r⇝r}⟨…⟩(b) = b`, and `hcom` equals its tube where the tube's cofibration holds.

**Abbreviation (G5).** At a sort whose `Δ_σ` is EMPTY there are no constants `fcoe_σ` and `tcoe_σ`. In the rows below, at such a sort, `fcoe^{…}_{…}(t)` stands for `t`, and `tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨⟩(t)` stands for `coe^{r⇝s}_{z. X_σ p̄(z)}(t)`. So one set of rows serves indexed and unindexed sorts. (The kernel refuses the two raw forms at such a sort. CH's Fig. 2, p. 10, has the first as a rule, fcoe-∅.)

| # | equation | holds at |
|---|---|---|
| G1 | `hcom^{r⇝s}_{X_σ p̄}⟨φ ↦ y. c(p̄; t̄(y)(*))⟩(c(p̄; b̄)) = c(p̄; fill^{r⇝s}_{⟦Φ⟧[p̄]; μ̄}(φ; t̄; b̄))`, for `b̄ : ⟦Φ⟧[p̄]` and `t̄ : (y : 𝕀) ⇒ {φ}⟦Φ⟧[p̄]` with `t̄(r)(*) = b̄` under φ (M5) | every constructor of a PLAIN declaration |
| G2 | no equation for `hcom` but H5's | every sort of a declaration that is not plain |
| G3 | `coe^{r⇝s}_{z. X_σ{ℓ̄}}(t) = t` | every sort of a CLOSED declaration |
| G4 | `coe^{r⇝s}_{z. X_σ p̄(z) δ̄(z)}(t) = fcoe^{r⇝s}_{z. X_σ p̄(s) mcoe^{z⇝s}_{w.Δ_σ[p̄(w)]}(δ̄(z))}(tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨δ̄(r)⟩(t))` | every sort of a declaration that is not closed |
| G6 | `tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨δ̄⟩(hcom^{r′⇝s′}_{X_σ p̄(r) δ̄}⟨ψ ↦ y.t⟩(b)) = hcom^{r′⇝s′}_{X_σ p̄(s) mcoe^{r⇝s}(δ̄)}⟨ψ ↦ y. tcoe^{r⇝s}⟨δ̄⟩(t)⟩(tcoe^{r⇝s}⟨δ̄⟩(b))` | every sort of a declaration that is neither plain nor closed |
| G7 | `tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨δ̄(s′)⟩(fcoe^{r′⇝s′}_{w. X_σ p̄(r) δ̄(w)}(t)) = fcoe^{r′⇝s′}_{w. X_σ p̄(s) mcoe^{r⇝s}(δ̄(w))}(tcoe^{r⇝s}⟨δ̄(r′)⟩(t))` | every sort with `Δ_σ` not empty |
| G8 | `tcoe^{r⇝s}_{z. X_σ p̄(z)}⟨ē[p̄(r), x̄]⟩(c(p̄(r))(x̄)(r̄)) = hcom^{s⇝r}_{L(r)}⟨ξ_h[r̄] ↦ y. fcoe^{y⇝r}_{z.L(z)}(tcoe^{y⇝s}_{z. X_σ p̄(z)}⟨ē[p̄(y), x̄^y]⟩(m_h[p̄(y), x̄^y, r̄]))⟩(fcoe^{s⇝r}_{z.L(z)}(c(p̄(s))(x̄^s)(r̄)))`, one tube for each face h. **With no face the `hcom` is not there:** the right side is `fcoe^{s⇝r}_{z.L(z)}(c(p̄(s))(x̄^s)(r̄))` | every constructor, point or path, of a declaration that is not closed |

In G6 to G8 `mcoe^{r⇝s}` is `mcoe^{r⇝s}_{z.Δ_σ[p̄(z)]}`, and a `tcoe` written without its line has the line of the left side. In G8:
- `x̄^w := mcoe^{r⇝w}_{z.⟦Φ⟧[p̄(z)]}(x̄)`: the fields, coerced from r to w along their declared types (M4). So `x̄^r = x̄`;
- `L(z) := X_σ p̄(s) mcoe^{z⇝s}_{w.Δ_σ[p̄(w)]}(ē[p̄(z), x̄^z])`: the constructor's target index at stage z, carried the rest of the way to s. So `L(s)` is the type of the rebuilt constructor, and `L(r)` is the type that N6 asks of the result;
- for a point constructor read `c(p̄; x̄)` for `c(p̄)(x̄)(r̄)`.

**How the rows read in the common cases.**
- *A plain declaration with parameters* (`List A`). G4 says nothing (both sides are the `coe`, by G5). G8 is `coe^{r⇝s}_{z. X p̄(z)}(c(p̄(r); x̄)) = c(p̄(s); x̄^s)`: coerce the fields, rebuild the constructor.
- *A higher inductive type with parameters and no indices* (a suspension, a pushout, a truncation). G8 is `coe(c(p̄(r))(x̄)(r̄)) = hcom^{s⇝r}_{X p̄(s)}⟨ξ_h[r̄] ↦ y. coe^{y⇝s}(m_h[p̄(y), x̄^y, r̄])⟩(c(p̄(s))(x̄^s)(r̄))`: the rebuilt constructor, corrected by a backward composite whose tubes are the original faces' terms coerced on. G6 is: `coe` goes through `hcom` componentwise.
- *An indexed family* (`Vec`, `Id`). `coe` of a point constructor is two formal coercions around the rebuilt constructor, `fcoe^{r⇝s}(fcoe^{s⇝r}(c(…)))`. They do not cancel: their lines differ.

**What is NOT an equation.** These absences are part of the theory. Section 23 lists seventeen that were run.
- `fcoe` along a line of indices that is constant is not its argument (`kan-data.md`, "Why `fcoe` along a judgmentally constant index line cannot reduce"). Two `fcoe` do not compose, and `fcoe` there and back is not the identity. `tcoe` along constant parameters is not its argument.
- `coe` at a parameterless declaration WITH indices is not the identity (`kan-data.md`, "Why the closed-sort rule must be keyed on 'no parameters and no indices'": it would prove `loop = refl`).
- At a plain declaration neither `elim` nor `coe` has an equation on an `hcom` (E3 and G6 do not apply). On an `hcom` of constructors they compute because G1 does first.
- `hcom` with no tube (φ = ⊥) is not its cap. At a plain declaration G1 still applies: `hcom^{r⇝s}⟨⟩(c(p̄; b̄)) = c(p̄; fill(…))`, down to the constructors without fields. So a closed numeral composed with no tube is itself.
- The correcting `hcom` of G8 is there for every constructor that HAS a face, also at arguments `r̄` where no face's equation can hold. There it is a composite with no live tube, and is not the rebuilt constructor.
- There is no η at a data type that has a constructor, not even a single one, or an index (E5).

**On G1.**
- *Its premise.* `hcom`'s own premise is `c(p̄; t̄(r)(*)) = c(p̄; b̄)` under φ. G1 asks `t̄(r)(*) = b̄`, field by field. The second follows from the first. With `b̄` as defaults, each field has a projection defined by `elim`: the k-th has the motive `A_k` at the earlier projections, and E1 computes it [ARGUED; RUN for a dependent second field: G1p]. The kernel compares constructors field by field, so for it the two are one test.
- *A tube given by cases.* If the tube is `c(…)` under each disjunct of φ, it equals `c` of a split of fields (L2's second and third equations). So "every tube is headed by c wherever its cofibration can hold", the kernel's test, is the premise above [RUN: `fixtures/accept/theory/G1ATubeGivenByCases`].
- *The marks.* `μ_k = com` is always allowed (S10), and `com` along a constant line is not `hcom`. So the marks are DATA of the annotated declaration: two declarations that differ in a mark are different theories. The kernel sets them from the declaration's text (R13). Records have no marks of their own: they go by position (M6). This is D14's "Per-field `hcom` or `com`: ours".
- *After whom.* Angiuli's App. B has the rule for its primitive `bool` (p. 161) and `nat` (p. 162). `kan-data.md` says that cctt and cubical Agda generalize it. It is outside CH's schema, where `hcom` at every inductive type is formal (Fig. 7, p. 18). **CH offer a different shortcut, which is NOT AnTT's:** "For zero-dimensional closed inductive types, such as bool or nat, we can go even further and make composition trivial as well: `hcom^{r⇝r′}_{nat}(M; ξ_i ↪ y.N_i) ⟼ M`" (§7.2, p. 34). That gives the cap.
- *Its standing.* Ruled. It seems removable if it turns out to block the proof (D14).
- **To remove it:** strike G1, and the condition that the declaration is not plain from G2, G6 and E3. No other equation depends on plainness or on the marks [ARGUED]. Also to strike, as now idle: μ in 17.1 and in "What the raw declaration keeps", S10, "plain" in 17.2, 17.3's last bullet, R13's "Marks", "and the marks" in 9.3's erasure, G1's row in 20.1, two bullets of "What is NOT an equation", 22.1's paragraph on the booleans, and the mentions in 18.1, 19.3, K7 and K8. M5 stays with its marks, for M6.

### 20.1 Every equation with its telescope

This table gives each equation of sections 14 and 18 to 20 as a closed telescope and a form. **Every row is a schema:** over the declaration 𝒟 (or the telescope Θ, for M6), over the sort σ or the constructor c, and over the levels `ℓ̄` (and κ).

**No telescope holds an equation between elements.** Where a row above has the premise "the tube agrees with the cap", the closed form packs cap and tube into ONE partial element, as the thesis's `HCom` does (H1): `d : (y : 𝕀) ⇒ {y = r ∨ φ}J`. Then b abbreviates `d(r)(*)`, and the tube at y is `d(y)(*)` under φ.

| row | telescope | form of the two sides |
|---|---|---|
| M6, `coe` | the entries of the line `z.Θ`, each a framework family into `tp_{ℓ_k}`; `r s : 𝕀`; `t : tm(Rec(Θ[r/z]))` | `tm(Rec(Θ[s/z]))` |
| M6, `hcom` | the entries of Θ likewise; `r s : 𝕀`; `φ : 𝔽`; `d : (y : 𝕀) ⇒ {y = r ∨ φ}tm(Rec(Θ))` | `tm(Rec(Θ))` |
| M6 at a declared record, `coe` | `p̄ : (z : 𝕀) ⇒ Γ_P`; `r s : 𝕀`; `t : tm_ℓ(R p̄(r))` | `tm_ℓ(R p̄(s))` |
| M6 at a declared record, `hcom` | `p̄ : Γ_P`; `r s : 𝕀`; `φ : 𝔽`; `d : (y : 𝕀) ⇒ {y = r ∨ φ}tm_ℓ(R p̄)` | `tm_ℓ(R p̄)` |
| N4, face h | `p̄ : Γ_P`; `x̄ : ⟦Φ⟧`; `r̄ : 𝕀^{∣ī∣}`; `[ξ_h[r̄/ī]]` | `tm_ℓ(X_σ p̄ ē)` |
| E1 | `p̄ : Γ_P`; `P̄ : Mot`; `q̄ : Meth`; `x̄ : ⟦Φ⟧` | `tm_κ(P_σ ē c(p̄; x̄))` |
| E2 | the same, and `r̄ : 𝕀^{∣ī∣}` | `tm_κ(P_σ ē c(p̄)(x̄)(r̄))` |
| E3 | `p̄`; `P̄`; `q̄`; `δ̄ : Δ_σ`; `r s : 𝕀`; `φ : 𝔽`; `d : (y : 𝕀) ⇒ {y = r ∨ φ}tm_ℓ(X_σ p̄ δ̄)` | `tm_κ(P_σ δ̄ (hcom^{r⇝s}…))` |
| E4 | `p̄`; `P̄`; `q̄`; `δ̄ : (z : 𝕀) ⇒ Δ_σ`; `r s : 𝕀`; `t : tm_ℓ(X_σ p̄ δ̄(r))` | `tm_κ(P_σ δ̄(s) (fcoe^{r⇝s}…))` |
| E5 | `p̄ : Γ_P`; `t u : tm_ℓ(X_σ p̄)` | `tm_ℓ(X_σ p̄)` |
| G1 | `p̄ : Γ_P`; `r s : 𝕀`; `φ : 𝔽`; `d̄ : (y : 𝕀) ⇒ {y = r ∨ φ}⟦Φ⟧`, a partial TUPLE. The composite's own partial element is `y ↦ c(p̄; d̄(y)(*))` | `tm_ℓ(X_σ p̄)` |
| G3 | `r s : 𝕀`; `t : tm_ℓ(X_σ)` | `tm_ℓ(X_σ)` |
| G4 | `p̄ : (z : 𝕀) ⇒ Γ_P`; `δ̄ : (z : 𝕀) ⇒ Δ_σ[p̄(z)]`; `r s : 𝕀`; `t : tm_ℓ(X_σ p̄(r) δ̄(r))` | `tm_ℓ(X_σ p̄(s) δ̄(s))` |
| G6 | `p̄ : (z : 𝕀) ⇒ Γ_P`; `r s : 𝕀`; `δ̄ : Δ_σ[p̄(r)]`; `r′ s′ : 𝕀`; `ψ : 𝔽`; `d : (y : 𝕀) ⇒ {y = r′ ∨ ψ}tm_ℓ(X_σ p̄(r) δ̄)` | `tm_ℓ(X_σ p̄(s) mcoe^{r⇝s}(δ̄))` |
| G7 | `p̄ : (z : 𝕀) ⇒ Γ_P`; `r s r′ s′ : 𝕀`; `δ̄ : (w : 𝕀) ⇒ Δ_σ[p̄(r)]`; `t : tm_ℓ(X_σ p̄(r) δ̄(r′))` | `tm_ℓ(X_σ p̄(s) mcoe^{r⇝s}(δ̄(s′)))` |
| G8 | `p̄ : (z : 𝕀) ⇒ Γ_P`; `r s : 𝕀`; `x̄ : ⟦Φ⟧[p̄(r)]`; `r̄ : 𝕀^{∣ī∣}` | `tm_ℓ(L(r))` |

G4's right side lands in `X_σ p̄(s) mcoe^{s⇝s}(δ̄(s))`, which is `X_σ p̄(s) δ̄(s)` by M4.

## 21. Data: how raw terms and raw declarations are read, and what that rests on

### 21.1 The reading (continues section 9.1)

- **R8. Formers, path constructors, eliminators.** The raw `DataTy`, `PathCon` and `Elim` are the constants N1, N3 and N7 at the levels written. They are inferred. The number of level arguments is that of ū, and one more (κ, last) for `Elim`. What they are applied to is read by R1: `app` at a type (N1, N7), the framework's application at a form (N3).
- **R9. Point constructors.** The raw `Con(c, t̄)` is checked, never inferred. The form it is checked at, brought to a head former, must be `tm_ℓ(X_σ{ℓ̄} p̄ δ̄)` with c a point constructor of that sort. It is read as `c{ℓ̄}(p̄; t̄′)`, where `t̄′` is the reading of `t̄` at `⟦Φ⟧[ℓ̄, p̄]`. The rule has one more premise: `ē[p̄, t̄′] = δ̄ : Δ_σ[p̄]`. This is R4 for `ℓ̄` and `p̄`, and it leans on K9.
- **R10. `Coe` and `HCom` at a data type** are H4's constants, read as everywhere (R5).
- **R11. `FCoe`.** In the raw `fcoe r s (z. K) t`, K is read as a type in `Γ, z : 𝕀`. Brought to a head former it must be `X_σ{ℓ̄} p̄′(z) δ̄(z)` with `Δ_σ` not empty, and the parameters must not move: `Γ, z : 𝕀 ⊢ p̄′(z) = p̄′(0) : Γ_P`. It is read as `out_s` of `fcoe_σ{ℓ̄}` at `p̄′(0)`, `z ↦ δ̄(z)`, r, s and the reading of t at `K[r/z]`. This adds `fcoe` to R5's list. (The reference compares `p̄′(z)` with `p̄′(r)`. Each test follows from the other: put r, or 0, for the generic z, then use transitivity [ARGUED].)
- **R12. `TCoe`.** In the raw `tcoe r s (z. K) ⟨δ̄⟩ t`, K has the class S of `raw-terms.md`: it is `X_σ{ℓ̄} p̄(z)`, the name of a sort with `Δ_σ` not empty and a term for each parameter. So the sort is part of the form, as in N6. The p̄(z) are read at `Γ_P` in `Γ, z : 𝕀`, `δ̄` at `Δ_σ[p̄(r)]` and t at `X_σ p̄(r) δ̄`. It is read as `out_s` of `tcoe_σ{ℓ̄}` at these. This adds `tcoe` to R5's list. (A term whose VALUE is the former would not do for K: it is a function of the indices, so a test on its value is not stable under η.)
- **R13. A raw declaration** (`DataSig`) is read part by part in the order of S1 to S5, each part in the context its row names.
  - *The kernel's own order is another* [READ] (the kernel's map, at this row). It runs S6 and S7 by shape, then derives everything that sections 18 and 19 give, all on text that nothing has typed. Then it types S1 and S2. Then, for each constructor, S6 and S7 again, S3 and S4 field by field, and S5. Then K13's comparison, S8, S9 and S11. (K13's comparison and S11 run with debug assertions alone, each in a value store of its own. A build without them ends with S8 and S9.) What is admitted does not depend on the order, since every pass must say yes [ARGUED]. Which refusal is reported does.
  - *Levels.* The `@ ν` of each entry is the level at which its raw type is inferred (R6).
  - *Marks.* `μ_k = com` exactly when the raw type of field k, AS WRITTEN, mentions an earlier field. Otherwise `μ_k = hcom`, and S10 holds by strengthening [ARGUED]. The mark follows the text and not the type: a field whose type mentions an earlier field only inside a redex that discards it goes by `com` [RUN: G1b accepted, G1c refused]. S10 allows that. A mention in a dead position counts like any other (text can stand there): `[⊤ ↦ B ∣ 0 = 1 ↦ x]` mentions x [RUN on a scratch build]. So two declarations that differ only in dead text may compute differently; they are two declarations.
  - *Why an occurrence test is harmless here.* A declaration's text is fixed once. The mark is found once, stored with the declaration (`ConDecl::composes`) and is the same at every use, under every substitution and restriction. Two declarations whose texts differ are two declarations. (At structural records the same test is NOT stable, because a record type is equal to every respelling of itself. There it breaks transitivity: `kan-data.md`, "Records".)
  - *Faces* are read after the rest, in the context of S8, with the whole declaration in view. 17.4 says why what is accepted so satisfies S8.

**9.2's table, refined.**

| raw form | read as |
|---|---|
| `DataTy` | N1, R8 |
| `Con` | N2, R9 |
| `PathCon` | N3, N4, R8 |
| `Elim` | N7, R8; E1 to E4 |
| `FCoe`, `TCoe`, `Spec` | N5, R11; N6, R12 |
| `HCom`, `Coe` at `X_σ p̄ δ̄` | H4, R10; G1 to G8 |

**9.3's erasure, continued.** An annotated term erases to a raw term also by: dropping `ℓ̄` and `p̄` of a point constructor; dropping the `out_s` at `fcoe` and `tcoe`; writing `fcoe_σ{ℓ̄}(p̄)(δ̄)` as the line `z. X_σ{ℓ̄} p̄ δ̄(z)` and `tcoe_σ{ℓ̄}(p̄)` as the line `z. X_σ{ℓ̄} p̄(z)`. An annotated declaration erases to a raw one by dropping the levels of its entries and the marks.

### 21.2 What it rests on (continues section 10)

- **K7. The schema is well formed.** If Σ is well formed and 𝒟 satisfies S1 to S10, then every form in N1 to N7 is a form; `mᴰ` has the type 19.2 states; and the two sides of every equation of N4, E1 to E5 and G1 to G8 are elements of the form stated.
  - *What supports it.* CH prove the corresponding facts for their schema, in a computational semantics: Lemma 6.27, pp. 27-28 (the typing of the dependent reading; "We prove a few representative cases"), Lemma 6.28, p. 29 (`act`), and the lemmas of their §6.3 and §6.4 for `coe` and `elim`. Every M, N, E and G row and 20.1 were re-derived on paper, levels included, and found well formed [ARGUED]. For the clause on `mᴰ`, and for `Meth_c` to be a type, 17.4's table gives the fits at each node as premises, and names what is still owed: that ᴰ respects equality. (CH's Lemma 6.27 is that, and not only a typing.) With S8 as one typing at the root, the clause would also owe an inversion that the theory does not assert (E-6).
  - *Where AnTT's schema is not theirs:* several sorts in a declaration; external and recursive fields in any order; no validity condition on a constructor's faces (D15); **no validity condition on a composite's tubes** (H6), where CH prove our G6 and E3 for valid tubes only (Lemma 6.7, p. 21: "and `ξ_i` valid"; Lemma 6.31, p. 30), and Cavallo's thesis for all tubes of equations (Lemmas 6.3.12 and 6.4.9; ∧, ∨, ∀ and cofibration variables stay ours); G1 with its marks; G3.
  - *What the kernel checks for each declaration, with debug assertions alone* (S11; a build without them checks none of this, so of such a build K7 is a claim with no instance decided): that the forms of N1, N2, N3 and N7 are forms (it types every constructor's form and checks the constructor against it, the point constructors' too [READ]); N4, by checking `λ p̄ x̄. ⟨ī⟩ c p̄ x̄ ī` against the extension type with the declared faces; both sides of E1 and E2, typed and compared.
  - *What it does not check for each declaration:* the G rows, E3 and E4. They are implemented once, generically, and tested on instances (section 23).
  - *Typed, and not compared with the signature* [READ]: a path constructor's type, an eliminator's type, a constructor's form and both sides of ι stand outside K13's comparison. For the eliminator's type there is nothing to compare with: the derivation is where N7 is stated.
- **K8. The equations cohere.** Where two rows speak of one term they agree, so that no row identifies two things that the others keep apart. Every pair below was recomputed, and no overlapping pair was found that is not listed [ARGUED].
  - N4 with E2: 19.3 [ARGUED after CH Lemma 6.34, pp. 31-32, which is E1 and E2 at every `r̄`; checked per declaration, with debug assertions alone].
  - N4 with G8: where `ξ_h[r̄]` holds, the right side of G8 is its tube at `y = r`, which is `fcoe^{r⇝r}(tcoe^{r⇝s}(m_h[p̄(r), x̄, r̄]))`, that is, `tcoe^{r⇝s}` of the face's term [ARGUED; RUN on instances by `crates/antt/tests/hit_coe_coherence.rs`].
  - H5, and N5's and N6's extents, with each of G1, G4, G6, G7, G8, E3, E4: at `r = s` each right side is the argument, and where the cofibration of a tube of the left side's `hcom` holds, each right side is what the row gives for the tube [ARGUED].
  - G3 with G6: at a closed declaration G6 would follow from G3. G8 would NOT: that is why G8 excludes closed declarations.
- **K9. Determinacy at data types.** K0's list of injective formers gains the data formers. If `X_σ{ℓ̄} p̄ δ̄` and `X_τ{ℓ̄′} p̄′ δ̄′` of two declarations convert in a consistent context, then they are the same sort of the same declaration, and `ℓ̄ = ℓ̄′`, `p̄ = p̄′`, `δ̄ = δ̄′`. R9 takes a point constructor's levels and parameters from the form it is checked at, and needs this. The same for a declared record's former (R4). The kernel's conversion leans on it once more (K10). Not proved.
- **K10. What conversion and evaluation do not read.** *The kernel's conversion reads what two stuck `vproj` and two stuck `cap` carry* (A, B, e; the cap type and the tubes), each part where it lives, as it compares the parts of two V types or two composites. *It reads, at two stuck `out_s`, the partial element that each carries*, on a cover of the two, at the extent's base type (not where the principal is a constant with no argument, whose name and levels fix it). *What a stuck `out_s` holds, and what the frame of a stuck `@` holds, is no written text: the evaluator took it from the principal's form* (K0, *The evaluator reads them too*). It does not read the boundary that the frame of a stuck `@` keeps (`extension-types.md` §3), nor the levels and parameters that two path constructors carry ("the stored parameters and levels are the type's", `conv.rs`) [READ]. The reference does compare what `vproj` and `cap` carry [READ], and by its map what `out_s` carries. Like the kernel it leaves out a path constructor's levels and parameters, and the boundary of an `@` [READ]. Nor does the kernel read (`docs/soundness-ledger.md`, I6): "the type a formal composition carries when two are compared as values, the universe of a composite type, the `φ` of a `λ[φ]`, and everything `vin` and `box` carry (at their types conversion goes by η, with the type's own data)". In the reference, evaluation drops the φ of a `λ [φ].`, the A, B and e of a `vin`, and the cap type and lines of a `box` before conversion sees the value. Its conversion does not read the declaration of two literals, or of two point constructors. And `vproj` on a `vin` hands back its part without setting its own data against the other's [READ], as `cap` on a `box` does [READ for this file: the reference checker]. So there P6's and P7's β lean on injectivity of V and of the composite (K0's (I)), under (S).
  - *What the omission rests on* (told of all five; it serves the last two). For accepted terms the carried data are determined by the principal's form. Each rule checked its principal against its carried type. By (U) of K0 the forms inferred for two convertible principals convert, and by (E) so do the two carried types. Two V types, and two composites, are compared part by part (`conv.rs`: the dimension, B, and under `r = 0` A and e; the ends, the cap type, the tubes on a cover) [READ]. So the carried data convert [ARGUED]. A stuck `vproj` or `cap` has a neutral principal: on `vin` and `box` they compute, and `hcom` and `coe` at V types and composites compute to those (HV, HU). The same argument serves the other three. What an `out_s` carries is the φ and the partial element of its principal's extent: each is read off its principal's form by the evaluator (nothing is checked), and equal principals have equal forms ((U) and (E); (I) at the extent). The boundary that an `@` carries is that of its principal's extension type, and two extension types are compared part by part ((I) at `Ext`). Two path constructors are compared at one type `X_σ{ℓ̄} p̄ δ̄`, which fixes their levels and parameters (K9).
  - *That the theory agrees* (K5) needs (I) of K0, injectivity of V and of the composite, which is not proved. Injectivity in e is essential: were `V r A B e = V r A B e′` with `e.0 ≠ e′.0`, the two `vproj` would be equated, and under `r = 0` they are `e.0(t)` and `e′.0(t)`.
  - *In the theory* the equation between two `vproj` is plain congruence in all their arguments (F6). This row records what the kernel's algorithm leaves out and what that leans on. That the kernel reads them at `vproj` and `cap`, and at `out_s`, retires neither (U) nor (I): the form past the projection, or past the `out_s`, is still read off the left principal's spine, and P6's and P7's β lean on (I).
  - *What holds it.* The reference's comparison was run against the kernel's before every change to a kernel, by a step that is not published [not run for this file].
  - *What EVALUATION does not read* [READ] (the kernel's map, at this row). At a point constructor the eliminator's own index arguments are dropped unread, and that the constructor constructs the eliminator's sort is not looked at. (That it belongs to the eliminator's declaration is asserted, at a point constructor and at a path constructor: a panic, in every build.) At a path constructor the parameters and levels that it stores are passed over: the eliminator's are used. At an `fcoe` the eliminator's `δ̄(s)` is unread. The tuple that a `tcoe` carries is read at a composite alone, and there only the head of the composite's own type is read. Under a `tcoe` the parameters that a path constructor or an `fcoe`'s line holds are passed over too: the `tcoe`'s line gives them. But for that one assertion nothing holds any of this. So E1, E2, E4, G6, G7 and G8 fire on more raw redexes than their left sides describe. On checked terms the unread data equal what the row writes, because the rule that typed the redex compared them (R9's last premise; R12; the change of direction at a path constructor, a composite or a coercion), and they stay equal if evaluation preserves typing [ARGUED]. That leans, as conversion's omissions do, on (S) and (U) of K0 and on K9. A proof that the evaluator computes the theory's equations needs it said.
- **K13. The declaration that the rules read is the one that was judged**. In the theory there is one 𝒟. In the kernel there are two. S1 to S5 are judged on the terms of the raw signature. Every later rule (R9, N4, E1, G1, G8, S8 itself) reads copies that the derivation placed in fuller contexts. (Earlier the kernel could copy them once more when it stored them.) The claim: each copy is the signature's term, renumbered for its context. Strict positivity rests on it as much as on S3 to S5.
  - *What holds it.* A pass of the kernel compares the two, literally, and refuses with an internal error (`eliminators.md`, "The installed declaration is compared with the checked signature") [READ] (the kernel's map, at this row). It compares: parameters, each former's type, fields, kinds, the indices of recursive fields, marks, targets, faces and their equations, names and counts. **The pass is compiled only with debug assertions**. In a build without them nothing holds K13 at the admission: it rests on the derivation being right, and strict positivity and the universe rule rest on that with it. What then holds the derivation are the runs with debug assertions, the reference checker and adversarial testing.
  - *Two limits.* What K7 lists as typed and not compared with the signature is outside it. And the derivation and the pass take a form's binders from ONE table of binders. Of the thirteen wrong copies that twelve faults seeded there gave, the pass let all thirteen by, and S11 refused all thirteen. (Both are there with debug assertions alone.) That it always does is the audit's argument, not a proof. There is a net for that table: one test holds the derivation's and the pass's use of it to a second table, written out form by form, and seven wrong counts put into the first, one at a time, each fail it (not run for this file).
  - *What it is worth* [figures reported as RUN; the run's own record was not looked for] (the kernel's map, at this row): four faults seeded in the derivation touched 886 files, and without the pass 57 of those install a wrong declaration with no word said.
  - It only ever refuses. No row of section 17 names it, since the theory has nothing for it to say.

### 21.3 Tables Δ3 and Δ4, restated

| # | declaration | admitted when | adds |
|---|---|---|---|
| Δ3a | data 𝒟 (17.1) | S1 to S10 | N1 to N7, with the equations N4, E1 to E5, G1 to G8, and no others |
| Δ4a | `record {ū} Γ_P ▷ ℓ ; Θ`, with `Θ = (f₁ : A₁ @ ℓ₁) … (fₙ : Aₙ @ ℓₙ)`, n ≥ 0, the names `f₁, …, fₙ` pairwise distinct (as in P3) | `· ⊢_Σ Γ_P tele`; `p̄ : Γ_P ⊢_Σ Θ tele`; `Θ ≤ ℓ`. It is judged over Σ, so a record is not recursive | `R{ū} : tm(Π*(Γ_P; Type ℓ))`; the isomorphism of P3 at `tm_ℓ(R p̄)`, that is, `rec_R` taking a tuple `t̄ : Θ[p̄]`, the n projections, β and η, with the field names part of it; M6's two equations, with `z. R p̄(z)` for the line and `Θ[p̄(z)]` for the telescope. The raw literal and projection drop `ℓ̄` and `p̄` (R4, K9) |

Δ3a and Δ4a say what Δ3 and Δ4 say, in full. Where a word differs, Δ3a and Δ4a are meant.

As for data (17.2), a refusal at a record's admission that has no premise in Δ4a is about raw text. Both checkers refuse a field named like a parameter, and two parameters of one name [RUN]. Δ4a asks only that the FIELDS' names differ.

## 22. Data against the sources

### 22.1 The circle, both ways

| | the thesis, (6.4∗6), p. 140 | AnTT: `data · ▷ 0 ; S¹ : · ; base : (·;·;S¹;·;), loop : (·; i; S¹; ·; i = 0 ↦ base, i = 1 ↦ base)` |
|---|---|---|
| former | `S¹_α : tp_α`, at every level, `S¹_α = ⟨↑^α_0⟩S¹_0` | N1: `S¹ : tm(Type 0)`, at level 0 only (D5, D7) |
| point | `base : S¹` | N2: `base : tm_0(S¹)` |
| path | `loop : ∏_{i:𝕀} {S¹ ∣ ∂i ↪ base}` | N3: `loop : (i : 𝕀) ⇒ tm_0(S¹)`; N4: `loop(0) = base`, `loop(1) = base` (D21) |
| eliminator | `ind_{S¹} : ∏_{C:S¹→tp} ∏_{c_b:C(base)} ∏_{c_l:∏_{i:𝕀}{C(loop(i)) ∣ ∂i ↪ c_b}} ∏_{x:S¹} C(x)` | N7: `elim{κ} : tm(Π(Π(S¹, _ ↦ Type κ), P ↦ Π(P base, q_b ↦ Π(Ext¹_κ(i ↦ P loop(i); ∂i ↦ q_b), q_l ↦ Π(S¹, x ↦ P x)))))` (D16) |
| on `base` | `ind_{S¹}(C, c_b, c_l, base) = c_b` | E1 |
| on `loop` | `ind_{S¹}(C, c_b, c_l, loop(i)) = c_l(i)` | E2: `… = q_l @ i` |
| `coe` | `coe^{r⇝s}_{λ_.S¹} x = x` | G3 (the declaration is closed) |
| on `hcom` | `ind_{S¹}(C, c_b, c_l, hcom^{r⇝s;φ}_{S¹} x) = com^{r⇝s;φ}_{λi.C(hcom^{r⇝i;φ}_{S¹} x)} λi. ind_{S¹}(c, c_b, c_l, x(i))` (sic: a lower-case c for C on the right) | E3 (the declaration is not plain) |

The booleans part ways. The thesis calls its own "(weak) booleans". It prints no equation that computes `hcom` at `bool`, and it prints `ind_bool` on such an `hcom` ((6.4∗5), pp. 139-140). AnTT's `data · ▷ 0; Bool : ·; true, false` is plain: G1 gives `hcom⟨φ ↦ y. true⟩(true) = true`, and E3 does not apply (D14).

### 22.2 Row by row

**Every page named in this table, but for Kaposi–Kovács's, was opened as an image by two readers,** and each formula was set beside the print symbol by symbol. In CH (arXiv 1801.01568v3) the PDF page is the printed page. [2ND] marks what was taken from one of AnTT's documents, the source not opened.

| rows | source | where the shapes differ |
|---|---|---|
| 17.1, S3 to S9 | CH Def. 3.1 and Def. 3.2 A to D, p. 8; Def. 3.2 E, p. 9. A constructor is `(Γ; γ.Ī; γ.Θ; x̄.ξ_k ↪ γ.θ.M_k)` | ALL the non-recursive arguments Γ come first, then the recursive ones Θ. AnTT lets the two kinds stand in any order, an external field seeing the earlier external ones only. Def. 3.2 B(d): the LIST of equations "is either empty or valid". B(e) is S8 and S9 in one judgment |
| B1 to B6 | CH Def. 3.1's boundary terms, p. 8: `intro`, `fhcom`, `fcoe`, `λa.m`, `app(m, M)`, with m a boundary term and M an ordinary one; their typing, Fig. 2, p. 10 | The grammar line prints no variable ("We omit standard structural rules", Fig. 2); Def. 6.24's first clause reads one. Fig. 2's rules for `fhcom` have no validity premise. `app` is general in CH (17.3) |
| N5, N6 | CH p. 18: the typing rule that `tcoe` is "intended to satisfy", with `mcoe^{r⇝r′}_{z.Δ}(Ī)` in the index and "M, if r = r′". "The name tcoe stands for total space coercion" | CH's `tcoe` takes no index argument; AnTT's carries `⟨δ̄⟩`. CH's line `z.(Δ, 𝒦)` moves the index context and the constructor list; AnTT's moves `p̄(z)` |
| G2 | CH Fig. 7, p. 18: `hcom_{ind_Δ(𝒦;Ī)}(…) ⟼ fhcom(…)` | at every inductive type in CH; where not plain in AnTT |
| M4, G4, G6, G7, G8 | CH Fig. 8, p. 20: two clauses for `mcoe`, five rules for `tcoe`, one for `coe`. `fcom` is Fig. 6, p. 16 | The symbols agree. The shapes differ so. (i) Fig. 8's first `tcoe` rule is a congruence of evaluation: no row. (ii) G8 is its fourth and fifth rules in one row, with `fcom` unfolded. (iii) Its rules have side conditions (no equation true, ends distinct, `Ī ≠ ∅`, the list of faces not empty), being steps of an operational semantics. As equations G6 to G8 need none (K8), but for what the column "holds at" says. (iv) Its third rule prints `coe_{z.Δ}` in the new index line; Lemma 6.8, p. 21, which proves it, has `mcoe`, as G7. (v) CH coerce Γ by `mcoe` and each recursive argument by its own `coe`; G8 has one `mcoe` over `⟦Φ⟧`, which is the same because a recursive field's type sees external fields only [ARGUED]. (vi) CH's `coe` rule holds at every `ind`; G4 where not closed (G3) |
| `Hyp` | CH Def. 6.21, p. 26 | none |
| 19.2 | CH Def. 6.24, pp. 26-27: six clauses | The symbols agree. Clause 1 (`θ[j]`) and clause 6 (`app`) are B1. Clause 2 (`intro`) is B2 and B3. Clauses 3, 4, 5 are B5, B6, B4 |
| `Meth` | CH Def. 6.20, p. 26 (a case is `x̄.γ.η.ρ.R`) and Def. 6.26, p. 27 (its typing, with the face premise as a judgment) | In CH the dimensions are bound FIRST, and all the hypotheses ρ come after all the recursive arguments η. AnTT's method takes each hypothesis directly after its field and the dimensions LAST, and is an element of Π and `Ext` types (D16) |
| `act`, E1 to E4 | CH Fig. 9, p. 29 | The symbols agree. Fig. 9 has ONE rule for `intro`, with the side condition that no face's equation holds: E1 and E2 off the faces. E2 at EVERY `r̄` is Lemma 6.34. The `fhcom` and `fcoe` rules have side conditions too. CH's `act` is for any family; ours is its instance at the eliminator |
| E2 on a face; K8 | CH Def. 6.33 and Lemma 6.34, p. 31; Lemma 6.35, p. 32 | 19.3 |
| K7 | CH Lemma 6.27, pp. 27-28; Lemma 6.28, p. 29; Lemma 6.7 and 6.8, p. 21; Lemma 6.31, p. 30 | valid tubes only; all tubes of equations in Cavallo's thesis, Lemmas 6.3.12, 6.3.19, 6.4.9 (21.2) |
| G1 | Angiuli, App. B, p. 161: `hcom^{r⇝r′}_{bool}(true; ξ_i ↪ y.true) = true`, and for `false`. P. 162: `hcom^{r⇝r′}_{nat}(z; ξ_i ↪ y.z) = z` and `hcom^{r⇝r′}_{nat}(s(M); ξ_i ↪ y.s(N_i)) = s(hcom^{r⇝r′}_{nat}(M; ξ_i ↪ y.N_i))` | two primitive types there; every plain declaration here. cctt, cubical Agda: [2ND] `kan-data.md` |
| not G1 | CH §7.2, p. 34: `hcom^{r⇝r′}_{nat}(M; ξ_i ↪ y.N_i) ⟼ M` | section 20, "After whom" |
| G3 | App. B, p. 161: `coe_{x.bool}(M) = M`; p. 162: `coe_{x.nat}(M) = M`, `coe_{x.S¹}(M) = M`. The thesis, (6.4∗5), p. 139, and (6.4∗6), p. 140. CH §7.2, p. 34: "The torus is a *closed* inductive type: it has no parameters and no free dimension variables. For such types, we can optimize by making coercion trivial" | CH's "closed" does not speak of indices. AnTT's adds "every `Δ_σ` empty" |
| E1 to E3 at the circle | App. B, p. 162; the thesis, (6.4∗6), p. 140 | 22.1 |
| `bool` in the thesis | Fig. 1.1, p. 46: `bool : tp`, `tt, ff`, `ind_bool` and its two equations | |
| `Id` | CH §7.6, p. 36 | two indices there, the based variant here (19.3) |
| several sorts | Kaposi–Kovács, LMCS 16:1, p. 10:7, has signatures with several sorts; CH p. 8 fix one index type and one `X` | KK's page was opened by one reader alone |

### 22.3 Where kernel, reference, documents and sources differ

**Nothing was found on which the kernel and the reference give different verdicts,** in 96 new programs and 440 fixtures. (Three such places were known, none at data: `theory.md`, 9.4, the first two differences; `theory-universe.md`, "Differences found", xii, mended.) What was found:

| # | what | where |
|---|---|---|
| 1 | `signatures.md`'s grammar of boundary terms printed `m e` and said "CH Def. 3.1 exactly". Both checkers take application only at a field variable (B1) [RUN]. `hits.md` had it right | a document; mended |
| 2 | A dimension before a field (`s : (i : 𝕀) (x : T) → T`) is refused by both, with different kinds: `Parse` (AnTT's text front end) against `InvalidSignature` (the reference) [RUN: S6-reject-dims-before-fields] | error kinds only |
| 3 | The kernel compares an `fcoe`'s parameters at z with those at 0, the reference with those at r (R11) [READ] | none in verdicts [ARGUED] |
| 4 | `signatures.md`, sig-R2: "inside boundary terms `fhcom` may be used only at a sort where it is a value form". Since plainness is a property of the whole declaration, a declaration with a face is never plain, so the condition cannot fail | a document said more than is needed; it says so itself |
| 5 | `kan-data.md` cited App. B's rule for "`nat`/`bool`, p.162". `bool`'s is on p. 161 | a page number in a document; mended |
| 6 | Closed. The kernel's conversion reads what two stuck `out_s` carry, but not over a constant with no argument (and what two `vproj` or `cap` do); by its map the reference reads all three's (K10) | none in verdicts |
| 7 | Closed. A declaration that S1 to S10 admit was refused by both checkers as `Internal`: a composition inside an index term of a face's composition (17.2, S11) [RUN] | AnTT refused what the theory admits. Kernel and reference agreed |
| 8 | Three faces that break S7 at a `lam` or under one are refused by both, with different kinds. `sup (λ y. l A y)` (B3, "a dimension in scope") and `sup (λ y. hcom 0 y (W A) [] b)` (B5's r′ and s′): `InvalidSignature` (the kernel) against `ExpectedDimension` (the reference). `sup (λ (y : 𝕀). b)` (B4): `InvalidSignature` against `ExpectedFunction` [RUN] | error kinds only. A refused fixture for B4 written from one checker's kind will disagree with the other's |

Found by reading every row of sections 17 to 21 against the kernel's code. Nothing was run. One reading. No place was found where the kernel admits what a row forbids, or computes another right side.

| # | what | where |
|---|---|---|
| 9 | The kernel's EVALUATION drops unread what the left sides of E1, E2, E4, G6, G7 and G8 write (K10) | the kernel does what no row says; harmless on checked terms [ARGUED] |
| 10 | The kernel holds two copies of a declaration, and compares them with debug assertions alone (K13) | a pass with no row |
| 11 | *(Closed: the walk holds B5's ψ to the class of cofibrations, and 17.3's grammar counts the index terms and asks B6's "`Δ_τ` not empty". What follows is how it stood.)* *(B5's ψ is also tested, by shape, to hold no proposition symbol. A symbol is a closed cofibration, so the argument below would not keep it out of a face: `hcom 0 1 S [Υ υa ↦ z. base] base` in a face is refused by that test. Fixture: `reject/sealed/ASymbolOnATubeInAConstructorsFace`.)* Three conditions of S7 have no test of shape in the kernel: B5's ψ (asked only to be external); the number of index terms in B5's type and B6's line (asked only to be at least the parameters); B6's "Δ_τ not empty". All three are decided afterward by S8's typing (the first by an argument: no variable of 𝔽 stands in a face's context). The derivation reads such a face BEFORE that typing; as read it indexes nothing by what is untested. No text was found that passes. An index term too few and one too many, in B5's type and in B6's line, are refused (fixtures: `hits/DeadFaceTubeSortWithoutIndexLive`, `hits/DeadFaceTubeSortIndexTooManyLive`, `hits/DeadFaceTubeFcoeWithoutIndexLive`, `hits/DeadFaceTubeFcoeIndexTooManyLive`). A term as B5's ψ, and B6 at a sort without indices, were run on both checkers: both refuse each, under different kinds; a fixture's header pins one kind for both, so those two texts are no fixtures | the kinds of the refusals differ from a refusal by shape |
| 12 | S8, BT1 to BT6 and 18.1 judge the j-th constructor's faces over a stage. The kernel has the whole declaration, with all that is derived, in view (R13; 17.2; 17.4) | known to the text; argued there |
| 13 | *(Closed: one text serves both. What follows is how it stood.)* G6 and G8 stand twice in the kernel, for a declaration with an index somewhere and for one with none (a comment there: "a change to one is a change to both"). At a sort without indices both state the same three equations [READ: set side by side, they agree], and which one runs depends on the OTHER sorts of the declaration. Nothing holds the two together but fixtures, on instances (not opened) (the kernel's map, at this row) | one rule, two texts |

### 22.4 Misprints in the sources that a transcriber will meet

Found on the page images.
- The thesis, p. 140: a lower-case `c` for `C` on the right of the last equation of (6.4∗6). P. 139: `coe_{λj.bool} A = A` uses A for an element.
- CH Fig. 8, p. 20, the third `tcoe` rule: `coe_{z.Δ}` for `mcoe_{z.Δ}`.
- CH Fig. 9, p. 29, the `fhcom` rule: `D[J̄/δ]` for `D[Ī/δ]`, and `ξ_i ↪ N_i` without its `y.`. Lemma 6.31, p. 30, repeats `J̄` and prints "`x_i` valid" for "`ξ_i` valid".
- CH Def. 6.24, p. 27, clause 3: the tube of `F^y` is printed without `y.`.
- CH Def. 3.1 prints `γ.M̄` where Def. 3.2 B prints `γ.Ī`.
- CH Fig. 8, p. 20: the fifth `tcoe` rule prints `(γ.ind_Δ(𝒦; γ))` where the fourth prints `(δ.ind_Δ(𝒦; δ))`.
- CH Def. 6.33, p. 31, prints `elim_{h.δ.Dψ;δ}` once for `elim_{δ.h.Dψ;δ}`.

## 23. The programs

**What was run.** Kernel: a build of one commit. Reference: the reference checker, release build of another. The two commits differ in one test and four `cubical` fixtures only: no file under any crate's `src` [RUN: a diff of the two commits, `--stat`].
- **53 programs** (not in the tree): 25 in `rows/` and 7 in `rows2/`, one or more for each equation, at GENERIC dimensions and cofibration variables, where most committed fixtures use 0 and 1; and 21 in `probe1/`, on the conditions of admission.
- **40 more programs**, written to break the rows.
- Each name says what it tests and the verdict expected (`-accept-` or `-reject-`). **All 93 get that verdict from both checkers.** Our notes have the kind of each of the 43 refusals on each checker. Every refused EQUATION is refused as `BoundaryMismatch`. That kind alone does not show that both sides are typed. For each refused equation that is committed, the two sides were typed apart, as the fields of a record, and both checkers accept those 25 texts [RUN: `programs/typed/`]. The refusals at admission are `InvalidSignature` or `ExpectedType`, three are `UnboundName` (a later constructor, the constructor itself and the eliminator are not in scope in a face), and one differs in kind between the two (22.3, row 2). (Three more that differ in kind were found later, among other programs: 22.3, row 8.)
- **3 more in `s11/`,** for the one known case where the self-check refused what S1 to S10 admit (17.2): the case itself, refused as `Internal` by both earlier and accepted by both now, and two neighbors, accepted by both. In an accept program the left side of the row is compared with the right side written out by hand from this file, erased to raw terms: `⟨_⟩ lhs : Path T lhs rhs`. "Equal" means that the checker's conversion accepts. That this is the theory's equality is K5.
- **All 440 committed core fixtures of the five data areas** (`signatures`, `eliminators`, `kan-data`, `indexed-families`, `hits`; 235 accept, 205 reject): the kernel accepts the 235 and refuses the 205. (That run looked at the exit status only. The kind and the declaration of a refusal are compared by the committed gate, `fixture_gate`, not by this run.) The reference's own `fixtures` command agrees on 440 of 440, and it does compare verdict, declaration, kind and pinned normal form.

| rows | new programs (those written to break the rows in italics) | committed fixtures that hold the row (headers read, all run) |
|---|---|---|
| M4, M5 | *M4-G8-accept-mcoe-three-entries-each-over-the-earlier, M5-accept-fill-three-entries-each-over-the-earlier* | |
| M6 | M6-accept-records, M6-accept-declared-record | `accept/cubical/HcomAtEqualRecordTypes` |
| S1 | S1-reject-param-line, S1-reject-param-interval, S1-accept-param-large | `reject/signatures/ParameterIsALine`, `IntervalParameter` |
| S2 | S2-reject-index-large, S2-accept-index-fits | `reject/indexed-families/LargeIndex`, `SortsInTwoUniverses`, `IndexIsALine` |
| S3 | S3-reject-field-large, S3-reject-field-line | `reject/signatures/UniverseTooSmall`, `FieldIsALine`, `MentionsRecursive` |
| S4 | S4-reject-domain-large | `reject/signatures/InfinitaryDomainLevel`, `IntervalInfinitaryDomain`, `NegativeOccurrence`; `reject/indexed-families/SortAsInfinitaryDomain`, `SortInInstanceIndex` |
| S5 | S5-reject-own-at-another-level, S5-accept-index-is-an-external-field | `reject/indexed-families/IndexMentionsRecursive`, `SortInIndex`, `IndexIllTyped`, `TargetArity`; `reject/hits/DimensionInTargetIndex` |
| S6 | S6-reject-face-twice, S6-reject-dims-before-fields | `reject/hits/ConjunctiveFace`, `ConstantFace`, `DuplicateFace`; `accept/hits/Simplex`, `OneSidedLine`, `ThreeSidedSquare`, `FreeDimension` |
| S7, B1 to B6 | B-accept-var-app-face, B-reject-beta-redex-face, B-reject-later-constructor, B-reject-itself, B-reject-elim-in-face, B-reject-coe-in-face, B-accept-tube-face-top, B-accept-tube-faces-or-and, B-accept-external-mentions-dim; *B5a, B5b, B5c (a tube that cannot hold: refused when run, under the earlier rule), B5d (no tube), B5e (three tubes), B5f (refused: a split written as a tube), B5h (a tube's cofibration over an enclosing tube's variable)* | `reject/hits/UserFunctionOnSortInFace`, `LaterConstructorInFace`, `CompositeFaceAtOtherType`, `RecursiveFieldInExternal`, `ParametersPermutedInFace`, `PathConstructorInFaceAtOtherLevels`; `reject/indexed-families/CoeInBoundary` |
| S8, S9, S11 | *K7a (faces agree by η), K7b (faces agree because a composite collapses on the overlap)* | `reject/hits/FaceIllTyped`, `FaceAtWrongIndex`, `CornersDisagree`, `DiagonalDisagrees` |
| S10, R13 (marks) | G1-accept-generic, G1-reject-com-at-an-hcom-mark; *G1a (an infinitary domain mentions an earlier field: `com`), G1b, G1c (a mention inside a redex: `com`, not `hcom`)* | `accept/kan-data/HcomDependentFieldAfterARecursiveField`, `HcomConstructorSecondPlainFieldAtItsOwnType`, `HcomInfinitaryDomainBinderIsNoEarlierField` |
| N2, R9, K9 | | `reject/indexed-families/WrongIndex`; `reject/signatures/ConstructorOfAnotherSort`, `DataPhantomLevel`, `SortAtTwoParameters`, `LevelArgumentsInConversion` |
| N3, N4, R8 | *H1-accept-partly-applied-heads-eta* | `accept/hits/PartialApplicationEta`, `Torus`; `reject/hits/PathConstructorWithoutParameters`, `PathConstructorLevelArity` |
| N5, R11 | N5-N6-accept-ends-meet, N5-reject-constant-line-is-not-the-argument; *R11a (parameters respelled along the line)* | `reject/indexed-families/FcoeVaryingParameters`, `FcoeAtPlainSort` |
| N6, R12 | N5-N6-accept-ends-meet; *R12a (a parameter a redex)* | `reject/theory/R12TheLineIsNoRedex`, `reject/indexed-families/TcoeAtPlainSort`, `TcoeLineFullyApplied`, `TcoeIndexArity` |
| N7, `Meth`, 19.2 | E1-E2-E3-accept-higher (method types written by hand, with no face, one face, two faces); *N7-accept-methods-in-the-order-of-the-constructors-sorts-interleaved, N7-reject-methods-grouped-by-sort; B5g (B5's reading, two tubes, a generic end), B6g, B6h (B6's reading from a generic start, and a near miss refused)* | B1, B4: `accept/hits/InfinitaryFace`. B3: `accept/hits/Torus`. B5: `accept/hits/GlobularTorus`. B6: `accept/indexed-families/FcoeInBoundary`. Several sorts: `accept/indexed-families/TreeForest`. κ: `accept/indexed-families/JLargeMotive`. `reject/hits/OneSidedWrongMethod`, `reject/eliminators/WrongMethod` |
| E1, E2, E3 | E1-E2-E3-accept-higher, E3-reject-plain, E1-accept-infinitary-indexed (`act` under two binders, at an index), MX-accept-eliminators-of-two-sorts; *E2f (the eliminator on a composite face is its dependent reading), E3m (at the unindexed sort of a mixed declaration)* | |
| E4 | E4-accept-generic | `accept/indexed-families/EliminatorOnAnFcoe` |
| levels (N1, `Mot`, `Meth`, S3, D7) | LV-accept-levels (level parameters; a declared level above the fields'; `⊔`; G1, G8, E1 at level parameters; `Mot` at `u ⊔ (k + 1)` and `cons`'s `Meth` at `u ⊔ k`), LV-reject-former-at-another-level, LV-reject-field-above-the-join | |
| G1 | G1-accept-generic (five fields: external, recursive, dependent, plain, infinitary; two tubes), G1-accept-mutual, G1-accept-no-tube, G1-reject-no-tube-is-not-the-cap, G1-reject-com-at-an-hcom-mark; *G1d (the tube a constructor only under each disjunct), G1p (the projections by `elim` with defaults)* | `accept/kan-data/HcomDependentField` |
| G2 | G2-reject-hcom-of-constructors-at-a-HIT, MX-reject-hcom-goes-under-no-constructor-in-a-mixed-declaration | |
| G3 | G3-accept-closed (also with a level parameter and a path constructor), G3-reject-parameterless-with-an-index; *X13 (a closed mutual declaration with a path constructor)* | |
| G4 | G4-accept-generic (two indices, the second over the first) | `accept/indexed-families/CoeAtAnIndexedFamilyIsFcoeOfTcoe` |
| G5, G6 | G6-accept-indexed, G6-accept-higher-with-parameters, G6-reject-plain, MX-accept-coe-at-the-unindexed-sort-of-a-mixed-declaration | |
| G7 | G7-accept | |
| G8 | G8-accept-plain-with-parameters, G8-accept-higher-with-parameters (two faces; no face; one face), G8-accept-indexed-point, G8-accept-indexed-path, G8-reject-free-end-is-not-the-rebuilt-constructor; *G8d (a diagonal face at generic dimensions)* | `accept/indexed-families/TcoeOfAPathConstructorCarriesItsIndexOnToTheEnd` |

**Seventeen absences, each refused by both checkers.** The writer's six: E3-reject-plain, G6-reject-plain, G1-reject-no-tube-is-not-the-cap, G2-reject-hcom-of-constructors-at-a-HIT, G3-reject-parameterless-with-an-index, N5-reject-constant-line-is-not-the-argument. Eleven written to break the rows: *X01* `coe` along a constant line at `List A` on a variable; *X02* `tcoe` along constant parameters; *X03* two `fcoe` compose; *X11* `fcoe` there and back; *X04* `hcom` with a tube against `hcom` without; *X06* `elim` with the constructors as methods is the identity; *X07* `hcom` of one variable at ℕ; *X08* `fcoe` goes through `hcom`; *X09* η at a data type with one constructor; *X10* `elim` goes through a stuck `coe`; *X12* `coe` at the unindexed sort of a PARAMETERLESS mixed declaration is the identity.

**The code was also read for rules without a row.** Every computation and comparison rule about data that was found in the kernel's `eval.rs`, `conv.rs`, `check.rs`, `data.rs` and in the reference has its row. Conversion at data is congruence only, but for what K10 lists.

**Committed.** Fixtures were made of a part of these programs and of those of `theory-universe.md`: `fixtures/accept/theory/` and `fixtures/reject/theory/`, one definition a file (so some programs were split), named by the rows they hold. Six programs did not hold what their names said. Five were written again (G1d, X10, the β-redex in a face, `Equiv` at two levels, `hcom` in a mixed declaration), and one was renamed (B6h). Where a name in the table above differs from a fixture's, the fixture is the one to trust. `theory-index.md` has the table from row to fixture.

**Not tested.**
- K7, K8, K9 and K10 as general statements. Only instances are run.
- That the equations listed are ALL the equations. Seventeen absences are run and the code was read for more. Conversion could still equate more than the rows say somewhere else.
- Anything that erasure drops: levels on entries, `tm`, `out_s`, `lam` and `app`, which product. A raw program cannot see them.
