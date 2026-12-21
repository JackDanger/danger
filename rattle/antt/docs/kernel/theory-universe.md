# The theory of AnTT: the Kan operations at V types and at composites

*Sections 15 and 16 of AnTT's theory. `theory.md` has sections 0 to 13 and says how the tables are read; `theory-data.md` has sections 14 and 17 to 23. Pointed at from `theory.md`: section 0, rows C5, P6 and P7, departures D11 and D13.*

*What this file is.* `coe` and `hcom` at V types and at formal composites, as equations between annotated terms. It says in `theory.md`'s own terms what `universe.md` says on raw terms. Rows: EQ1 to EQ3, HV1 to HV3, HU1, HU2. After the two sections come four appendices: the tests, rows P5 to P7 against both checkers, the differences found, and what could not be tested.

*How it was checked.* Every cited page of Angiuli's thesis was opened as an image, every display type-checked on paper, and 16.2 attacked with programs: no display was found wrong. (`theory.md`, section 0, says what "both checkers" are.)

*Tags. [RUN]: a program gave it on both checkers: the kernel and the reference checker. [READ]: the code or document named was read. [ARGUED]: reasoning that no program checked. About a source: [IMAGE] the page image was opened; [SECOND-HAND] taken from a note of ours without opening the source. "App. B" and "Fig. 4.2" are in Angiuli's thesis (CMU-CS-19-127); its PDF page is the printed page plus 8.*

## 15. V types: the equivalence structure and the Kan operations

### 15.0 How the displays of 15 and 16 are read

**One level.** Every type, `coe` and `hcom` in 15 and 16 is at one level ℓ. There is one exception: the composite former is `hcom_{ℓ+1}` at `Type ℓ` (P7). So the displays leave ℓ out.

*Where the kernel forgets the level*. A value of V knows no level, and neither conversion nor the evaluator can infer one (R6 is the checker's). Two things follow. Both are of one kind: what the operational implementation may forget that is truly there.
- **Conversion compares two V types' equivalences at `Equiv{0} A B`, whatever ℓ** (the kernel's map, at this row). The congruence of V asks `e = e′ : tm(Equiv{ℓ}(A)(B))`, and the checker typed both there. For ℓ ≠ 0 the type that DIRECTS the comparison is the value of no accepted form. It answers as the rule does all the same [ARGUED; READ by two readers, the second through every step of conversion that uses a directing type]:
  1. In the RAW text of the three definitions the level parameter stands in the bodies only as the level argument of the two references inside `Equiv`'s. (The annotated rows EQ2 and EQ3 print ℓ at their Π as well. Raw text has no such place: R6.) So the raw `Equiv{ℓ} A B` with its three definitions unfolded is one and the same raw record for every ℓ. (The references themselves stay folded, at level 0, in the value.)
  2. By EQ1 to EQ3 and the η rules of P1, P3 and P4, `e = e′ : Equiv{ℓ}(A)(B)` holds exactly when finitely many equations hold at A and at B, under fresh variables of A, of B, of the fiber and of 𝕀. No level is written in them but A's and B's own, which the two values bring with them.
  3. The kernel's conversion unfolds a directing type at the head, takes its rule from the former, hands the parts on, and reads no level off it. (A fresh variable keeps the part that is its type, and the evaluator takes a path's ends from there. It reads no level either.) (It does read one at a data former or a declared record's. None here is made from `Equiv`'s own level.) No field's type is a universe or a Π into one.
  4. So, directed by `Equiv{0} A B`, it decides those same equations.

  *What holds it:* one test of acceptances (five definitions at levels 1 and 2), a refused fixture at a level parameter (`fixtures/reject/theory/P6VTypesWithOtherEquivalences`), and two more with an accepted twin at level 1 (`fixtures/reject/universe/VTypesAtLevelOne…`). There is also a run: a mutant that picks another level in the CHECKER, in a shortcut since deleted, passed 84 test programs, and no verdict sees which level is picked. *What leans on it:* K10's omission at `vproj` ("Injectivity in e is essential"). *Owed:* (V1) of K6 has to allow a directing value at a wrong level, or a proof of K5 has to be rid of it.
- **The Kan rules at V and at composites are evaluated under the EMPTY level environment** (the kernel's map, at this row). HV1 to HV3 and HU1 are bodies of the built-in prelude. Their value is what ℓ would give [ARGUED, READ]:
  1. Evaluation reads the level environment at six raw forms only (`Type ℓ`, and a reference, a data former, an eliminator, a path constructor or a record former at level arguments), and never enters the type of a `let` or a `the`.
  2. Outside such types the four bodies hold none of the six.
  3. So their value is the same under every level environment.
  4. Had one been missed, reading a level parameter in the empty environment is a panic in every build: no answer, never a wrong one.

  *What holds it:* a unit test of `prelude.rs` over the four bodies, whose text is a constant. It looks for all six, the path constructor too. A second test holds its function to them.

**Under a face.** "t under φ" means `Γ, [φ] ⊢ t`. A letter that is defined under φ is used only in a position that stands under φ: inside `[φ] ↦`, or in a tube whose face entails φ.

**Partial elements.** An element a of `{φ}J` is used as `a(*)`, under φ. A term t under φ is made into one as `[φ] ↦ t` (J5).

**Abbreviations.** Each expands to the middle column. The parameters of an `in_s` or `out_s` (ℓ, A, φ, a: section 6) are those of the extent in the last column. That extent is printed up to equality of forms ("One term, two spellings of its extent", below).

| written | stands for | lies in; the extent gone through |
|---|---|---|
| `f(a)`, where f is an element of `tm(Π …)` | `app(f)(a)` (section 8). Where the head is an element of a framework product (`A(*)`, `B(z)`, `e(z)(*)`) the brackets are the framework's own application (section 2). Where it is a letter that a display defines with a parameter (`O(w)`, `N(w, z)`, `σ(x)`) they put the argument for that parameter | |
| `t.0`, `t.1` | P3's projections at the labels `0` and `1` | |
| `(a, b)` | `rec(0 = a, 1 = b)` (P3) | |
| `A → B` | `Π_{ℓ,ℓ}(A, _ ↦ B)` | `tp_ℓ` |
| `(x : A) × B` | `Rec_{ℓ,ℓ}(0 : A, 1 : x ↦ B)`, where x stands for the field `0` in B | `tp_ℓ` |
| `Path(A; a, b)` | `Ext^1_ℓ(A′; φ′ ↦ u′)` with `A′(i) = A`, `φ′(i) = ∂i`, `u′(i) = [∂i] ↦ [i = 0 ↦ a ∣ i = 1 ↦ b]` (P4) | `tp_ℓ` |
| `⟨i⟩ t` | `elam(i ↦ in_s(t))` | P4's extent |
| `p @ r` | `out_s(eapp(p)(r))` (section 8) | P4's extent |
| `{J ∣ φ₁ ↪ a₁, …, φₙ ↪ aₙ}` | `{J ∣ φ ↪ [φ] ↦ [φ₁ ↦ a₁ ∣ … ∣ φₙ ↦ aₙ]}` with `φ = φ₁ ∨ … ∨ φₙ`. It presupposes `aₖ = aₗ` under `φₖ ∧ φₗ`. P6 and P7 already write extents so. Where ONE face is printed there is no split: `{J ∣ φ ↪ a}` is J6's own form at `[φ] ↦ a`, or at a itself where a is a partial element (H1's `a(s)`). The row at n = 1, a split of one branch, gives an equal form: `[φ ↦ a] = a` under φ (L2), so the partial elements are equal (F6), and the extents (J8 (d)). So where the number of faces is a parameter (P4's `u = [φₕ ↦ uₕ]`; 19.4's case for a path constructor) the split may stand at every number, one among them | a form (J6) |
| `coe^{r⇝s}_{z.A} t` | `out_s(coe_ℓ(z ↦ A)(r)(s)(t))` | `tm(A[s/z])`; `{tm(A[s/z]) ∣ r = s ↪ t}` (H2) |
| `hcom^{r⇝s}_A ⟨φ₁ ↦ z.t₁ ∣ … ∣ φₙ ↦ z.tₙ⟩ t₀` | `out_s(hcom_ℓ(A)(r)(s)(φ)(a))` with `φ = φ₁ ∨ … ∨ φₙ` (⊥ when n = 0) and `a = z ↦ [z = r ∨ φ] ↦ [z = r ↦ t₀ ∣ φ₁ ↦ t₁ ∣ … ∣ φₙ ↦ tₙ]` (H1) | `tm(A)`; `{tm(A) ∣ r = s ∨ φ ↪ a(s)}` (H1) |
| `com^{r⇝s}_{z.A} ⟨φₖ ↦ z.tₖ⟩ t₀` | `hcom^{r⇝s}_{A[s/z]} ⟨φₖ ↦ z. coe^{z⇝s}_{z.A} tₖ⟩ (coe^{r⇝s}_{z.A} t₀)` (H3) | `tm(A[s/z])` |

**V data.** `𝐕 = (x, A, B, e)` is *V data* over Γ when `x : 𝕀`, `A : {x = 0}tp_ℓ`, `B : tp_ℓ` and `e : {x = 0}tm(Equiv{ℓ}(A(*))(B))`. These are P6's premises, with P6's r written x, so that r and s are free for the operation's own ends.

**Composite data.** `𝐅 = (s, s′, φ, A, B)` is *composite data* over Γ when `s, s′ : 𝕀`, `φ : 𝔽`, `A : tp_ℓ`, `B : (z : 𝕀) ⇒ {φ}tp_ℓ`, and `B(s)(*) = A : tp_ℓ` under φ. These are P7's premises, with P7's r, s, i written s, s′, z, as the two Kan rules of App. B p. 164 write them [IMAGE]. So r and r′ are free for the operation's own ends. *As a closed telescope,* A and B are ONE partial element `a : (z : 𝕀) ⇒ {z = s ∨ φ}tp_ℓ`, as in H1: `A = a(s)(*)`, and `B(z)(*) = a(z)(*)` under φ. So no telescope of `box`, `cap`, HU1 or HU2 holds the equation `B(s)(*) = A`. (20.1 does the same for data.)

| written | stands for | lies in; the extents gone through |
|---|---|---|
| `∣𝐕∣` | `out_s(V_ℓ(x, A, B, e))` | `tp_ℓ`; `{tp_ℓ ∣ x = 0 ↪ A(*), x = 1 ↪ B}`, where `tp_ℓ` is `tm_{ℓ+1}(Type ℓ)` (T4) |
| `vin_𝐕(u, v)`, for `u : tm(A(*))` under x = 0, `v : tm(B)`, and `v = e(*).0(u)` under x = 0 | `out_s(vin_ℓ(x, A, B, e, [x = 0] ↦ u, in_s(v)))` | `tm∣𝐕∣`; in_s at `{tm(B) ∣ x = 0 ↪ e(*).0(u)}`, out_s at `{tm∣𝐕∣ ∣ x = 0 ↪ u, x = 1 ↪ v}` |
| `vproj_𝐕(t)`, for `t : tm∣𝐕∣` | `out_s(vproj_ℓ(x, A, B, e, t))` | `tm(B)`; `{tm(B) ∣ x = 0 ↪ e(*).0(t), x = 1 ↪ t}` |
| `∣𝐅∣` | `out_s(hcom_{ℓ+1}(Type ℓ)(s)(s′)(φ)(z ↦ [z = s ∨ φ] ↦ [z = s ↦ A ∣ φ ↦ B(z)(*)]))` | `tp_ℓ`; `{tp_ℓ ∣ s = s′ ↪ A, φ ↪ B(s′)(*)}` |
| `box_𝐅(u, u₀)`, for `u : tm(B(s′)(*))` under φ, `u₀ : tm(A)`, and `u₀ = coe^{s′⇝s}_{z.B(z)(*)} u` under φ | `out_s(box_ℓ(s, s′, φ, A, B, [φ] ↦ u, in_s(u₀)))` | `tm∣𝐅∣`; in_s at `{tm(A) ∣ φ ↪ coe^{s′⇝s}_{z.B(z)(*)} u}`, out_s at `{tm∣𝐅∣ ∣ s = s′ ↪ u₀, φ ↪ u}` |
| `cap_𝐅(t)`, for `t : tm∣𝐅∣` | `out_s(cap_ℓ(s, s′, φ, A, B, t))` | `tm(A)`; `{tm(A) ∣ s = s′ ↪ t, φ ↪ coe^{s′⇝s}_{z.B(z)(*)} t}` |

**`vin` and `box` at any element of the extent.** The last argument of the constant `vin_ℓ` is any element w of `{tm(B) ∣ x = 0 ↪ e(*).0(u(*))}`, where u is the partial element. Then `vin_ℓ(x, A, B, e, u, w)` lies in `{tm∣𝐕∣ ∣ x = 0 ↪ u(*), x = 1 ↪ out_s(w)}`. The last argument of `box_ℓ` is any element w₀ of `{tm(A) ∣ φ ↪ coe^{s′⇝s}_{z.B(z)(*)} u(*)}`. Then `box_ℓ(s, s′, φ, A, B, u, w₀)` lies in `{tm∣𝐅∣ ∣ s = s′ ↪ out_s(w₀), φ ↪ u(*)}`. P6 and P7 print the bare v and u₀ at those faces. Only the `out_s` types there. The face asks for an element of `tm(B)`, or of `tm(A)`, and J8 has no rule between an extent and a `tm`. So the two are not equal forms, except under ⊥ [ARGUED]. The rows of `vin_𝐕` and `box_𝐅` are these at the partial elements `[x = 0] ↦ u` and `[φ] ↦ u` and at `w = in_s(v)`, `w₀ = in_s(u₀)`, with `([x = 0] ↦ u)(*) = u` (J5) and `out_s(in_s(v)) = v` (J6). They lose nothing: every partial element is `[φ] ↦` of its `(*)` (J5), and `w = in_s(out_s(w))` (J6).

**P6's and P7's four equations in this notation.** As printed, the two sides of P6's β lie in two different extents. The equations are between the elements that `out_s` gives.

| P6, P7 write | in full |
|---|---|
| `vproj(vin(u, v)) = v` | `vproj_𝐕(vin_𝐕(u, v)) = v : tm(B)` |
| `t = vin(t, vproj(t))` | `t = vin_𝐕(t, vproj_𝐕(t)) : tm∣𝐕∣` |
| `cap(box(u, u₀)) = u₀` | `cap_𝐅(box_𝐅(u, u₀)) = u₀ : tm(A)` |
| `t = box(t, cap(t))` | `t = box_𝐅(t, cap_𝐅(t)) : tm∣𝐅∣` |

**Conversion is silent.** Under x = 0, `∣𝐕∣ = A(*)`, so `tm∣𝐕∣ = tm(A(*))` (J8 (b)), and an element of one is an element of the other. Likewise `∣𝐕∣ = B` under x = 1, `∣𝐅∣ = A` under s = s′, and `∣𝐅∣ = B(s′)(*)` under φ. The displays use this without saying so.

**One term, two spellings of its extent.** `∣𝐅∣` is an instance of the row of `hcom`: at ℓ + 1, with `Type ℓ`, s, s′ for that row's A, r, s, one tube `φ ↦ z.B(z)(*)`, and 𝐅's A for its t₀. That row gives it the extent `{tm_{ℓ+1}(Type ℓ) ∣ s = s′ ∨ φ ↪ a(s′)}` (H1). Its own row prints `{tp_ℓ ∣ s = s′ ↪ A, φ ↪ B(s′)(*)}` (P7). They are equal forms. `tp_ℓ` stands for `tm_{ℓ+1}(Type ℓ)`, as at `∣𝐕∣`. `a(s′) = [s′ = s ∨ φ] ↦ [s′ = s ↦ A ∣ φ ↦ B(s′)(*)]` (β of J3). `(s′ = s) = (s = s′) : 𝔽` (C4, C3). H1's own extent leans on that already: `a(s)` is an element of `{s = r ∨ φ}tm(A)`. Under `s = s′ ∨ φ` the two splits are equal under each face, so they are equal (L2). So are the two partial elements, by F6 twice: under the binder, and in the cofibration that `[…] ↦` carries (J9, equals for equals at 𝔽). Then J8 (d). A, φ and a are ARGUMENTS of `in_s` and `out_s`, and only ℓ is an index. So the `out_s` at the one extent is the `out_s` at the other (J9, equals for equals), and either may be taken. The same holds wherever the last column prints an extent more shortly than the constant's own form gives it: at `vin_𝐕`, u for `([x = 0] ↦ u)(*)` (β of J5) and v for `out_s(in_s(v))` (β of J6); likewise at `box_𝐅`.

**Erasure.** Each display erases (9.3) to a raw term in this way. Write an argument that is a partial element a as `[φ] ↦ a(*)` (η of J5). Drop ℓ, `tm`, `app`, `lam`, and the `in_s` and `out_s` of the two tables. Drop `[x = 0] ↦` and `[φ] ↦` at the arguments of `V`, `vin`, `vproj`, `box`, `cap` and at tubes. Write `[]` in each dead position. The tests below compare that raw term with the raw left side.

### 15.1 The equivalence structure

Three definitions (Δ1), each with one level parameter. They are the first three of every table. The kernel's names are `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv`.

| # | constant | its form | its body |
|---|---|---|---|
| EQ1 | `Fiber{ℓ}` | `tm_{ℓ+1}(Π_{ℓ+1,ℓ+1}(Type ℓ, A ↦ Π_{ℓ+1,ℓ+1}(Type ℓ, B ↦ Π_{ℓ,ℓ+1}(A → B, f ↦ Π_{ℓ,ℓ+1}(B, b ↦ Type ℓ)))))` | `lam(A ↦ lam(B ↦ lam(f ↦ lam(b ↦ (a : A) × Path(B; f(a), b)))))` |
| EQ2 | `IsContr{ℓ}` | `tm_{ℓ+1}(Π_{ℓ+1,ℓ+1}(Type ℓ, C ↦ Type ℓ))` | `lam(C ↦ (c : C) × Π_{ℓ,ℓ}(C, c′ ↦ Path(C; c′, c)))` |
| EQ3 | `Equiv{ℓ}` | `tm_{ℓ+1}(Π_{ℓ+1,ℓ+1}(Type ℓ, A ↦ Π_{ℓ+1,ℓ+1}(Type ℓ, B ↦ Type ℓ)))` | `lam(A ↦ lam(B ↦ (f : A → B) × Π_{ℓ,ℓ}(B, b ↦ IsContr{ℓ}(Fiber{ℓ}(A)(B)(f)(b)))))` |

- **Levels.** `Type ℓ : tp_{ℓ+1}` (T4), and `ℓ ⊔ (ℓ + 1) = ℓ + 1`. A variable `A : tm_{ℓ+1}(Type ℓ)` is an element of `tp_ℓ` (T4), so it stands as a type with nothing written. Every record, Π and `Path` in the three bodies is at ℓ. So A, B, the fiber and the equivalence all sit at the one level ℓ.
- **By δ and β:** `Fiber{ℓ}(A)(B)(f)(b) = (a : A) × Path(B; f(a), b) : tp_ℓ`, and likewise for the other two. So an element of `tm(Equiv{ℓ}(A)(B))` has projections `.0` and `.1` (J8 (b)).
- **The records are structural** (P3), with the labels `0` and `1`. So an equivalence built from any record of that shape is an element of `tm(Equiv{ℓ}(A)(B))`.
- **The contraction goes to the center:** `Path(C; c′, c)` (D17).
- *Source.* App. B p. 163 prints `isContr(C) := (c:C) × ((c′:C) → Path_{_.C}(c′, c))` and `Equiv(A, B) := (f:A → B) × ((b:B) → isContr((a:A) × Path_{_.B}(f a, b)))` [IMAGE]. It has no name for the fiber. Its V rule has A and B at one level i [IMAGE]. App. B is cumulative: from `A type_i` and i < j it gives `A type_j` (p. 159 [IMAGE]). AnTT is not (D5).
- *Test.* `EQ/`, 10 texts [RUN]. The three constants have the forms above. Each applied constant equals its body. The labels are `0` and `1`. Both checkers refuse: the contraction turned round; A and B at two levels; `Equiv{ℓ}(A)(B)` at ℓ + 1.

### 15.2 `hcom` at V

**HV1.** Given V data `𝐕 = (x, A, B, e)`; `r, s : 𝕀`; `φ : 𝔽`; `t₀ : tm∣𝐕∣`; and `Γ, z : 𝕀, [φ] ⊢ t : tm∣𝐕∣` with `t[r/z] = t₀` under φ.

```
O(w) := hcom^{r⇝w}_{A(*)} ⟨φ ↦ z.t⟩ t₀                                          : tm(A(*))      under x = 0,  for w : 𝕀

HV1     hcom^{r⇝s}_{∣𝐕∣} ⟨φ ↦ z.t⟩ t₀
      = vin_𝐕( O(s),
               hcom^{r⇝s}_B ⟨ φ     ↦ z. vproj_𝐕(t)
                            ∣ x = 0 ↦ w. e(*).0(O(w))
                            ∣ x = 1 ↦ w. hcom^{r⇝w}_B ⟨φ ↦ z.t⟩ t₀ ⟩
                            (vproj_𝐕(t₀)) )                                      : tm∣𝐕∣
```

*Why it is typed.*
- Under x = 0, t and t₀ are elements of `tm(A(*))`. Under x = 1 they are elements of `tm(B)`.
- Each tube of the outer `hcom` is the cap at its start. On φ: `vproj_𝐕(t[r/z]) = vproj_𝐕(t₀)`. On x = 0: `e(*).0(O(r)) = e(*).0(t₀) = vproj_𝐕(t₀)` (H5; P6's boundary of `vproj`). On x = 1: `hcom^{r⇝r} … = t₀ = vproj_𝐕(t₀)`.
- The tubes agree where two faces hold. Under φ, `O(w) = t[w/z]` and the x = 1 tube is `t[w/z]` (H5), and `vproj_𝐕` of that is `e(*).0` of it, or it.
- `vin`'s premise: under x = 0 the second argument is its own x = 0 tube at s, which is `e(*).0(O(s))`.

*What the right side is on each face.*

| on | it is | by |
|---|---|---|
| r = s | `t₀` | H5 twice, then P6's η |
| φ | `t[s/z]` | H5 twice, then P6's η |
| x = 0 | `hcom^{r⇝s}_{A(*)} ⟨φ ↦ z.t⟩ t₀` | `vin`'s boundary |
| x = 1 | `hcom^{r⇝s}_B ⟨φ ↦ z.t⟩ t₀` | `vin`'s boundary, then the x = 1 tube (H5) |

The first two are what H1's extent asks. The last two are owed to P6: where `∣𝐕∣` equals `A(*)` or B, the left side IS the `hcom` there.

*Side condition.* None. x is any dimension over Γ, 0 and 1 included.
*Several faces.* A raw `hcom` with faces `φ₁, …, φₙ` is H1's reading: `φ = φ₁ ∨ … ∨ φₙ`, `t = [φₖ ↦ tₖ]`.
*Source.* App. B p. 163, the last rule of the V group: `Õ[y]`, `T̃`, `H̃`. Every end, face, cap and binder is the print's; its letters r′, M, Nᵢ, ξᵢ, y are s, t₀, t, φ, z or w here [IMAGE]. Fig. 4.2 p. 80 has the same, with `Vproj` taking `fst(E)` [IMAGE]. No departure.
*Test.* `HV1/`, 21 texts; `OWES/HV1-*`, 4 texts. All accepted by both [RUN].

### 15.3 `coe` at V

There are two rows, by the shape of the line.

**HV2. Across: the V type's dimension does not vary along the line.** Given `x, r, s : 𝕀` over Γ; `A : (z : 𝕀) ⇒ {x = 0}tp_ℓ`; `B : (z : 𝕀) ⇒ tp_ℓ`; `e : (z : 𝕀) ⇒ {x = 0}tm(Equiv{ℓ}(A(z)(*))(B(z)))`. Write `𝐕(z) = (x, A(z), B(z), e(z))`. Given `u : tm∣𝐕(r)∣`.

```
HV2     coe^{r⇝s}_{z.∣𝐕(z)∣} u
      = vin_{𝐕(s)}( coe^{r⇝s}_{z.A(z)(*)} u,
                    com^{r⇝s}_{z.B(z)} ⟨ x = 0 ↦ z. e(z)(*).0(coe^{r⇝z}_{z.A(z)(*)} u)
                                       ∣ x = 1 ↦ z. coe^{r⇝z}_{z.B(z)} u ⟩
                                       (vproj_{𝐕(r)}(u)) )                       : tm∣𝐕(s)∣
```

(In `coe^{r⇝z}_{z.A(z)(*)}` the subscript's z is the line's own binder. The superscript's z is the tube's.)

*Why it is typed.* Under x = 0, `u : tm(A(r)(*))`. Under x = 1, `u : tm(B(r))`. At z = r the tubes are `e(r)(*).0(u)` and u, which is what `vproj_{𝐕(r)}(u)` is there. `vin`'s premise: under x = 0 the `com` is its x = 0 tube at s.

| on | the right side is | by |
|---|---|---|
| r = s | u | H5, then P6's η |
| x = 0 | `coe^{r⇝s}_{z.A(z)(*)} u` | `vin`'s boundary |
| x = 1 | `coe^{r⇝s}_{z.B(z)} u` | `vin`'s boundary, then the x = 1 tube |

*Source.* App. B p. 163: `T̃`, `C̃`, with every end, face, cap and binder as printed [IMAGE]. (App. B prints the rule with no premise `x ≠ y`: it omits the premises of its equational rules, p. 158.) Fig. 4.2 p. 80 has the same, with the premise `x ≠ y` [IMAGE]. `com` is App. B p. 159's equation [IMAGE], which is H3. No departure.
*Test.* `HV2/`, 14 texts; `OWES/HV2-*`, 3 texts. All accepted by both [RUN].

**HV3. Along: the V type's dimension is the line's variable.** Given `r, s : 𝕀`; `A : (x : 𝕀) ⇒ {x = 0}tp_ℓ`; `B : (x : 𝕀) ⇒ tp_ℓ`; `e : (x : 𝕀) ⇒ {x = 0}tm(Equiv{ℓ}(A(x)(*))(B(x)))`. Write `𝐕(x) = (x, A(x), B(x), e(x))`. Given `u : tm∣𝐕(r)∣`.

```
N  := coe^{r⇝s}_{x.B(x)} (vproj_{𝐕(r)}(u))                                       : tm(B(s))
Fb := Fiber{ℓ}(A(s)(*))(B(s))(e(s)(*).0)(N)                                      : tp_ℓ               under s = 0
C  := e(s)(*).1(N)                                                               : tm(IsContr{ℓ}(Fb)) under s = 0
q  := (u, ⟨_⟩ N)                                                                 : tm(Fb)             under s = 0 ∧ r = 0
O  := hcom^{1⇝0}_{Fb} ⟨ r = 0 ↦ y. C.1(q) @ y ∣ r = 1 ↦ _. C.0 ⟩ (C.0)           : tm(Fb)             under s = 0
P  := hcom^{1⇝s}_{B(s)} ⟨ r = 0 ↦ _. N ∣ r = s ↦ _. N ∣ s = 0 ↦ y. O.1 @ y ⟩ N   : tm(B(s))

HV3     coe^{r⇝s}_{x.∣𝐕(x)∣} u  =  vin_{𝐕(s)}(O.0, P)                            : tm∣𝐕(s)∣
```

*Why it is typed.*
- `q`. Under s = 0 ∧ r = 0, r and s are one dimension (C4). So `u : tm(A(s)(*))`, and `N = vproj_{𝐕(r)}(u) = e(s)(*).0(u)` (H5; P6). So `⟨_⟩ N : tm(Path(B(s); e(s)(*).0(u), N))`.
- `O`. `C.1(q) : tm(Path(Fb; q, C.0))` by EQ2. At y = 1 it is `C.0`, the cap. The faces r = 0 and r = 1 never hold together.
- `P`. `O.1 : tm(Path(B(s); e(s)(*).0(O.0), N))` by EQ1. At y = 1 it is N, the cap. Under s = 0 ∧ r = 0, `O = C.1(q) @ 0 = q` (H5), so `O.1 @ y = N`, which is what the other two tubes are.
- `vin`'s premise. Under s = 0, P is its s = 0 tube at 0: `O.1 @ 0 = e(s)(*).0(O.0)`.
- Only `A(0)(*)` and `e(0)(*)` matter. `A(r)`, `e(r)` are used under r = 0, and `A(s)`, `e(s)` under s = 0.

| on | the right side is | by |
|---|---|---|
| r = s | u | `P = N = vproj_{𝐕(r)}(u)` (the r = s tube; H5). Under s = 0, `O.0 = q.0 = u`. Then P6's η |
| s = 1 | `N` | `vin`'s boundary; `P = hcom^{1⇝1} … = N` |
| s = 0 | `O.0` | `vin`'s boundary |
| r = 0 ∧ s = 1 | `coe^{0⇝1}_{x.B(x)} (e(0)(*).0(u))` | the row s = 1, and `vproj`'s boundary |
| r = 1 ∧ s = 0 | `(e(0)(*).1(coe^{1⇝0}_{x.B(x)} u)).0.0` | the row s = 0, and O's r = 1 tube |
| r = 0 | its `vproj_{𝐕(s)}` is N | P's r = 0 tube |

Only the first is asked by H2's extent. The line `x ↦ ∣𝐕(x)∣` is a V type at every x, so nothing is owed to P6's boundary here. The row r = 0 ∧ s = 1 is the form of uaβ that AnTT has. Even where B is constant it is not `e(0)(*).0(u)` itself: `coe` along a constant line is not the identity (`NOREG/`, 2 texts, refused by both [RUN]).

*Source, and where antt leaves the print.* The letters are App. B's.

| | O | P | the point of the fiber |
|---|---|---|---|
| App. B p. 163 [IMAGE] | `hcom^{1⇝0}_F̃(fst(C̃); r = 0 ↪ z.(…)@z)`: the face r = 0 alone | `hcom^{1⇝0}_{B⟨r′/x⟩}(Ñ; r′ = 0 ↪ z.snd(Õ)@z, r = r′ ↪ _.Vproj_r(M, E⟨r/x⟩))` | `⟨M, ⟨_⟩(fst(E⟨0/x⟩) M)⟩` |
| Fig. 4.2 p. 80 [IMAGE] | adds `r = 1 ↪ _.fst(C)` | adds `r′ = 1 ↪ _.N` | the same |
| AnTT (HV3) = redtt, `Val.ml:794-804`, `:814-817` [READ by two] | Fig. 4.2's | from 1 to **s**, with the faces r = 0, r = s, s = 0 | `(u, ⟨_⟩ N)`, equal to the print's where it is used |
| Mörtberg, "Investigations into Cartesian cubical type theory" (2018), §5.1.2 p. 10 [IMAGE] | App. B's | Fig. 4.2's | `(u, ⟨_⟩ P)`, his P being N |
| cooltt, `TermBuilder.ml:530-597` [READ by two] | App. B's one face (written r = r′, under r′ = 0), from 0 to 1: its contraction runs from the center | from 1 to **s**, with the faces r = s, s = 0 | |

- *Why AnTT leaves the prints.* `universe.md` ("Coercion at V") records the reason. Composing from 1 to **s** makes P equal to N at s = 1 with no face for it (`hcom^{1⇝1}`). So `coe^{0⇝1}` along the line `x ↦ ∣(x, A, B, e)∣` (`universe.md`'s `ua e`) computes to `coe^{0⇝1}_{_.B}(e.0(u))`, the row r = 0 ∧ s = 1 above, and Angiuli's `uaβ` (Thm 4.105, a path) typechecks as written. App. B's print wraps one more, empty, composition around that. Fig. 4.2 reaches the same at those ends by its added face `r′ = 1`. Between Fig. 4.2's P and this one no reason is recorded. It is redtt's, letter for letter. It is not cooltt's: cooltt has ONE rule for every V line, with `∀k. σ(k) = 0` as a cofibration, and along the V's own dimension it comes to the row above. Whose word: ours. `universe.md` records it as a deviation from print.
- *The older texts go by cases on r, and each uniform rule keeps one of their end clauses.* CHTT III (arXiv 1712.01800) p. 8 has three stepping rules, for 0⇝r′, 1⇝r′ and y⇝r′. AFH (CSL 2018) p. 6:13 prints the first: "ua_β relies on coercion across an equivalence", `coe^{0⇝r′}_{x.V_x(A,B,E)}(M) ⟼ Vin_{r′}(M, coe^{0⇝r′}_{x.B}(app(fst(E⟨0/x⟩), M)))` [IMAGE, both]. HV3 at r = 0 is that clause: P's face r = 0 gives N, and there is no composition (the last row of the table of ends above). Fig. 4.2's and App. B's at r = 0 are not. Fig. 4.2's at r = 1 is CHTT III's clause for 1⇝r′, and HV3 at r = 1 is not [RUN, 8 texts, both checkers alike]. redtt says of CHTT III's rules: "the algorithm in Part III cannot be used here because we are working with open terms" (`Val.ml:718`). It cites nothing for its P.
- *All are path-equal inside AnTT.* For a right side `rhs(r, s)` that is u where r = s, `coe^{r⇝s}` of `⟨_⟩ u` along `z ↦ Path(∣𝐕(z)∣; coe^{r⇝z} u, rhs(r, z))` is a path from AnTT's `coe` to it, at generic ends [RUN for the two prints, both checkers].
- [RUN, `PRINT/`, 15 texts, both checkers alike.] All three right sides are typed at `tm∣𝐕(s)∣` and are u on r = s. At generic r and s neither print's is equal to AnTT's `coe`. Fig. 4.2's is equal to it wherever s is 0 or 1, for any r; it differs from 0 to s and from 1 to s at a variable s. App. B's is equal to it at none of those ends [RUN, `hv3/`, 37 texts]. What a change of filler would cost, by scratch builds, and how this one was taken: not given here.

*Test.* `HV3/`, 19 texts; `OWES/HV3-*`, 6 texts. All accepted by both [RUN].

### 15.4 Which of HV2 and HV3 applies

- **In the theory there is no condition on syntax.** HV2 and HV3 are equations with parameters, like every equation of section 8. HV2 speaks of the line `z ↦ ∣(x, A(z), B(z), e(z))∣`, where x is a parameter, so it is a dimension over Γ and cannot be the bound z. HV3 speaks of the line `x ↦ ∣(x, A(x), B(x), e(x))∣`. A line `L : 𝕀 → tp_ℓ` falls under a row when it EQUALS (F6) a line of that row's shape.
- **The two shapes are all there are** [ARGUED]. A dimension over `Γ, z : 𝕀` is z, 0, 1 or a variable of Γ: AnTT has no other dimension terms, and no split of dimensions (L4, D3). So every line `z ↦ ∣(ρ, …)∣` has ρ = z (HV3) or ρ over Γ (HV2).
- **At x = 0 and x = 1, HV2 says nothing new.** The line is then `z ↦ A(z)(*)` or `z ↦ B(z)`, and HV2's right side is `coe` along that line (the table under HV2). So HV2 cannot disagree there with the row for whatever type A or B is, HV3 included.
- **Can one line have both shapes otherwise?** Only if `∣(z, …)∣ = ∣(x, …)∣ : tp_ℓ` over `Γ, z : 𝕀` with x over Γ. If V is injective in its dimension, that needs `z = x`, which no consistent Γ gives. Injectivity of V is (I) of K0, which is not proved. If such a line existed, both equations would hold of it and the two right sides would be equal. That would be one more equation of the theory, not an ambiguity.
- **What the checkers do** [READ: `coe_v`; the reference checker]. They bring the line's body to a head form at a fresh variable. If it is a V type they compare its dimension with that variable. At an end the V type has already computed to A or B, so neither row is reached.
- *Test.* x identified with r or with s, by a hypothesis and by substitution: `HV2/under-x_r`, `under-x_s`, `at-xr`, `at-xs`. x at 0 and 1: `HV2/under-x_0`, `under-x_1`, `at-x0`, `at-x1`. All accepted by both [RUN]. That no line has both shapes cannot be tested.

## 16. Composites: the Kan operations

The notation is 15.0's.

### 16.1 `hcom` at a composite

**HU1.** Given composite data `𝐅 = (s, s′, φ, A, B)`; `r, r′ : 𝕀`; `ψ : 𝔽`; `t₀ : tm∣𝐅∣`; and `Γ, y : 𝕀, [ψ] ⊢ t : tm∣𝐅∣` with `t[r/y] = t₀` under ψ.

```
P(w) := hcom^{r⇝w}_{B(s′)(*)} ⟨ψ ↦ y.t⟩ t₀                                       : tm(B(s′)(*))   under φ,  for w : 𝕀
Q    := hcom^{r⇝r′}_A ⟨ ψ      ↦ y. cap_𝐅(t)
                      ∣ φ      ↦ w. coe^{s′⇝s}_{z.B(z)(*)} P(w)
                      ∣ s = s′ ↦ w. hcom^{r⇝w}_A ⟨ψ ↦ y.t⟩ t₀ ⟩
                      (cap_𝐅(t₀))                                                : tm(A)

HU1     hcom^{r⇝r′}_{∣𝐅∣} ⟨ψ ↦ y.t⟩ t₀  =  box_𝐅(P(r′), Q)                       : tm∣𝐅∣
```

*Why it is typed.*
- Under φ, t and t₀ are elements of `tm(B(s′)(*))`. Under s = s′ they are elements of `tm(A)`. `coe^{s′⇝s}_{z.B(z)(*)}` lands in `tm(B(s)(*))`, which is `tm(A)`.
- Each tube of Q is the cap at w = r (or y = r). On φ: `coe^{s′⇝s} P(r) = coe^{s′⇝s} t₀ = cap_𝐅(t₀)` (H5; P7's boundary of `cap`). On s = s′: `t₀ = cap_𝐅(t₀)`.
- The tubes agree where two faces hold. Under ψ, `P(w) = t[w/y]`, and `cap_𝐅` of it is `coe^{s′⇝s}` of it under φ, and is it under s = s′. Under φ ∧ s = s′, `coe^{s⇝s}` is the identity and `B(s′)(*) = A`.
- `box`'s premise: under φ, Q is its own φ tube at r′.

| on | the right side is | by |
|---|---|---|
| r = r′ | `t₀` | H5 twice, then P7's η |
| ψ | `t[r′/y]` | H5 twice, then P7's η |
| φ | `hcom^{r⇝r′}_{B(s′)(*)} ⟨ψ ↦ y.t⟩ t₀` | `box`'s boundary |
| s = s′ | `hcom^{r⇝r′}_A ⟨ψ ↦ y.t⟩ t₀` | `box`'s boundary, then Q's s = s′ tube |

The last two are owed to P7: there `∣𝐅∣` equals `B(s′)(*)` or A, and the left side IS that `hcom`.

*Side condition.* None.
*Source.* App. B p. 164, the last rule: `Õᵢ`, `P̃ⱼ[y]`, `T̃`, `Q̃`, `H̃` [IMAGE]. It writes families of faces `ξⱼ` and `rᵢ = r′ᵢ` where HU1 has one φ and one ψ. Fig. 4.2 p. 79 has the same, with the premises `s ≠ s′` and `sⱼ ≠ s′ⱼ` for all j [IMAGE]. No departure.
*Test.* `HU1/`, 20 texts; `OWES/HU1-*`, 4 texts. All accepted by both [RUN].

### 16.2 What `∀x.φ` means

HU2 needs, for a cofibration φ over `Γ, x : 𝕀`, the cofibration over Γ that says "φ holds at every x". The thesis has a constant for it (C5). AnTT has none (D13). Here it is an operation on expressions.

**Definition,** by recursion on the expression. No normal form and no context enter it.

```
∀x.⊤ = ⊤        ∀x.⊥ = ⊥        ∀x.α = α   (α a cofibration variable)
∀x.(φ ∧ ψ) = ∀x.φ ∧ ∀x.ψ        ∀x.(φ ∨ ψ) = ∀x.φ ∨ ∀x.ψ
∀x.(σ = σ′) =  ⊤         if σ and σ′ are one and the same dimension, x included
               σ = σ′    if x occurs in neither
               ⊥         if just one of them is x
```

On a conjunction it gives ⊥ as soon as one equation has x on just one side. Otherwise it gives the conjunction less its `x = x`. So, up to equality of cofibrations (C3), `∀x.φ` is the disjunction of those disjuncts of φ (section 0) in which x does not occur, an equation `ρ = ρ` never counting as an occurrence. That is C5's reading, and what both checkers compute.

**What holds of it.**
- (a) `Γ, [∀x.φ], x : 𝕀 ⊢ φ true`, by induction on φ. This is derivable, and it is all that the typing of HU2 uses.
- (b) It is the largest such. If ψ is over Γ and `Γ, [ψ], x : 𝕀 ⊢ φ true`, then `Γ, [ψ] ⊢ ∀x.φ true` [ARGUED]. First let Γ be conjunctive. Take a disjunct c of ψ that is consistent with Γ. By K4, Γ with c entails one disjunct d of φ. If x occurred in d, then d would contain `x = ρ` with ρ another dimension. But x is fresh for Γ and c, so they cannot entail that. For a disjunctive Γ, argue disjunct by disjunct and join by J0's last rule (J0.7a).
- (c) It commutes with substitution for the variables of Γ, up to equality of cofibrations (C3), by induction on φ [ARGUED]. Three cases matter. A substitution over Γ never yields x, so an equation with x on just one side stays one. An equation `y = z` between two variables of Γ may become `z = z`: the one side is then `z = z` and the other ⊤, which are equal by C3 though not as expressions. And a cofibration ψ over Γ put for α needs `∀x.ψ = ψ`, which holds up to C3 by the same induction, since x does not occur in ψ. **This carries weight:** HU2 is a schema, and F6 wants its instances closed under substitution. (It does not follow from (a) and (b) alone.)
- (d) (a) and (b) are the two directions of C5's isomorphism `(∏_{i:𝕀} [φ(i)]) ≅ [∀_𝕀(φ)]`, read on the cofibrations that can be written. So `∀x.φ` depends on φ only up to equality of cofibrations (C3) [ARGUED: it rests on (b), and so on K4].
- **(b) is a fact about AnTT's syntax, not about every model** [ARGUED]. `∀x.(x = 0 ∨ x = 1) = ⊥` is right because no rule of J0 makes `x = 0 ∨ x = 1` true of a fresh x. In a model whose interval has two points only, it IS true at every x. The line then equals `x ↦ B(x)(σ′(x))(*)`, and HU2's right side, which has no `∀x.φ` tube there, has to be shown equal to the `coe` along that line. A proof about a model should look for this.

*What the checkers do* [READ]. The kernel's `Clause::with_eq` drops a reflexive equation, `Clause::mentions` ignores one, and `Clause::forall` keeps the clauses that do not mention the variable (`interval.rs`). But only tests call the last of the three (by search in every crate). Where HU2 runs, the same filter is written out by hand, once for P's tubes and once for Q's. So the test against brute force holds the function, not the rule's code (the kernel's map, at this row). That filter keeps a symbol `Υ_p` (C9) as it keeps α; the recursion above has no clause for it [RUN, the kernel]. The reference's `Cof::eq(r, r)` is ⊤, and `coe_composite` takes the consistent clauses (`cof.rs`, `kan.rs`). Neither ever forms `∀x.(σ = σ′)` at σ = σ′: a composite whose two ends are one dimension has computed to its cap before the rule is chosen (the `assert` in `coe_fcom`; `kan.rs`, `hcom_at_once` at the head of `hcom`).

### 16.3 `coe` at a composite

**HU2.** Given `r, r′ : 𝕀` over Γ. Given, over `Γ, x : 𝕀`, composite data `𝐅(x) = (σ(x), σ′(x), φ(x), A(x), B(x))`. Given `M : tm∣𝐅(r)∣`.
- `σ(x)` and `σ′(x)` are dimensions over `Γ, x : 𝕀`: each is x, 0, 1 or a variable of Γ. `φ(x)` is a cofibration expression over `Γ, x : 𝕀`.
- `A : (x : 𝕀) ⇒ tp_ℓ` and `B : (x : 𝕀) ⇒ (z : 𝕀) ⇒ {φ(x)}tp_ℓ`, with `B(x)(σ(x))(*) = A(x)` under φ(x).
- **HU2 is a schema:** one equation for each choice of σ, σ′ and φ, as P4's `Ext` is one constant for each φ. The thesis's framework could bind `σ, σ′ : 𝕀 → 𝕀` and `φ : 𝕀 → 𝔽` and use `∀_𝕀`. AnTT's terms have no such variables (D3) and no `∀_𝕀` (D13).
- Write `B_w` for the line `z.B(w)(z)(*)`.

```
N(w, z) := coe^{σ′(w)⇝z}_{B_w} (coe^{r⇝w}_{x.B(x)(σ′(x))(*)} M)                   : tm(B(w)(z)(*))   under ∀x.φ,  for w, z : 𝕀
O(z)    := hcom^{σ′(r)⇝z}_{A(r)} ⟨ φ(r) ↦ v. coe^{v⇝σ(r)}_{B_r} (coe^{σ′(r)⇝v}_{B_r} M) ⟩
                                 (cap_{𝐅(r)}(M))                                  : tm(A(r))         for z : 𝕀
P       := com^{r⇝r′}_{x.A(x)} ⟨ ∀x.φ        ↦ x. N(x, σ(x))
                               ∣ ∀x.(σ = σ′) ↦ x. coe^{r⇝x}_{x.A(x)} M ⟩
                               (O(σ(r)))                                          : tm(A(r′))
Q(z)    := com^{σ(r′)⇝z}_{B_{r′}} ⟨ ∀x.φ   ↦ v. N(r′, v)
                                  ∣ r = r′ ↦ v. coe^{σ′(r′)⇝v}_{B_{r′}} M ⟩ P      : tm(B(r′)(z)(*))  under φ(r′),  for z : 𝕀
H       := hcom^{σ(r′)⇝σ′(r′)}_{A(r′)} ⟨ φ(r′)  ↦ v. coe^{v⇝σ(r′)}_{B_{r′}} Q(v)
                                       ∣ r = r′ ↦ v. O(v) ⟩ P                     : tm(A(r′))

HU2     coe^{r⇝r′}_{x.∣𝐅(x)∣} M  =  box_{𝐅(r′)}(Q(σ′(r′)), H)                      : tm∣𝐅(r′)∣
```

(A tube's binder scopes over that tube alone. In P's tubes the bound x is the tube's. In a subscript `x.…` it is the line's own.)

*Why it is typed.* By (a) of 16.2, `∀x.φ` entails φ(w) for every w, φ(r) and φ(r′) among them.

| letter | its parts |
|---|---|
| N | Under φ(r), `M : tm(B(r)(σ′(r))(*))` (P7). The inner `coe` takes it to `tm(B(w)(σ′(w))(*))`, and the outer one to `tm(B(w)(z)(*))` |
| O | The tube lands in `tm(B(r)(σ(r))(*)) = tm(A(r))`. At v = σ′(r) it is `coe^{σ′(r)⇝σ(r)}_{B_r} M`, which is `cap_{𝐅(r)}(M)` under φ(r) (P7) |
| P, first tube | `N(x, σ(x)) : tm(A(x))`. At x = r it is `coe^{σ′(r)⇝σ(r)}_{B_r} M`, and so is `O(σ(r))` under φ(r): its tube at σ(r) |
| P, second tube | Under `∀x.(σ = σ′)`, `∣𝐅(x)∣ = A(x)` at every x, so `M : tm(A(r))`. At x = r the tube is M, and `O(σ(r)) = cap_{𝐅(r)}(M) = M` (H5; P7) |
| P, both | `N(x, σ(x)) = coe^{r⇝x}_{x.B(x)(σ′(x))(*)} M`, and `B(x)(σ′(x))(*) = A(x)` |
| Q | `P : tm(A(r′)) = tm(B(r′)(σ(r′))(*))`. First tube at v = σ(r′): `N(r′, σ(r′))`, which P is under `∀x.φ`. Second tube at v = σ(r′): `coe^{σ′(r)⇝σ(r)}_{B_r} M`. Under r = r′, `P = O(σ(r))` (H5), which is that under φ(r). Both tubes: `N(r, v) = coe^{σ′(r)⇝v}_{B_r} M` |
| H | First tube at v = σ(r′): `Q(σ(r′)) = P`. Second tube at v = σ(r′): `O(σ(r)) = P` under r = r′. Both: `Q(v) = coe^{σ′(r)⇝v}_{B_r} M` by its r = r′ tube, so the first tube is O's own tube at v |
| `box`'s premise | Under φ(r′), H is its first tube at σ′(r′): `coe^{σ′(r′)⇝σ(r′)}_{B_{r′}} Q(σ′(r′))` |

| on | the right side is | by |
|---|---|---|
| r = r′ | M | Under φ(r), `Q(σ′(r)) = M` (its r = r′ tube). `H = O(σ′(r)) = cap_{𝐅(r)}(M)` (its r = r′ tube; H5). Then P7's η |
| `∀x.φ` | `coe^{r⇝r′}_{x.B(x)(σ′(x))(*)} M` | `box`'s boundary, then Q's first tube: `N(r′, σ′(r′))` |
| `∀x.(σ = σ′)` | `coe^{r⇝r′}_{x.A(x)} M` | `box`'s boundary; `H = P` (H5); P's second tube |
| φ(r′) | `Q(σ′(r′))` | `box`'s boundary |
| σ(r′) = σ′(r′) | P | `box`'s boundary; `H = P` (H5) |

The first is what H2's extent asks. **The second and third are owed to P7.** Where φ(x) holds at every x, the line `x ↦ ∣𝐅(x)∣` EQUALS `x ↦ B(x)(σ′(x))(*)`. Where the two ends are equal at every x, it equals `x ↦ A(x)`. Then the left side IS the `coe` along that line.

**A trap for whoever copies the printed rule: "x does not occur in s, s′" is not enough.**
- *What is printed.* App. B p. 164 prints P̃'s second face as `s = s′ ↪ x.coe^{r⇝x}_{x.A}(M)∣(x # s, s′)`, and the ξ faces of P̃ and Q̃ₖ with `∣(x # ξᵢ)` [IMAGE]. `universe.md` keeps both, and says beside them that `ρ = ρ` is no occurrence. The rule has no premise `s ≠ s′` [IMAGE].
- *That is no fault of the source.* App. B says of itself, p. 158: "In the following rules, we omit premises to equational rules, most type and term annotations …, and all congruence rules" [IMAGE]. The rule of evaluation, Fig. 4.2 p. 78, has the premises `s ≠ s′` and `¬ξᵢ` for all i [IMAGE].
- *What goes wrong.* Take the printed rule as an unconditional equation, and read `x # s, s′` as "x does not occur". Take σ = σ′ = x. The face is then left out. But `x ↦ ∣𝐅(x)∣` equals `x ↦ A(x)` (P7), and the right side comes to `com^{r⇝r′}_{x.A(x)} ⟨∀x.φ ↦ …⟩ M`. With no faces the equation reads `coe^{r⇝r′}_{x.A(x)} M = hcom^{r⇝r′}_{A(r′)} ⟨⟩ (coe^{r⇝r′}_{x.A(x)} M)`, for every line A [ARGUED; re-derived].
- *AnTT does not have that equation.* Both checkers refuse it, stated outright (`NOREG/coe-is-not-hcom-of-coe`) and as the row so read (`HU2-to-the-letter/`, 3 texts) [RUN]. With `∀x.(x = x) = ⊤` the row is accepted (`HU2/xx--*`, 3 texts [RUN]).
- *The same for a face.* App. B's `ξ` is one equation `r = r′` (Fig. B.1, p. 158 [IMAGE]), so `ξᵢ` may be `x = x`, and `(x # ξᵢ)` read as non-occurrence leaves it out. 16.2 covers it.
- *Who meets it.* A checker never does: a composite whose two ends are one dimension has computed to its cap before the rule is chosen. An equational theory, or a proof about one, does.

*Several faces.* The raw former's faces `ξ₁ ↦ z.B₁ ∣ … ∣ ξₙ ↦ z.Bₙ` give `φ = ξ₁ ∨ … ∨ ξₙ` and `B(x)(z) = [φ(x)] ↦ [ξᵢ ↦ Bᵢ]`, with the premise `Bᵢ = Bⱼ` under `ξᵢ ∧ ξⱼ` (as at H1 and P4). App. B states the rule face by face: `Ñᵢ`, `Q̃ₖ`, a tube for each i. That form follows from HU2 by L2: a tube on `ξ₁ ∨ ξ₂` equals the two tubes on ξ₁ and ξ₂ with the same body, and under ξᵢ, `B(x)(z)(*) = Bᵢ`. Both forms were run.

*Source.* App. B p. 164: `Ñᵢ[w,z]`, `T̃`, `Õ[z]`, `P̃`, `Q̃ₖ[z]`, `H̃`, `C̃` [IMAGE]. Every end, direction, face and cap of HU2 is the print's. What differs:
- one φ for the faces ξᵢ (above);
- `∀x` for the print's `∣(x # ξᵢ)` and `∣(x # s, s′)`, taken as 16.2 defines it;
- O's tube is the print's `T̃`, inlined;
- a tube's variable is v where the print uses z again;
- `box`'s two arguments stand in P7's order, the other way round from the print's.

The print's conclusion has `Type_j` where its other rules have `Type_k` [IMAGE]. Fig. 4.2 p. 78 has the same algorithm with `gcom` for the two `com` [IMAGE]. On what `coe` at a composite leaves behind, the printed rule is kept.

*Test* [RUN; all as expected, on both]. `HU2-one-phi/`, 128 texts: the display above, at 8 shapes of φ and 4 of the ends. `HU2/`, 197 texts: the face-by-face form, at 13 shapes of faces and 7 of the ends (8 with σ = σ′ = x), under hypotheses and at constant ends. `OWES/HU2-*`, 6 texts: the table above. `HU2-wrong-forall/`, 3 texts, and `SLIPS/`, 8 texts: refused.

---

# Appendices

## The tests

The programs are not in the tree. One script builds each right side from the display and prunes dead positions. Others write one core text per test. `run.sh` runs both checkers. A table has every verdict. Fixtures were made of a few of them (`fixtures/accept/theory/` and `reject/theory/`, names beginning EQ, HV, HU: `theory-index.md` has the table). `README.md` lists them by directory.

**How an equation is asked.** The parameters are bound as variables: dimensions, `φ : 𝔽`, partial elements, a level parameter α. The text is a definition `t : … → Path T lhs rhs` with body `⟨_⟩ lhs`. It is accepted exactly when rhs is typed at T and the checker's conversion takes lhs and rhs for equal. "under h" adds a hypothesis `[h] →` after the parameters. "at" puts a constant or another variable for a dimension in the text.

**Result: 507 texts written for this file, every verdict as expected, with the error kind, on both checkers. The two differ on none.** [RUN]

| directory | texts | accepted | refused | what |
|---|---|---|---|---|
| `t/HV1` | 21 | 21 | | generic; under r = s, x = 0, x = 1, φ, x = r, x = s, and two pairs; at x 0, 1, r, s; ends 0 1, 1 0, r r; φ := ⊥, ⊤, x = 0, x = 1, r = 0 |
| `t/HV2` | 14 | 14 | | generic; under r = s, x = 0, x = 1, x = r, x = s, x = 0 ∧ r = s; at the same |
| `t/HV3`, `t5/HV3-fiber-named` | 19 + 11 | 30 | | generic; under and at every end of r and of s, alone and in pairs. Once with EQ1's body for Fb, once with `Prim.Fiber` as displayed |
| `t/HU1` | 20 | 20 | | generic; under r = r′, s = s′, φ, ψ, pairs; ends constant or equal; φ, ψ := ⊥, ⊤, an equation |
| `t/HU2` | 197 | 197 | | face by face. Ends: (j,k) (0,1) (1,0) (x,k) (j,x) (0,x) (x,1) (x,x). Faces: none; φ; i = 0; x = 0; x = 1; x = i; φ + x = 0; φ + ψ; x = 0 + x = 1; one face x = 0 ∨ i = 0; x = 0 ∧ i = 0; φ ∧ i = 0; i = 0 + i = 1. Eight of these also under r = r′, r = 0, r′ = 0, r′ = 1, j = k, an end = r or r′, a face true; and at constant r, r′ |
| `t4/HU2-one-phi` | 128 | 128 | | the display of 16.3. φ(x): φ ∨ x = 0; x = 0 ∨ x = 1; φ ∨ ψ; x = x ∧ φ; φ ∨ (φ ∧ x = 0); i = 0 ∨ x = i; φ ∧ (x = 0 ∨ ψ); x = i ∧ x = l. Ends (j,k) (0,1) (x,k) (j,x). Each generic, under r = r′, from 0 to 1, from 1 to 0 |
| `t2/OWES`, `t5/OWES2` | 23 + 2 | 25 | | every row of the five "on … it is" tables: the RIGHT side under the face against the term stated |
| `t2/EQ` | 10 | 7 | 3 | 15.1 |
| `t2/P5`, `P6`, `P7` | 1 + 14 + 13 | 16 | 12 | the next list |
| `t/HU2-to-the-letter` | 3 | | 3 | σ = σ′ = x with the face s = s′ left out |
| `t4/HU2-wrong-forall` | 3 | | 3 | `∀x.φ` too small (twice) or too large |
| `t3/SLIPS` | 8 | | 8 | HU2 with one thing wrong: H or Q without its r = r′ tube; P or Q without its `∀x.φ` tube; P's cap taken at the far end; a face or the ends put in the wrong class |
| `t3/PRINT` | 15 | 10 | 5 | HV3 with App. B's and Fig. 4.2's fillers |
| `t6/NOREG` | 5 | 1 | 4 | refused: `coe` along a constant line is the identity; `hcom` with no faces is; `coe = hcom⟨⟩(coe)`; uaβ without the `coe`. Accepted: the composite with both ends x is its cap |

Also run: the tree's 52 + 69 fixtures under `fixtures/accept/universe` and `fixtures/reject/universe`, and `accept/cubical/TheReferenceCheckersFixedRules`. Both checkers give the pinned verdict on all.

## Rows P5, P6 and P7 against both checkers

**No fault found in what they assert.** Each clause was put to both checkers with generic parameters [RUN].

| clause | text | verdict |
|---|---|---|
| `coe` at `Type ℓ` is the identity | `P5/coe-at-Type` | accepted |
| V is formed from a partial A, a total B, a partial e, all at ℓ | `P6/formation`, `no-A-total-needed` | accepted |
| V lies in `{tp_ℓ ∣ r = 0 ↪ A, r = 1 ↪ B}` | `P6/V-in-its-extent`, `V-at-0`, `V-at-1` | accepted |
| A at another level; e a mere function | `P6/no-A-at-another-level`, `no-e-a-mere-function` | refused, TypeMismatch |
| `vin`'s premises and its extent | `P6/vin` | accepted |
| v off its boundary; u not in A | `P6/no-v-off-the-boundary`; `no-u-in-B` | refused, BoundaryMismatch; TypeMismatch |
| `vproj`'s extent; its principal must be in V | `P6/vproj`; `no-vproj-of-an-element-of-B` | accepted; refused |
| β, η | `P6/beta`, `eta` | accepted |
| the composite is formed, at ℓ, and lies in `{tp_ℓ ∣ r = s ↪ A, φ ↪ B(s)}` | `P7/formation`, `F-in-its-extent` | accepted |
| it does not reduce | `P7/does-not-reduce` | `F = A` refused |
| a tube off the cap at r; a tube at another level | `P7/no-tube-off-the-cap`; `no-tube-at-another-level` | refused |
| `box`'s premises and extent | `P7/box` | accepted |
| u₀ off its boundary; u at the near end | `P7/no-cap-element-off-the-boundary`; `no-side-at-the-near-end` | refused |
| `cap`'s extent, with `coe^{s⇝r}`; the other direction; its principal | `P7/cap`; `no-cap-boundary-the-other-way`; `no-cap-of-an-element-of-A` | accepted; refused; refused |
| β, η | `P7/beta`, `eta` | accepted |

**Where a transcriber who takes P6 and P7 to the letter will stumble.** These are shorthand, not errors. 15.0 spells each out.
1. `vproj(vin(u, v)) = v`: the two sides lie in different extents. So do `vproj(t)` and `vin`'s second argument in η. The equations are between the `out_s`.
2. A, e, u and B are partial elements but are written as if total: `Equiv A B` for `Equiv{ℓ}(A(*))(B)`; `tm A` for `tm(A(*))`; `r = 0 ↪ A` for `A(*)`; `e.0(u)` for `e(*).0(u(*))`; `B(s)` for `B(s)(*)`; `coe^{s⇝r}_{i.B} u` for `coe^{s⇝r}_{i.B(i)(*)} u(*)`.
3. An extent with two faces is not J6's form. It abbreviates one face and a split. One with one face is J6's own form, with no split.
4. P7 does not state the premise `B(r)(*) = A` under φ. It is H1's matching condition for `hcom_{ℓ+1}`'s argument.
5. v and u₀ are elements of extents, but are printed bare at the faces `r = 1 ↪ v` and `r = s ↪ u₀` and on the right of the two β. `out_s(v)` and `out_s(u₀)` are meant.
6. P7 prints F's extent with two faces. The form of `hcom_{ℓ+1}` gives `{tm(Type ℓ) ∣ r = s ∨ φ ↪ a(s)}` (H1). They are equal forms (15.0, "One term, two spellings of its extent").

## Differences found

**Between the kernel and the reference: none in any verdict on the 507 texts written for this file and the 122 fixtures; one outside them** (row xii: a fault of the reference).

| # | between | what | weight |
|---|---|---|---|
| i | the printed rule of App. B p. 164, COPIED as an unconditional equation, against what an equation needs | `∀x.(s = s′)` read as "x does not occur in s, s′" leaves the face out at s = s′ = x. The equation then forces `coe = hcom⟨⟩(coe)` (16.3, "A trap"). [IMAGE] [ARGUED] [RUN: refused by both] | **for this file's wording, for `universe.md` (mended), and for whoever transcribes the rule.** Not a fault of the source, which omits the premises of its equational rules by its own word (p. 158). Not a fault of either checker: they never reach the case [READ] |
| ii | C5 and D13 as version 3.4 of `theory.md` had them | An AMBIGUITY, and a gap. C5 says "the disjuncts of φ that are free of x", and section 0 makes a disjunct the kernel's clause, which never holds `x = x` (`Clause::with_eq`, `interval.rs` [READ]): so read, C5 is right. But C5 also says "as written", and `x = x ∧ α` as written is not free of x, yet equals α. `HU2-wrong-forall/xx-and-phi--forall-bot` is refused, `HU2-one-phi/*--xx-and-phi` accepted [RUN]. The gap: C5, D13 and P7 never mention `∀x.(s = s′)`, which the rule needs too | mended in `theory.md`; 16.2 defines both. |
| iii | App. B p. 163 and Fig. 4.2 p. 80, against AnTT | HV3's fillers O and P (15.3's table) | known; recorded in `universe.md`. Now run: not equal at generic ends |
| iv | kernel, against reference and `universe.md` | `coe:V/along` takes a total `A : Type α` and `e : Equiv A (B 0)`, and `coe_v` hands it the line at 0. The reference takes lines of partial elements. `universe.md` writes `A[0]`, `e[0]`, `e[r]`. Equal wherever they are used (under r = 0 or s = 0) [READ] | presentation |
| iv′ | kernel, against HV2 | `coe:V/across` takes `A : {x = 0} ⇒ (z : 𝕀) ⇒ …`, the proof first (`prelude.rs`, `DEFS` [READ]); HV2 has `(z : 𝕀) ⇒ {x = 0}…` | presentation |
| v | kernel, against reference | the kernel's rules take cap and tubes as one partial element on `y = r ∨ φ`, which is H1. The reference takes φ, the tubes and the cap apart [READ] | presentation |
| vi | reference | where the ends are not constant, `coe_composite` writes a tube `⊥ ↦ x. M`: text in a dead position. The rule's text goes to the evaluator and not through the checker [READ] | none |
| vii | kernel | `coe_fcom` returns a true tube of O, or a true side of the box, without building the rest [READ]. These are rows of the tables in 16.3 applied early | none |
| viii | App. B | cumulative levels (p. 159); `Type_j` in the conclusion of `coe` at a composite where the other rules have `Type_k` (p. 164); chapter 4's `Vproj` takes the function, App. B's the equivalence (pp. 80, 163) [IMAGE] | D5; notation |
| ix | kernel, against the congruence of V | two V types' equivalences are compared at `Equiv{0}`, whatever ℓ (15.0, "Where the kernel forgets the level") [READ] | none in verdicts [ARGUED]; one test of acceptances, three refused fixtures |
| x | kernel, against HV1 to HV3 and HU1 | their bodies are evaluated under the empty level environment (15.0, "Where the kernel forgets the level") [READ] | none [ARGUED]; a unit test on all six forms, its function tested |
| xi | kernel | what types its Kan rules. HV1 to HV3 and HU1 are raw terms, admitted through the ordinary door at each start-up, each at a type that states H1's or H2's extent. Their faces "owed to P6" and "owed to P7" are NOT in those types: tests and fixtures pin them. HU2, the longest display of the two sections, and HΠ, HR, HE are functions on values that nothing types; fixtures hold them from outside. While the four are being admitted the operations stay stuck, so in that window, at start-up only, HV1 to HU1 do not hold [READ] (the kernel's map, at this row) | for whoever proves K5 |
| xii | reference, against `core.md` and the kernel | **A third difference in a verdict** (the first two: `theory.md`, 9.4, "Where the raw language and section 6 differed"), and the first that a reader foretold. An application whose head is a bare `vin` or `box`: `(vin 0 (X → Y) B e f (e.0 f)) a`, `(box 0 0 (X → Y) [] f) a`. The kernel refuses both (`CannotInfer`); the reference accepted both. With the head ascribed by `the`, or bound by a `let` with its type, both checkers accept both. The two parted in the same way at the head of a projection and of an `@`, and where a type is asked [RUN, both checkers, two runs]. `core.md` rules: "introductions are checked and eliminations inferred". It did not name the two, which carry all of their type but the level | a verdict. **A fault of the reference,** which inferred them. Mended, with eight shared fixtures (`universe.md`). `universe.md` and `core.md` name the two. The kernel is as it was |

## What could not be tested

- **Anything that erasure drops:** ℓ, `tm`, `in_s`, `out_s`, which extent, `lam` and `app`. The raw tests cannot see them. That all parts sit at one level is held only by the four refusals about levels (`EQ`, `P6`, `P7`). Every test has one level parameter α. None has a numeral or a `⊔`.
- **HU2 as a schema.** No variable ranges over `𝕀 → 𝔽`, so φ(x) is always one of the 21 shapes listed, with at most two disjuncts.
- **16.2 (b), (c) and (d):** argued. Run on three respellings (`x = x ∧ φ`; `φ ∨ (φ ∧ x = 0)`; `φ ∧ (x = 0 ∨ ψ)`) and on ten more shapes, 26 texts accepted and 2 controls refused by both checkers: inconsistent disjuncts with and without x; a conjunction of disjunctions; `x = i ∧ x = l`, also under `i = l`; a disjunctive hypothesis; constants and a disjunction put for variables.
- **15.4:** that the two shapes are all, and that no line has both.
- **That the letter's reading FORCES `coe = hcom⟨⟩(coe)`:** argued. What is run: both checkers refuse that equation for a generic line, and refuse the row so read at three shapes of faces.
- **Nesting.** A, B and the tubes are variables. No test has a V type inside a V type, or a composite of composites. Some of the tree's fixtures do.
- **"Equal" means that the checker's conversion accepts.** That this is the theory's equality is K5.
- **Sources not opened:** ABCFHL. For 15.3, "Source, and where antt leaves the print", redtt, cooltt, Mörtberg's note, CHTT III and AFH were opened at the places that its table and bullets name. They are cited nowhere else in this file.
- **The kernel binary** is of another commit than the tree that was read, and from which the reference was built. Within AnTT the two commits differ only in the old kernel's tests and in four fixtures under `cubical/`: nothing under `crates/antt-terms`, `antt-text` or the reference checker [RUN: a diff, `--stat`].
