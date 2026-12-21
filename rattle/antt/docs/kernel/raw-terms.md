# Raw terms

*The grammar that every term handed to a door is held to before it is typed, and the rule for text under a cofibration that cannot hold. It is App. B's rule, so that plugins and other things that generate core terms need not take care when they substitute under possibly false faces. The notation is `core.md`'s, "Raw syntax".*


## 1. The rule

1. **Every door that types an item walks each term of the item once, whole, against the grammar below, before it types or evaluates that term.** Text that is no raw term of the class that its place asks for is refused. The walk does not ask whether a face can hold.
2. **A premise under `[φ]` runs once for each disjunct of φ that the context allows, and with none it holds.**

(A *door* is a call of the kernel that admits an item or answers a closed question: `interface.md`. An *item* is a definition, a proposition symbol, a data or record declaration, or such a question's statement. A *visit* is one run of a premise under one disjunct: `theory.md`, R3.) That the walk comes before typing, and the form in which a face's arities are counted, are our choices.

So text under a false face must be a raw term of the grammar, and it is not typed. `hcom 0 1 A [0 = 1 ↦ z. Type 0] a` is accepted wherever `hcom 0 1 A [] a` is, and the two are equal. `hcom 0 1 A [0 = 1 ↦ z. 𝕀] a` is refused: `𝕀` is no term.

This is the rule of Angiuli's thesis, App. B (p. 159): `Ψ ∣ 0 = 1 : 𝕀  /  Ψ ∣ Γ ⊢ J`, where J "abbreviates any typehood, membership, or equality judgment" over raw terms of the appendix's grammar. In Sterling's thesis every sort is a singleton under ⊥ ((6.2∗11), (6.2∗14)), so all such text denotes the one element, which `[]` also names (`theory.md`, R3).

## 2. Classes

**A variable has one of four classes, which its binder writes.**

| class | bound by |
|---|---|
| dimension | `λ𝕀 i.`, `⟨i⟩`, each binder of `Ext (ī).`, a bare binder `z.` (a line, a tube), a Π whose domain is written `𝕀`, a constructor's dimension |
| cofibration | `λ𝔽 α.`, a Π whose domain is written `𝔽` |
| proof | `λ[φ].`, a Π whose domain is written `[φ]` |
| term | every other binder: `λx.`, `let`, an earlier field in a record type, a Π over anything else, a parameter, an index, a field |

Levels are a class of their own. They stand only where the grammar writes ℓ, and no term variable ranges over them.

**A place asks for one of seven classes of text.**

| place | what may stand there |
|---|---|
| r, a dimension | `0`, `1`, a dimension variable |
| φ, a cofibration | `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥`, `Υ c`, a cofibration variable |
| t, a term | a term variable, and every former of section 3 that is marked t |
| K, a type or pretype | a term, and the four formers marked K |
| D, a domain | a type or pretype, and `𝕀`, `𝔽`, `[φ]` |
| N, an argument | a term, a dimension, a cofibration, or `*` |
| S, the line of a `tcoe` | `X{ℓ̄} p̄`, the name of a data sort and terms. No variable has this class |

A proof variable may stand nowhere: a proof is written `*` and nothing else. A Kan type is a term (but for one corner: the last bullet of section 3).

## 3. The formers

Each row gives the places at which the former may stand and the class of each of its own places. "t under i" is a term in the scope of one more variable, the dimension i.

| former | stands at | its places |
|---|---|---|
| `(x : A) → B` | t | A and B are t; x is a term |
| `(x : D) → K` | K | x has the class that D's text shows (section 2) |
| `K [φ ↦ u]` | K | K, φ, t |
| `[φ₁ ↦ u₁ ∣ …]` | t, with each u at t; K, with each u at K | each φₖ is φ |
| `let x : K = u in v` | t, with v at t; K, with v at K | K, t; x is a term |
| `c{ℓ̄}` (a definition; a constructor that has dimensions), `Type ℓ`, `X{ℓ̄}`, `elim_X{ℓ̄, κ}`, `R{ℓ̄}`, a native literal | t | levels |
| `the K u` | t | K, t |
| `λx. u`; `λ𝕀 i. u`, `⟨i⟩ u`; `λ𝔽 α. u` | t | t under x; under i; under α |
| `λ[φ]. u` | t | φ; t under a proof variable |
| `u N` | t | t, N |
| `X{ℓ̄} p̄`, a form of its own that is written like an application | S | levels; each of p̄ is t |
| `{f₁ : A₁; …}` | t | each Aₖ is t under the earlier fields |
| `record {f₁ = u₁; …}`, `u.f`, `in_s u`, `out_s u` | t | t |
| `c ū`, c a constructor that has no dimension | t | as many t as c has fields |
| `Ext (ī). A [φ₁ ↦ u₁ ∣ …]`, one binder or more | t | all of it under ī: A is t, each φₖ is φ, each uₖ is t |
| `e @ r̄`, one r or more | t | t; each of r̄ is r |
| `coe r s (z. A) u`, `fcoe r s (z. A) u` | t | r, r, t under z, t |
| `tcoe r s (z. A) ⟨ē⟩ u` | t | r, r, S under z, each of ē is t, t |
| `hcom r s A [φₖ ↦ z. uₖ] a` | t | r, r, t; each φₖ is φ, each uₖ is t under z; t |
| `V r A B e`, `vin r A B e u v`, `vproj r A B e u` | t | r, and every other place is t |
| `box r s A [ψₖ ↦ (z. Bₖ) uₖ] a` | t | r, r, t; each ψₖ is φ, Bₖ is t under z, uₖ is t; t |
| `cap r s A [ψₖ ↦ z. Bₖ] u` | t | r, r, t; each ψₖ is φ, Bₖ is t under z; t |

A list of components, tubes or sides may be empty wherever a row writes one. Nothing else is a raw term. A metavariable is none. (`@` and `out_s` do not carry the boundary of their principal's type, as `e @ r̄ ⟨ī. φ₁ ↦ u₁ ∣ …⟩` and `out_s u ⟨φ ↦ v⟩` would: `extension-types.md`, section 12.) A bare binder `z. u` stands only where a row writes one, and where a row writes one, nothing else may stand.

- **One application for all classes.** `u N` takes an argument of any class, as cooltt's core does: `𝕀 → A` is a Π. So `f x` with `f : 𝕀 → A` and x a term is a raw term that is ill typed, and only typing sees that. An application for each class would refuse no more, since an argument's class shows in its own text. It would also make applications look different syntactically at each sort.
- **A pretype is told by its shape.** The first two rows are one raw Π. At a place for a term both of its sides must be terms, so `𝕀 → A`, `[φ] → A` and `(A [φ ↦ u]) → B` stand only at K. A system or a `let` passes its own place's class down. So a system at a place for a term has no component that is a pretype by its shape, whether or not that component's face can hold. That leaves one corner where typing and the grammar part: `(x : [⊤ ↦ ℕ ∣ 0 = 1 ↦ 𝕀 → ℕ]) → ℕ` stands at K, and is typed there as a Kan type, since nothing types the second component; at t it is refused. (On "a system in a Kan position with a dead pretype component": `cubical.md`, "Dead positions".) So whoever moves a type from a place for K to a place for t may meet a refusal, if the type holds a pretype in a dead position.

## 4. What else the walk asks

As before this rule (`interface.md`, "The walk"; the kinds are listed there): every variable is bound; every definition, proposition symbol, data declaration, sort, constructor and record that is named is admitted; a name after `Υ` is a symbol's and a reference's is not (`ExpectedCofibration`); every reference has its number of level arguments; every level is in scope and small enough to write; every native literal is canonical, of an extension that is enabled and bound.

## 5. The roots

| term | class |
|---|---|
| a definition's type, also an assumed, sealed, withheld or owed one's; its body, also one that comes later (`give_body`, `keep`) | K; t |
| a proposition symbol's bound | φ. (The entry has no type of its own to walk: its sort 𝔽 is the door's) |
| the statement of a question (`Globals::judge`) | each type K, each element t |
| in a data declaration: a parameter's type, an index's type, an external field's type, an infinitary domain; an index term | t |
| a constructor's face `ξ ↦ m` | ξ is φ, m is t; the constructor's dimensions are dimension variables, and all its other variables are terms. m is also held to the grammar of boundary terms, with its arities (`theory-data.md`, 17.3), and that test and S6's on ξ are made first. At a door that types, S6's test, which takes less, is all that ξ gets, and the walk goes over the kernel's own copy of m; on trust it goes over both as written |
| in a record declaration: a parameter's type, a field's type | t |

On trust nothing is typed, and the same walk is made, at the same classes. So it is of a body that is given later (`Globals::give_body`: t). A declared universe is walked there as `Type ℓ`.

## 6. Which kind is reported

| fault | kind |
|---|---|
| text of another class than its place asks for; a bare binder out of place; no binder where a row writes one; an `Ext` with no binder or no body; an `@` with no r (the kernel meets none: its arena makes no such node, `Terms::add`) | `IllSorted` |
| `c ū` at another number of arguments than c has fields; `c ū` with c a constructor that has dimensions; `c{ℓ̄}` with c a constructor that has none | `ConstructorArity` |
| a symbol's bare name, wherever it stands; `Υ` before a name that is no symbol's | `ExpectedCofibration` |
| a metavariable, wherever a row has a place for text (in place of a whole line or tube `z. u` it is no binder: `IllSorted`) | `MetaInKernel` |
| section 4's other faults | as `interface.md` lists them |

Since the walk comes first, ill-sorted text is refused under these kinds where its face can hold too. The kinds that typing has for the same faults (`ExpectedDimension`, `ExpectedCofibration`, `NotKan`, `CannotInfer` and others) are still met by a caller that asks the checker directly, with no door.

**In a constructor's face the grammar of boundary terms speaks first,** under its own kinds (`theory-data.md`, 17.3): `InvalidSignature` for whatever is no boundary term, the counts that this file adds among them; `ConstructorArity` for B2's and B3's counts and forms; `LevelArity` for level arguments. So `hcom u 1 W [] leaf` in a face, with u a term, is `InvalidSignature`. The walk's kinds are met there only inside external terms and in a tube's ψ: that ψ is a cofibration, and each side of its equations a dimension, is the walk's test (`hcom 0 1 W [u = 1 ↦ y. leaf] leaf`, with u a term, is `IllSorted`), and that it mentions nothing that an external term may not, and holds no proposition symbol, is 17.3's (`hcom 0 1 D [b ↦ _. b] b`, with b a constructor of D, is `InvalidSignature`).

## 7. What the rule rests on

- **The walk refuses no text that some visit types** [argued, rule by rule, and read against the kernel's rules]. (Text that no visit types it does refuse: that is the rule.) A scratch build had sections 2 and 3 but guessed each root's class from its shape, and had neither the constructor's count, nor the lengths of 17.3, nor a walk on trust: with it, of 3,655 fixtures, the libraries and the three ports none went from accepted to refused [run]. Each typing rule asks of each place what the row above asks: a dimension is checked as `0`, `1` or a variable of 𝕀; a cofibration by its formers; an argument by the head's domain, and at `[φ]` it must be `*` itself; 𝕀, 𝔽 and `[φ]` are accepted as a Π's domain alone; a λ must write the sort of its type's domain; a pretype is an element of nothing.
- **Raw terms are closed under substitution** of a raw term for a variable of its class, and under copying a term to another place of the same class, under a face or not [argued]. A term variable may stand at t, K, D and N, and so may any term. A dimension variable may stand at r and N, and so may `0`, `1` and any dimension variable. Likewise for cofibrations. No row asks about a face, an arity is a count of written arguments, and no count is computed. So typing of raw text is stable under plain substitution: what was typed stays typed by the instance of its derivation, and what has come to stand under a false face is still a raw term. Nobody who builds core text has to prune it.
- **Evaluation never enters text under a face that does not hold** (`cubical.md`, "Dead positions": the nine binders, and what the evaluator does at each). Everything rests on this. It is no new premise: in `λ[i = 0 ∨ i = 1]. [i = 0 ↦ a ∣ i = 1 ↦ b]` the text b is typed only on the visit under `i = 1`, so evaluation under `i = 0` must not enter it under the older rule either.
- **Whatever else reads raw text reads it as text**: substitution, hashing, printing, serialization, tests of occurrence, and the derivation of a data declaration's eliminators, which reads a face's tubes whether or not they can hold and writes what it derives from a tube under that tube's own face (`theory-data.md`, 17.3, "A tube that cannot hold"). None of them may lean on more than this grammar.

## 8. What it does not give

- A tripwire goes: `[]` panics if it is ever evaluated, and other text under a false face would compute silently.
- In a declaration such text is not inert. A field composes by `hcom` or by `com` according to what its type's text mentions (`theory-data.md`, R13, "Marks"), and a mention under a false face counts. That is no wrong yes: a live idle mention does the same, and `com` is always allowed.
- A definition that is named only under a false face is recorded as a dependency.
- Three kinds of raw term are spelled in the core TEXT as follows. A label or a declared field `_` that a later field means is written `_`: a label binds whatever its spelling (`docs/listing.md`, "What a name means in core text"). A point constructor at its fields that is applied further is written `(suc a) a`, and a projection from a sort's name `(ℕ).zero`: parentheses count at those two places (`docs/listing.md`, "What a name means in core text"). Those two kinds are ill typed, so they stand only under a false face.
