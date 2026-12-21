# The compiler of matches: its rules

How AnTT's elaborator admits and compiles a **match**: a function given by clauses, `elim e as P [ … ]`, `elim [ … ]`, `elim e [ … ]`.
The code is `crates/antt-matches` (the rules, behind a sealed interface: §19) and `crates/antt-refiner/src/matches` (what serves that interface in the elaborator, with §11.2a's reading of blanks and the check of the written clauses).
The kernel is untouched by all of this: it has eliminators only, and checks every term that is emitted.

This folder stands where chapter 6 of the elaborator's specification stood ("the clause compiler"; that chapter is not in the tree).
It has a numbering of its own: elsewhere in the repository "matches §11.8" is section 11.8 here.
Two sections of the old chapter are kept, under their old numbers: §6.7, [`../s6-derived-definitions.md`](../s6-derived-definitions.md), and what lives on of §6.8, [`../s6-what-the-kernel-is-asked.md`](../s6-what-the-kernel-is-asked.md): the check of the written clauses that AnTT makes, and the check of text that is dropped.

**To look something up:** what a rule refuses: its own section. A refusal's code (`match-…`) and what its data holds: [§18.3](s18.md). Sketches, holes and goals: [§16.6](s16.md), [§20.7a](s20.md).

## The rules on a page

- **State** `Γ ; Δ ⊢ G`. Γ is bound outside the declaration and never solved. Δ is an ordered telescope of variables and *cubes* (dimensions, with the value that the tree must have at each face), in the order in which the emitted term binds (§3).
- **Judgments only.** The code that decides reads values through head forms, conversion, sorts, "one element" (two fresh variables convert) and "t lives before w": t converts with itself under a fresh copy of all of Δ from w on (§2, §6).
- **Position.** A step binds again what stands after its variable, in order, and that then stands last. Two things are left out of it by declaration and by position; a third, what a solution's other side hangs on at every instance, by a judgment that fires on a yes alone (§1.2, §6.3, §7.6a).
- **A split** on x: the motive binds the indices, x, an equation for each index, then what stands after x, less what stays and what §5.4 keeps. No equations where the declaration has no index (§5).
- **The equations,** left to right, each by the first that applies: one element, by its type alone; a record at a place whose field has been opened; conflict or cycle; solution of a constructor's forced field; solution of a variable; injectivity; a record by its sides. Otherwise the match is refused; no equation is retried, but a path constructor's, in front of its cube (§7, §14.2).
- **Recursion** is a node of its own, placed by the text alone (after a refusal a forced blank is read as text: §11.2a); nodes nest. Before its variable it generalizes a final segment, read off the calls' text and the variables at its indices (§11).
- **Faces.** A split before a cube binds it again. A split after it stands inside it, and the kernel compares it with the neighboring case; beneath a face that is no neighbor's its variable is first moved in front of the cube. Inside a cube that has a face no equation may solve a variable that stands before it, so a path constructor's own equations may go in front of its cube (§14).

## The two laws (§1.3)

Write `Γ ⊢ t ⇐ A ↝ M`: in a context Γ of variables bound outside a declaration, the text t is admitted at the type A, and M is emitted.

- **Law 1, conversion.** If Γ ≡ Γ′ and A ≡ A′, then t is admitted at both or at neither, and M ≡ M′.
- **Law 2, substitution.** If `Γ ⊢ t ⇐ A ↝ M` and σ : Γ′ → Γ, then `Γ′ ⊢ t ⇐ A[σ] ↝ M′`, by the same derivation, and M′ ≡ M[σ]. The converse is not claimed.

Both are laws about the mathematical objects, relative to the cases' bodies. **Both are argued, not proved.** §1.4 has the one exception to "the same derivation" (σ gives an equation's type, or the type of a field of it, one element), and §1.5 says where no law is claimed: above all the order of arguments, which is the price of going by position.

## The sections

| | |
|---|---|
| [`s01.md`](s01.md) | 1. Scope, principles, and the laws that are claimed |
| [`s02.md`](s02.md) | 2. The judgments that may be asked |
| [`s03.md`](s03.md) | 3. The state |
| [`s04.md`](s04.md) | 4. Left-hand sides, splits, first match, coverage |
| [`s05.md`](s05.md) | 5. The rule for a split |
| [`s06.md`](s06.md) | 6. "Lives before" |
| [`s07.md`](s07.md) | 7. The equations, step by step |
| [`s08.md`](s08.md) | 8. Tuple and record patterns; where a record's variable is opened |
| [`s09.md`](s09.md) | 9. The lowering: conventions, binders, levels, and every emitted form |
| [`s10.md`](s10.md) | 10. Why there are no short forms |
| [`s11.md`](s11.md) | 11. Recursion |
| [`s12.md`](s12.md) | 12. The local `elim` |
| [`s13.md`](s13.md) | 13. The check that each clause holds by `refl` |
| [`s14.md`](s14.md) | 14. Path constructors, faces, a match under a face or a disjunction |
| [`s15.md`](s15.md) | 15. Pretypes and dimensions |
| [`s16.md`](s16.md) | 16. Metavariables and holes in a matched type |
| [`s17.md`](s17.md) | 17. The witness |
| [`s18.md`](s18.md) | 18. Refusals, limits, and what is asked of derived definitions |
| [`s19.md`](s19.md) | 19. The opaque Rust interface |
| [`s20.md`](s20.md) | 20. What is recorded and shown |

A section has its rules, a worked example, what it refuses, why it is stable, and what is open.

## The marks

Each claim says how it is known:

- **[READ where]**: read in a source, which is named. Papers: GMM (Goguen, McBride and McKinna 2006), Th. (Cockx's thesis, 2017), C&D (Cockx and Devriese 2018), C&A (Cockx and Abel 2020), S&S (Slattery and Sterling): §1's head. s4 §4.10 has the elaborator's part as it is.
- **[RUN text, …]**: a text was run. `X/…`, `B/…`, `C/…`, `A/…`, `W/…`, `S/…`, `I/…`, `L/…`, `N/…` and bare names like `TR17`, `W4`, `a5/T14` name texts. Those in which a term was written by hand and held against the clauses are in the repository, and run on every gate: `fixtures/matches/`, whose `README.md` explains the prefixes. The others are not in the repository.
- **[ARGUED]**: neither; the argument stands beside it.
- *THEIRS, ADAPTED, OURS* on a rule: whether the literature has it.
