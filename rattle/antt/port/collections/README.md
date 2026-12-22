# port/collections: finite sets, multisets, orders and partial values

A small library over `std`, ported by hand from Lean's mathlib at 51e6992e. It accepts no axiom.
It has what `port/seplogic` and Rattle's logic stand on, and little else. For Mathlib itself, on classical axioms, take the library in `mathlib/`; a project can mount both.

Mount this folder as `collections` and write `from collections.Finset use Finset, insert`, or `use collections.Finset` and then `Finset.insert`.

| module | what it has |
|---|---|
| `AddMonoid` | Additive semigroups and monoids: the laws as records over the operations, the bundles, and even elements. |
| `Bool` | The Booleans as a distributive lattice, ordered by implication. |
| `BooleanAlgebra` | Boolean algebras and generalized Boolean algebras (relative complements, no top), as law records, with their first lemmas. |
| `BoundedOrder` | Orders with a least or a greatest element, and how those meet the lattice operations. |
| `Category` | Categories, functors, natural transformations and adjunctions, and the category of sets. |
| `Disjoint` | Disjoint elements of an order with a least element. |
| `Embedding` | Injective functions as a record, and types with an encoding in the natural numbers. |
| `Equiv` | Lean's interface to equivalences, over those of `std.Equiv`. |
| `Finset` | Finite sets, as multisets with no duplicates: membership, the lattice operations, images, folds, products and finite sums. |
| `Finsupp` | Finitely supported functions: single points, pointwise sums, the pointwise order, and sums over the support. |
| `Finsupp.Nat` | Finitely supported functions into ℕ, as a commutative monoid with a truncated difference. |
| `Fintype` | Finite types, each with the finite set of all its elements. |
| `Function` | Injective functions, inverses on one side, and the update of a function at a point. |
| `Lattice` | Semilattices, lattices and distributive lattices, as law records over the order and the operations. |
| `List` | More on the lists of `std.List`: dropping duplicates, products, and what keeps a list free of duplicates. |
| `Logic` | Unique existence and empty types. |
| `Multiset` | Multisets, as lists up to permutation. |
| `Nat` | The natural numbers of `std.Nat` as a preorder and as an additive monoid. |
| `Nat.Find` | The least number with a decidable property that merely has a witness, and the greatest one up to a bound. |
| `Part` | Partial values: a proposition, and a value under it. The type is one universe above the proposition. |
| `PartialOrder` | Preorders and partial orders, as law records over ≤ and <, and minimal and maximal elements. |
| `Quot` | More on the quotients of `std.Quot`. |
| `Set` | Subsets of a type, as families of propositions, and their lattice. The type is one universe above the propositions. |

## How Lean is rendered

- Names are Lean's words in AnTT's style (`docs/primer-language.md` §4.1b): `mem_insert` is `mem-insert`, `Finset.insert` is `insert` in the module `Finset`, and `Finset.Subset.trans` is `trans` in its block `Subset`.
- A comment such as `Insert.lean:83`, or `:83` alone, cites a line of the upstream file that the heading of its part names (of the module, where it has one part). `(the port's)` marks a declaration that mathlib does not have.
- A proposition is a type with `IsProp`, and a carrier is a set where a statement needs it (`IsSet α`). Lean's `∃` and `∨` are truncated (`∥ … ∥₁`, `∨₁`), except where the witness is unique.
- An instance argument is an explicit one: `[DecidableEq α]` is `(dec : (x y : α) → Dec (x ≡ y))`, and `[Fintype α]` is `(fin : Fintype α)`.
- An algebraic or order class is a record of laws over the carrier and its operations, such as `Lattice.Laws α ◌≤◌ ◌<◌ ◌⊔◌ ◌⊓◌`, with its main parent as a field.
- A set, a finite set or a partial value that a statement meets only under `∈` or `⊆` is an explicit argument where mathlib has it implicit.
