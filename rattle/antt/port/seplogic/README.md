# port/seplogic

A separation logic in AnTT: resource algebras (`Ra`), the logic of assertions (`Bi`), lemmas for a proof mode (`ProofMode`) and program semantics (`Sem`).
It is a port of an unpublished Lean library of Anthropic's (`../../NOTICE.md`). `antt check port/seplogic`, from AnTT's folder, checks it with the two libraries that it mounts.

## Proving on top of it

- Prove what holds in any model in a section over the class, `(𝔅 : BiClass …)`, as `Bi/DerivedLaws*.antt` do. There the laws' implicit assertions are found.
- The operators come by a line in a block: `from seplogic.Bi.Notation 𝓤 use ◌⊢◌, ◌∗◌` at the model, and `from seplogic.Bi.ClassNotation 𝔅 use ◌⊣⊢◌, □◌` beside `open 𝔅.base use …` over the class (opened fields want their `infix` lines).
- At a concrete model the connectives are `abbrev`s over a record, so they compute, and those implicits are lost.
  Bind `inst_bi U` (`seplogic.Bi.Instance.SepProp`) to a definition that is shut, `S : BiClass {1, 0} (SepProp M U.op)` for `M : Type 0`, and state over `S.base`.
  Unfold `S` only where a proof needs `own` or a program's semantics.
- Over a shut `S` a lemma of your own can't take its assertions implicit (`docs/primer.md` §4.3): make them explicit, or prove it over the class.
- At a concrete operation `OpDef`, `FpUpd₁` and `∈` compute too: write the ends that their lemmas leave implicit.
