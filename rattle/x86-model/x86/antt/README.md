# The AnTT version

AnTT is Anthropic's proof assistant for cubical type theory. This version needs two of its libraries, `lib` and `lib/native`. `../../env.sh` finds them and the program in `ANTT_HOME`, as `../../README.md` says.

Run `../../env.sh antt check X86` here; `--no-cache` checks everything again. The exit status and the line that counts declarations give the verdict. AnTT refuses holes, and axioms that `antt-project.json` does not list; it lists none. AnTT trusts its native arithmetic on numerals. `Proofs/Proved` pairs each statement with its proof, and shows the module of each.

To use the model, run `../../env.sh true` once with `ANTT_HOME` set, mount this folder as `X86` and turn on the native extension `nat`, as `../example/antt-project.json` does. A project that also uses AnTT's two libraries must mount the same folders, not copies. `unfolding X86.Proofs.Unfold.all` lets `refl` run the model. About 1 KB of stores reaches AnTT's step limit.

## Logic

- A Lean `Prop` is a type, `∃` is `×` with a named first part, `∨` is `⊎`, `True` and `False` are `Unit` and `⊥`, a `Bool` in place of a `Prop` is `b ≡ true`, and nothing is truncated. So a step is data, and a proof of an existence statement builds its witness. This makes `Fair` harder to establish for a given run than in Lean, since it must name each time and choose each side.
- A `Run` needs each step as data, so keep relations and simulations untruncated.
- States and predicates are in `Type 0`, so they cannot quantify over types or predicates: use runs, step indices or functions to `Bool`. A field of type `Bool` needs a program, where Lean may decide classically.
- The claims about real systems, here and in `../../x86-user`, are read classically, as in Lean.

## Names

- The namespaces `Sem`, `Insn`, `Decode`, `Encode` and `Theorems` are left out, except in `Sem.run`, `Sem.forM` and `Sem.mapM`.
- In file `F`, Lean's `F.f` is `f`, and `T.f` for another type `T` is `T-f`.
- Other files write `F.f`. Where they also use the type `F`, and a member of it shares a name with something else in file `F`, they write `F-f` after `use M.F.{f as F-f}`, where `M` is the path.
- A constructor `.c` of `T` is `T.c`, or `c` after `use M.T.{c}`.
- Parts of a tuple count from 0, so Lean's `p.1` is `p.0`. Its `p.2.1` is `p.1` of `A × B × C`, and `p.1.0` of `A × (B × C)`.
- Lean's `f (x := true)` is `f true`.
- On bit vectors `++` is `+++` and `-x` is `BitVec.neg x`. `xs[i]?` is `List.get? xs i`, and `Option.toList` is `List.ofOption`.
- Instances have names, such as `addNat`, or `eqT` for `deriving DecidableEq` on `T`. A file lists those it needs on `use` lines. `[DecidableEq π]` is `⦃eqπ : DecidableEq π⦄`, or a plain argument inside a statement.
- Lean's `variable` lines are `module _` blocks, or plain parameters. Comments quote Lean's syntax.

## Files

Each file mirrors the Lean file of the same name. Those that say so at the top, such as most of `Insn`, `Decode`, `Syntax` and `Virt`, follow it mechanically. They are ordinary source, which AnTT checks like the rest. To change one, change the Lean file and make the same change here. No check here shows that a definition means the same as its Lean twin, and the runner uses the Lean.

- Lemmas under `Proofs` may differ in name and number; `Proofs/Basics` differs throughout.
- Only in AnTT: `Lib` indexes a directory, `Init` and `Std` define the parts of Lean's core library that the model uses, over AnTT's native numbers, and `Proofs/Unfold` lists the definitions that proofs evaluate.
- Only in Lean: `Proofs/Instances`, and what speeds up compiled code (`Trie`, the second field of `Table`, `Hashable`).
- The Lean files under `Proofs/Encode/Forms` and `Proofs/Encode/Lines` become the proof terms in `Proofs/Encode/Terms`, so a new line or form needs a new term and an entry in `Terms/Tables`; copy a neighbour. A new definition that proofs evaluate goes into `Proofs/Unfold`.
