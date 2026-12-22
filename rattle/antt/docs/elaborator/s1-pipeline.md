*Part of the AnTT elaborator specification; [`README.md`](README.md) in this directory is the entry and indexes the chapters.*

## 1. Pipeline and crate boundary

### 1.1 Crates

None of these is trusted for the typing of terms, but for the session's door to the kernel and its cache (`docs/what-accepted-says.md`); the kernel that decides is `antt-judge`, behind a boundary of bytes (`docs/kernel/judge.md`, `wire.md`).

| crate | what it does | chapters |
|---|---|---|
| `antt-tree` | what crosses between the parts: the tree of a group, rows of the table, the looks at other declarations, a tactic's task, findings, what a group gives back | |
| `antt-values` | the elaborator's own copy of the kernel's evaluator and conversion, with blanks; read-back; the writer of the wire's bytes | §5 |
| `antt-refiner` | the core: from the tree of a group to the parts that the kernel is given | §4, §5, §6 |
| `antt-matches` | the compiler of matches, over a trait that the core implements | `matches/` |
| `antt-tactics` | tactics, each a function from a call's task to a term | §4.13 |
| `antt-elab` | the front end (lexer, layout, parser, scope, operators), and the session: files, modules, tables, the cache, the choice of kernel (`door` is in `antt-text`), the words of messages, reports, the formatter, editors, plug-ins, the prelude | §2, §3, §7 |

[`crates.md`](crates.md) says more of each.
Surface files are `.antt`; the core format (`.core.antt`, crate `antt-text`) serves fixtures and `antt print`.
One rule of §4 has one site.
A rule uses conversion, head forms, binding, evaluation, and term constructors whose premises it has just established (Slattery–Sterling §4; cooltt's refiner is the model).

### 1.2 Phases, and what flows between them

```
bytes ─lexer, layout, parser→ concrete tree ─names, operators→ syntax tree ─lowering→ one Tree for each group
Tree + looks ─core→ parts (items, questions) ─wire→ kernel: yes | no | limit
             ╰→ rows, findings, goals, open blanks, notes, hovers ─session→ report
```

1. **Lexer and layout** (§2.1, §2.2): tokens with byte spans, and virtual block tokens by the offside rule.
2. **Parser** (§2.3, Appendix A): declarations, binders, brackets; an expression is an *application sequence*, whose operators are not yet known.
   Comments and line breaks are kept for the formatter.
3. **Names and operators** (§3, §2.4): each name is led to its binding, each sequence becomes an application tree.
   A *group* is a declaration, or a `mutual` block.
   What hangs on a type (the names that an `open` line brings) is asked of the core.
4. **The core** (§4 to §6) reads one group in one task.
   All that it learns of other declarations comes through a *look*, which records its read for the cache: rows (kind, skeleton, levels, marks, what determines an implicit), and items, loaded when first needed.
   It puts each item and question to the kernel as it is finished, and withdraws all if the group is refused.
   Its terms, reads and limits are a function of the group and of what it read.
5. **The session** enters the rows, and words what the core found: a refusal is data (kind, code, place, parts), and the core makes no sentence but for a fault of its own.

A lexical or parse error stops the file.
A scope or fixity error rejects its group, and later groups that name what it would have declared are skipped (§3.4 lists the few errors that stop the file).
So it is with an elaboration error; under `--allow-holes` later groups are read against the signature, if only the body was refused.

### 1.3 What the elaborator shares with the kernel

With the kernel that decides, nothing but bytes.
`antt-values` began as a copy of `antt-judge` and follows its rules of evaluation and conversion, so that what the core finds equal the kernel finds equal; a fault in the copy admits no ill-typed term, but it can refuse a right text, cost time, or fill a blank or an instance otherwise, and so change what a statement means.
It adds blanks (§5.1): a stuck head that the readers of values resolve once it is solved, and a host that conversion asks (§5.8).
Items come into it on trust, as the kernel has admitted them.
The session reads each item into its own terms and puts it through the doors that all items take, so what is printed and cached is what was judged.
The core holds what the session has kept of an item to the bytes that it put; the body of a sealed definition whose type ends in a path, `unfoldable` or not, only in builds that test AnTT.
The wire has no blank, so none reaches the kernel.
What goals, messages and `antt nf` show is computed on the copy too, and printed from the session's terms.
The core evaluates only what it has checked (§5.3, G1), or what the kernel has admitted.

### 1.4 The prelude and the library

**[extends]** A few declarations the elaborator itself refers to must exist under identities it knows: `Id`/`refl`/`J` (the kernel's identity family, `docs/kernel/indexed-families.md`; needed by `matches/` §7), `tr : (P : (b : A) → Type κ) → Id A a b → P b → P a`-style transport and the symmetric eliminator `J' A b (P : (a : A) → Id A a b → Type κ) (d : P b refl) a e := J A a (λ b' e'. (Q : (a' : A) → Id A a' b' → Type κ) → Q b' refl → Q a e') (λ Q d. d) b e P d` (generalizing the *parameter* endpoint; it computes on `refl` exactly because `J` does, at the cost of a motive one universe up), and `Unit`/`tt` at every level (universe padding, §6.7; `Unit {ℓ}` is the record with no fields — a unit type with η — and `tt = record {}` a definition naming its element).
They are written **in surface syntax** in `antt-elab/prelude/Prim.antt`, compiled into the binary, elaborated into every session before the user's file as module `Prim`, and open in every file with no line in its header (docs/packaging.md §1.1): every name is in scope bare, where anything that the file declares or brings in hides it, and through the module's name as `Prim.Id` — which reaches the prelude unless the file declares or binds a name `Prim` itself, which then hides the qualifier; `package.Prim.Id` reaches it whatever the file binds.
The compiler of matches refers to them by the `DataId`/`DefId` they received.
Everything the surface page calls "library" (`PathP`, `◌≡◌`, path `refl`, `ap`, `sym`, `transport`, `ua`, `◌≃◌`, `iso_to_equiv`, …; `surface-syntax.md` §1.6) is ordinary files under `lib/src/` (`Path.antt`, `Equiv.antt`, …) shipped beside the binary and imported explicitly — not prelude. The copies that `hlevel` and the derived definitions name are the built-in module `Prim.Derive` (`prelude/Derive.antt`), which is not open.
The one exception is the vocabulary every ported development must AGREE on — `IsProp`, `IsSet`, `⊥`/`¬◌`/`Dec`, the propositional truncation (`Lem`, `Ac` are `Prim.Axiom`'s, below) — which lives in Prim although the elaborator never looks at it ("As built" below); `Path`, further below, is a second exception.
The kernel's own three shape definitions for V types — `Fiber`, `IsContr`, `Equiv`, positional (`docs/kernel/universe.md`) — ARE prelude: builtins, hence `Prim`'s (the "As built" note below); the library's `◌≃◌`/`IsContr` are written to the same shape and convert with them, and `from std.Equiv use IsContr` hides the prelude's, as every name that a `use` line brings does.

*As built.*
`crates/antt-elab/prelude/Prim.antt` holds `Id`/`refl`, `J` (defined as `elim p as P [ refl ↦ d ]` — the eliminator with a written motive over the index and the scrutinee, §4.10), `tr` (`tr A a P b e : P b → P a`), `J'` (as above), the private `coerced` (`coe` under a name, which `rw` and `simp` write at a goal) and `Unit`/`tt` (the zero-field record and its element), and the STATEMENTS `IsProp`/`IsSet` (HoTT Book 3.3.1 / 3.1.1 over the path type written out), `⊥`/`absurd`/`¬◌`, `Dec`/`yes`/`no`, `Discrete`, the propositional truncation `∥◌∥₁`/`∣◌∣₁`/`squash₁` with `∥∥₁_rec` into a mere proposition, and — not here but in `Prim.Axiom` (the paragraph below) — the classical principles `Lem {ℓ} = (P : Type ℓ) → IsProp P → Dec P` (Book (3.4.1)) and `Ac {ℓ ℓ'}` (Book (3.8.3): a set-indexed family of sets each merely inhabited merely has a section) as TYPES, which a module may take as parameters and which that module's axioms `lem` and `ac` inhabit (`fixtures/surface/accept/core/PrimClassical.antt`); `session::prelude` elaborates it through the same scoper and admitter as the user's file, before it, into the same tables, and adds to its exports the KERNEL's three builtins `Fiber`, `IsContr`, `Equiv` — taken into each session unchecked (`crates/antt-terms/src/prelude.rs`) as `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv` (`docs/kernel/universe.md`), with no text here — so that they too are open in every file, shadowable by a file's own (`surface-syntax.md` §1.5's `Fiber`/`IsContr` simply shadow them) and reachable as `Prim.Equiv` (all builtins act as if they live in some module, e.g. `Prim`; `fixtures/surface/accept/core/KernelBuiltins.antt`); its names are made visible to the file as session imports (so a file's own `refl` — the cubical library's, say — shadows the prelude's), and the kernel knows them as `Prim.Id`, `Prim.J`, … (`antt nf` reaches the definitions among them by those names).
`Checked.prim` carries their ids for the compiler of matches.
`Prim` is a module qualifier like the name under which a `use` line brings a module, so a prelude name the file shadows stays reachable as `Prim.X`, and is printed so (elsewhere it is printed bare); a file's own CONSTRUCTOR of a prelude constructor's spelling (a `refl` of some other family) hides the prelude's rather than overloading with it, as any declaration of the file hides what the prelude brought.
The prelude's declarations are not counted among the file's in the report; their sites carry the sentinel file id `PRIM_FILE` and hover marks them `(prelude)`.
Three consequences of the prelude being session imports behind the file's own blocks, stated as the user meets them: a file's declaration of `refl` covers the prelude's in the whole file: a use below it means the file's, a use *above* it is refused, and `Prim.refl` names the prelude's anywhere; `refl`, `yes`, `no`, `∣◌∣₁` and `squash₁` are constructor names in every file, so in a pattern they are constructor patterns (of `Id`/`Dec`/`∥◌∥₁`) and cannot be pattern variables (unless the file has declared its own non-constructor of that spelling above, or a `use` line brings one); and a file that declares a data type or a record spelled `Prim` gives up the `Prim.X` path from that declaration on (the scope error says so; a record `Prim` makes `Prim.X` its field path instead).
A line `from M use x` of a spelling that the prelude also has HIDES the prelude's, as a declaration would (docs/packaging.md §1.2 item 5; this is what keeps `from std.Equiv use IsContr` unambiguous beside `Prim`'s `IsContr`).

*As built — `Path`.*
`Prim` holds `Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ`, an abbreviation of the extension type `(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]`.
The rest of the path vocabulary stays the library's, because nothing in AnTT depends on the library's names.
`Path` is different: it is the word that the printer writes for a path type that the kernel holds unfolded, in a goal's "(unfolded: …)" and in the terms that a refusal quotes, and a file should be able to read what AnTT prints.
`lib/src/Path.antt` and the cubical port declare the same two lines, so all are one type, and theirs hide the prelude's wherever they are declared or brought in (`fixtures/surface/accept/core/PrimPath.antt`, `AFilesOwnPathHidesThePreludes.antt`; `crates/antt-elab/src/tests/prim_path.rs` reads a goal's printed text back).
In a file whose own `Path` means something else, and under a variable spelled so, AnTT prints `Prim.Path A a b` (otherwise the printed word would be read as the file's).

*As built — `Prim.Axiom`.*
The classical principles are not in `Prim`.
`crates/antt-elab/prelude/Axiom.antt` holds `Lem {ℓ}` and `Ac {ℓ ℓ'}`, `PropResizing {ℓ ℓ'} = (P : Type ℓ) → IsProp P → (Q : Type ℓ') × IsProp Q × (P → Q) × (Q → P)` — resizing from ℓ to ℓ′: HoTT Book Axiom 3.5.5 stated per proposition as logical equivalence (under univalence the same as the Book's "the inclusion is an equivalence", by Lemma 3.3.3, and itself a mere proposition), one statement per pair of levels since levels are schematic and not cumulative, its upward instances theorems and its downward ones axiom-strength — and the THEOREM `Lem→PropResizing {ℓ ℓ'} : Lem {ℓ} → PropResizing {ℓ, ℓ'}` (Exercise 3.10: by cases on the decision, `Unit {ℓ'}` or the empty proposition `Unit {ℓ'} → ⊥`).
`session::prelude` elaborates it after `Prim` and `Prim.Derive` into the same tables (`session::builtin_module`: kernel names `Prim.Axiom.…`, the prelude's names in scope as in any file), and its table is that of the built-in module `Prim.Axiom`: present in every session with no file behind it, like `Prim` — the import graph has no node for either (`session::is_builtin_module`), artifacts record neither as an import (the build stamp covers their text) — but NOT open: a file that takes a principle as a parameter, `(lem : Lem {ℓ})`, writes `from Prim.Axiom use Lem` (the scope error for a bare `Lem` says which line to add).
The module also has the axioms `lem {ℓ} : Lem {ℓ}` and `ac {ℓ ℓ'} : Ac {ℓ, ℓ'}`, and `resize`, proved from `lem`: a file writes `from Prim.Axiom use lem`, or the path `Prim.Axiom.lem` with no line, and takes no parameter.
The ports import it where they use `Lem` / `Ac` (of the libraries in lib/ only `reals-classical` accepts the axioms); hover marks its signatures `(Prim.Axiom)` (sentinel file id `AXIOM_FILE`), and the printed name `Prim.Axiom.Lem` is read where it is written into a file; `fixtures/surface/accept/core/PrimAxiom.antt` pins `PropResizing {0, 0}`'s normal form and uses the theorem, `reject/core/AxiomNotImported.antt` the error.

### 1.5 Determinism

Same input bytes and same binary ⇒ same kernel terms, same admitted names in the same order, same report bytes but for the times (`elab_micros`, `kernel_micros`), with the cache in one state.
A file alone, its library in one session, a run over the cache and one without take the same steps and solve to the same terms.
What can differ, never a verdict of the theory: where an import cycle is reported and the order of what a host builds by its own calls (`docs/tooling.md`, "Two things differ and are meant to"); what goes by threads or lies at a limit of the process (`docs/parallelism.md`, "The exceptions", "Known edges"); and that what is taken from the cache reports the figures of the run that recorded it.
No hash-map iteration order reaches output (the elaborator's hash maps expose no iteration); goals and refusals show a metavariable by its number in the declaration, `?1`; generated definitions have the fixed names of Appendix B.
Among the flags of `antt check` (`antt help` lists them all) these bear on what is accepted or on when a check is refused, each one explicit:
- `--allow-holes` admits a definition with holes, or with a refused body, by its signature alone (s5 §5.7);
- `--allow-axioms` accepts the axioms that it names;
- `--no-cache` turns the cache off, so that everything is elaborated and checked in this run; without it, what the cache holds of unchanged text is admitted on its recorded verdicts without a kernel check (docs/packaging.md §4.3a);
- `--step-limit` sets the most steps one task may take before it is refused `ResourceLimit` (s7 §7.2 has the one case in which a fault that was already found is told instead), `--memory-limit` the most memory its values may take, and `--arena-nodes` the room a session has for term nodes;
- `--allow-native-ext` enables the native extensions it names: what an enabled one computes is trusted, not checked.
  A file that names no extension's module and calls no `omega`, `grind` or `grind_qf` gets the verdicts of the theory and the step counts that it gets without the flag.

The project file's lists `axioms` and `native-extensions` do what `--allow-axioms` and `--allow-native-ext` do, `--interfaces` and `--recheck-links` let an interface file stand for a module, and `--process-memory` stops a run with no verdict. With none of these given there is one behavior.
(The kernel's lowering contract, `docs/kernel/lowering-contract.md` ¶1, states the aim that these are the exceptions to: "the lesson being simply to have no modes".)
