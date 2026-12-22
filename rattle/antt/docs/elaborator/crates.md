# The elaborator's crates

These crates elaborate the language of this specification, from the tree of a declaration group to the bytes that the kernel judges (`../kernel/wire.md`).
`antt-elab` drives them (`s1-pipeline.md`): it reads the text, lowers each group to a tree, and words what comes back.
None is trusted for "this term has this type": what they write is judged by `antt-judge`.
They are trusted for what an elaborator is trusted for: that a statement means what its text says, that the cache is told all that a group read, and that no text ends the process.
None opens a file or keeps global state.
Refusals are data, which the host words; most codes are those under `codes/`, and a fault of the crates' own carries a short sentence.

| crate | what it is | what it links |
|---|---|---|
| `antt-tree` | the data that the others hand each other | `antt-matches` |
| `antt-values` | evaluation, conversion and read-back, with blanks | `libc`, `num-bigint` |
| `antt-refiner` | from the tree of a group to what the kernel is given (§4 to §6) | `antt-tree`, `antt-values`, `antt-matches` |
| `antt-tactics` | the prelude's tactics (§4.13) | `antt-refiner`, `antt-tree`, `antt-values`, `num-bigint` |

Two crates stand beside them. They too open no file and keep no global state, but a yes rests on antt-bytes' `wire.rs`, and the cache on both: `antt-bytes` has the bytes of terms and links `antt-appendvec` alone; `antt-formats` has the layouts of checked files and interfaces, and links `antt-bytes` and `serde_json`.

**`antt-tree`.**
A declaration group is one flat tree, with names resolved and operators parsed.
The names that the core makes are printed and parsed by antt-bytes' one file on segments, which this crate compiles by its path.
All that a group learns of other declarations goes through the trait `Looks`, which records for the cache each read on which an answer may turn.
A group hands its parts to the kernel through `Looks` as it goes, and gives back `Made`: rows for the table of names, holes and findings.
A tactic's call is a task: terms go in, and a term comes back; what it asks of the core meanwhile goes through the trait `Around`.

**`antt-values`.**
It has the values, conversion and typing rules of `antt-judge` in a copy of its own, so that the kernel links no code that knows of blanks, and it evaluates terms without compiling them.
It adds blanks, a read-back to terms, a writer of the wire's bytes, and the loading of items by need.
It has `unsafe` code in one file, `src/raw.rs`; the other three crates forbid it.

**`antt-refiner`.**
It holds the bidirectional rules, the unifier, declarations, derived definitions, and the values' side of the compiler of matches (`matches/`).
The rules solve a blank only where it is forced, and a tactic that the text calls may choose one; what cannot be told yet waits, and is woken by the blank that it waits for.
One run over a group decides; a group whose holes all lie in text that no rule reads is run again as finished text, and then that run decides.
A group that is refused, or has blanks left open, is run again for the words, before that for a guess at what would fit if one is wanted, and once more as the first was if no words were found: those runs admit nothing, and may find a fault where the first met a limit.
It elaborates the text of a tactic's call and hands the tactic terms; the tactic may look at the form in which an entry is written.

**`antt-tactics`.**
Each tactic is a function from a task to an answer, on a machine of its own: `rw`, `rw⁻¹`, `simp`, `grw`, `cc`, `omega`, `search`, `grind`, `grind_qf`, `hlevel`, `assumption` and `reify`.
They get what a plug-in's tactic gets: `src/ours.rs` lists their files, and `tests/calls.rs` compiles those as another crate. The helpers in that list (`fields`, `iff`, `int`, `linear`, `rules`) are theirs alone. `antt-elab` has their rows (`elab/forms`) and words the codes of their refusals, for whichever tactic gives them.
`cap` and `first_of` are rules of `antt-refiner`.
