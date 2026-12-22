# Library fixture `incr` — known answers for incremental checking

Every other library in this tree tests that something CHECKS. This one exists so that a change
to how much `antt check` reuses from its cache can be held to KNOWN answers: each module is small
and depends on the others in a stated way (through a type only, through a body, through a
fixity, through an implicit argument's name, through a constructor spelling's candidate set,
whatever the order in which its imports bring the candidates in, through an import's alias,
through a block's numbering, a where block, an `open`, a derived definition, a `ruleset`, a chain of two
modules), said in its own header comment. The incremental-checking oracle
(`crates/antt/tests/incremental_oracle.rs`) runs over it as one of its trees: that asserts
SOUNDNESS (a cached check equals a fresh one) for every kind of edit. The table below is the
PRECISION half — which declarations a given edit must re-elaborate and which it must be able to
reuse — written down before the reuse rule that is to meet it exists; the rule's change turns
its rows into assertions one at a time, and a row it cannot meet is either a bug or a decision
to record here with its reason.

Every module is an `accept` fixture of the surface gate as well, so the tree always checks.

**`EDITS.jsonl` is made by a program: write it anew after a change to a module here, or to a kind of edit.** It holds every edit that the
oracle makes of this tree, a line an edit: the kind, the site, the file, the byte range, the new text. A test inside antt-elab
(`crates/antt-elab/src/tests/edits.rs`) makes those edits under a HOST, which builds these modules through the surface builder, at tickets
and at ranges of the text, and holds a check from the groups' records to one from nothing. The oracle cannot do that itself: what turns a text into
calls of the builder is private to antt-elab. The oracle's test `the_edits_of_the_fixture_are_written_down` fails if the file is not what it would write
today, and says how to write it: `ANTT_ORACLE_REWRITE=1 cargo test -p antt --test incremental_oracle the_edits_of_the_fixture_are_written_down`.

Rewrites, Eliminates, Matches, Opens and Searches (and Shapes and Hidden, which they import) have no rows in the table
below. They are here for the oracle's test `incremental_oracle_every_edit_of_the_fixture`: the first five's declarations make the elaborator look into an IMPORT's
declarations (a constructor's fields, a record's fields, a body) that their own text does not name.
Paths, the two modules below it, NamesByPath, PathsNamed and PathsNamedBeside have no rows either, and are here for the same test: whether a path may be written hangs on the
`pub` of the `mod` lines below Paths, and when one loses its `pub` the items that the path names have not changed.
NamesByPath and PathsNamed are one text under two names, one that sorts before the modules that it names and one that sorts after: that fault showed in the second alone.

## The import graph

```text
Base ← Defs ← TypeOnly, Unfolds, Named, Where, Mid
Mid ← Top
Base ← Ops ← ParsesWith, NeverUses
Base ← Blocks, Recs, Cands
Base ← Order               (two definitions whose order of admission decides a third's steps)
Base ← StandsUnder ← StandsF;  Base, Mid ← StandsQ;  Base, StandsF, StandsQ ← Stands   (two modules whose heights decide a third's body)
DerivA ← DerivB            (`hlevel` over derived definitions; DerivB lists DerivA's lemma)
DerivP                    (imports nothing: what is derived for a type with parameters, and users in a block)
Twins                     (imports nothing: two data types)
Base, Twins ← Spelled     (two constructors of two data types under one spelling)
Base, Twins ← Lines       (the same through two `use` lines of one module)
Prints                    (imports nothing)
Base, Prints ← Aliased    (two imports under aliases, one name that both export)
Base ← Sets ← UsesSets ← SetsAbove   (`ruleset`s: a set, a set with a `←` member, sets that list sets, across modules)
Base ← Does               (a `do` block, which names `◌>>=◌` and `◌>>◌` with no token of its own)
Base ← Shapes             (declarations to look into: parameters, an indexed family, a path constructor, nested records)
Base, Sets, Defs, Shapes ← Rewrites   (`rw`, whose search goes under constructors, through records and into definitions)
Base, Shapes ← Eliminates, Matches    (`elim`; clauses: what the clause compiler asks of a data type)
Base, Shapes ← Opens      (an `open` of a value reached by projections: two records that only the elaborator looks up)
Base ← Hidden ← Searches  (`rw` and `simp` search a value whose constructor's field type their text does not show)
Base ← HeaderNames;  Base ← HeaderOps;  Base, HeaderOps ← HeaderPasses ← HeaderPassedTo   (a `use` line that names a record's field, which no declaration of its module uses)
Base, Twins ← Names ← NamesByName, NamesDotted, NamesOwn, NamesPrinted, NamesMidway ← NamesFar, NamesPrintedFar, NamesPrintedWhole, NamesPrintedPackage   (a module's TABLE: rows that are named, printed, passed on, or used by nobody; and a whole name that is printed where the module itself has, or gets, something named `incr`, as the library is)
Paths, Paths.Inner, Paths.Inner.Deep ← NamesByPath, PathsNamed, PathsNamedBeside   (modules named by a path with no `use` line: by the whole path, and down from a line's qualifier)
```

## Expected answers, per edit

"Re-elaborates" lists what a correct rule MUST re-elaborate (reusing any of it is unsound);
"reusable" lists what a precise rule CAN install from its records (re-elaborating it is merely
wasteful). Declarations not named are untouched files' declarations that nothing connects to
the edit. A declared fixity is part of the group that declares the operator, so it is in that
group's key. A group's key does NOT cover the names declared above it or its imports' export
sets: which declaration each written name denotes (and each constructor spelling's candidate
set) is decided by the scope checker on every check and is part of the hashed group, so a
declaration inserted above a group, or an export added to an import, re-elaborates only the
groups whose names now resolve differently — with two further facts recorded per group: how
each constructor its report PRINTS is qualified (Prints), and the relative ORDER of the
module's own definitions above it (reordering two declarations re-elaborates the groups that
stood below both of them; inserting or removing one re-elaborates nothing else). The table's
standard is the designed rule's
READS, not ideal semantics: a declaration whose type names a data type reads that type's whole
interface record (its constructor list included), so it re-elaborates when a constructor is
added even though reusing it would be sound — such cases say "(sound to reuse, but read)".
Rows marked (test) are pinned by crates/antt/tests/incr_reuse_precision.rs.

| Edit | Re-elaborates | Reusable |
|---|---|---|
| Defs: `double`'s body changed to a DIFFERENT term of the same type and the same closed values, `double n = n + n + zero` (`(n + n) + zero` is not judgmentally `n + n` for a variable, but `double one` still computes to `two`) | `double`; Unfolds.`double-one` and Top.`p` (they unfold it — p through Mid.`g`'s body), both still admitted | TypeOnly (applies double, never unfolds it); Mid.`g` (its admission reads double's type only — the assumption the via chain rests on, and the first thing to confirm); Named; Where.`quad` (reads double's type) and `after` |
| Defs: `double`'s body wrapped in parentheses, `(n + n)` | nothing: redundant parentheses are not part of a group's key, and were the group re-elaborated it would give the same kernel item, so every read of it still holds | everything |
| Defs: `double`'s TYPE changed to `ℕ → ℕ → ℕ` (keeping the clause `double n = n + n`, whose right-hand side now has type ℕ where ℕ → ℕ is expected: `double` is REJECTED) | `double`; every reader of it, all then rejected as dependents of an unadmitted declaration: TypeOnly.`viaType`, Unfolds.`double-one`, Mid.`g` and so Top.`p`, Where.`quad` and so `after` | TypeOnly.`apply` (does not name double); Named |
| Defs: `idAt`'s implicit binder renamed `x` → `x'` (with its clause label) | `idAt` (its interface record carries the implicit's name); Named.`v` (applies `{x = …}` by name; rejected afterward) | everything else, in particular every user of `double` |
| Does: the body of `◌>>=◌`, or of `◌>>◌` (test) | that definition; Does.`ran` (its block stands for applications of both, and its path unfolds them; rejected after either edit) | Does.`aside` and the other of the two |
| Ops: `infixr 7 ◌⊕◌` → `infixl 7` (test) | Ops.`◌⊕◌` (the fixity is part of its declaring group); ParsesWith.`assocR` (parses by it; rejected under infixl) | NeverUses.`plus` (names the operator whole; a definition's fixity is not in its interface record) |
| Ops: `infixr 7 ◌⊕◌` → `infixr 6` (test) | Ops.`◌⊕◌` | ParsesWith.`assocR` (`a ⊕ b ⊕ c` still associates to the right, so its scoped tree and reads are unchanged — nothing else of level 6 or 7 is mixed in) and NeverUses.`plus` |
| Base: a constructor `one' : Bit` ADDED to `Bit` (test) | `Bit`; Cands.`b₁` (sound to reuse, but read: its type names Bit, whose interface record lists the constructors) and Cands.`n₀` (sound to reuse, but read: each CANDIDATE of the spelling `zero` is a Scope read, and Bit.zero's record folds Bit's declaration hash) | every module not naming Bit or a constructor spelling Bit shares — Defs, for one |
| Base: a third data type `data Trit … zero : Trit …` ADDED at the end (a new constructor spelled `zero`) (test) | `Trit`; Cands.`n₀` and Cands.`b₁` (the candidate set of the spelling `zero`, part of their groups' keys, changed) | everything else — Base's own `one`, scoped before Trit is declared, included |
| Base: constructor `zero` of `Bit` REMOVED | `Bit`; Cands.`b₁` (uses it: rejected) and Cands.`n₀` (its candidate set for `zero` shrank, though it resolves the same) | everything else — Cands is the only module naming Bit |
| Blocks: a `mod _ (j : ℕ) where …` block INSERTED between `above` and the existing block | `inBlock`, `alsoInBlock` (their block is renumbered), `below` (sound to reuse, but read: alsoInBlock's interface record carries its block number) | `above` |
| Blocks: a plain definition inserted between `above` and the block (test) | nothing but the new definition | `above`; `inBlock`, `alsoInBlock`, `below` |
| Blocks: a second module named on a `use` line, and a definition at the end (test) | nothing but the new definition | all that stood |
| Where: `dd`'s body edited inside `quad`'s where block | `quad` (dd is part of its group) | `after` (applies quad, does not unfold it, and quad's item keeps its type); every other module |
| Recs: a definition inserted between `origin` and the block (test) | nothing but the new definition | `origin`; the `open` group, `taxi`, `originTaxi` — although `taxi`'s scoped form names the token `px` of the `open` line, its hashed text does not reach back to it |
| Named: `one` added to the group of its `from incr.Base use …` line (test) | nothing | `v` |
| Named: the two items of its `from incr.Base use …` line exchanged (test) | nothing | `v` |
| Order: `idf` and `idg` swapped (test) | `keep` and `picked` (as in the next row); `picked` takes other steps, which only the order of the two decides | `idf`, `idg` |
| StandsUnder: the marked text added (`from incr.Mid use g` and a declaration that uses `g`) | Stands.`picked`, which gets another body, `keep (q one) refl` for `keep one refl`: StandsF now stands higher than StandsQ, and only that decides it (which of the two modules stands higher is one of the reads recorded for `picked`'s group, and Stands' cached file keeps it in its head, on a `--@ stands` line); StandsUnder.`under` (sound to reuse, but keyed: the modules that a file's `use` lines name are in the key of each of its groups) | Stands.`keep`; StandsF.`f`; StandsQ.`q`; every other module |
| Defs: `double` and `idAt` swapped, with a third definition `later` below both (test) | `later` (the module's definitions above it no longer stand in the recorded relative order — conversion unfolds the newer of two definitions first, so its step figures, or a solved implicit's term, could differ) | `double`, `idAt` (neither can reach the other) |
| Defs: `later`, standing last, moved up above `idAt` (test) | nothing (`later` keeps its key and reads, and of what stood above it when recorded only `double` has been admitted when it is judged, in the recorded order; `idAt` cannot reach what was declared after it; a group below `later`'s old place, had there been one, would re-elaborate: it had both above it, now in the other order) | everything |
| Prints: `data E : Type 0 where c : E` inserted above `viaWhere` (test) | `E`; `viaWhere` (the note on its `search` prints the constructor: `c` while `D` alone declares a `c`, `D.c` once `E` does too) | `D`, `Path`, `idD`, `pc` |
| Prints: `data E : Type 0 where e : E` inserted above `viaWhere` (test) | `E` | everything else, `viaWhere` included |
| Base: a field `pz : ℕ` added to `Point` | `Point`; Recs.`origin` (its record literal lacks the field: rejected), the `open` group and `taxi` (Scope reads of Point, whose field list changed), `originTaxi` (reads `origin`, now unadmitted, and `taxi`) | every module not naming Point |
| Mid: `g`'s body changed to another term of value two, `g = suc one` (Mid imports `suc` for the purpose) | `g`; Top.`p` (unfolds g) — still admitted | Defs, and everything else |
| any module: a comment or blank line added between groups | nothing | everything — byte offsets below the edit move, which records re-anchor rather than re-elaborate |
| any module: a comment or blank line added INSIDE a group | that group alone (its own text, first token to last, is part of its key — so that its report and sites reproduce at exact positions) | everything else |
| DerivA: a constructor `t3` added to `Tri` | `Tri` and `Tri-isSet`; `pick0` (sound to reuse, but read: its type names Tri); DerivB's `Tagged` (its field's type names Tri) and so `Tagged-isSet`; `one-tag` (names `t1`, a constructor of the changed Tri) | nothing in these two modules; every module not importing DerivA |
| DerivA: `pick0`'s body changed to `t2` | `pick0` | everything else, DerivB whole |
| DerivP: a constructor `snoc` added to `List` | `List`; `List-isSet`, `head`, `heads`, `inBlock` (they name it); `Kept` (a field's type names List); `below` | `Path`, `plain` |
| DerivP: `heads`'s variable `e` renamed | `heads` | everything else |
| DerivP: `plain`'s body changed | `plain` | everything else |
| Aliased: the aliases of its two imports exchanged (`use incr.Base as Q`, `use incr.Prints as P`) (test) | `first` and `second` (a group's key holds what its qualified names resolve to: `P.Path` is now Prints's), both still admitted; `n` (`P.ℕ` is no longer there: rejected) | every other module |
| Spelled: `ls as s, rs as s` in its import turned round to `rs as s, ls as s` (test) | nothing (the spelling `s` has two candidates, of two data types; a group's key holds them in one order, which no line decides) | `pick`, `sel`, `pick-is-ls` and `sel-r0`; every other module |
| Lines: its two `from incr.Twins use …` lines exchanged (test) | nothing (as in Spelled) | `pick` and `pick-is-ls`; every other module |
| Sets: `+-zero`'s first clause changed to another proof of the same type (test) | `+-zero` | every set, and every declaration that names one, in UsesSets and SetsAbove too: a set's row covers its members' signatures, never their proofs |
| Sets: `suc-+`'s TYPE changed, its two arguments exchanged (test) | `suc-+`; `Turned` (it lists it); UsesSets.`Mine` (it lists `Turned`) and `byTurned`; SetsAbove.`byMine` | `Right`, `Nested`, `here`; UsesSets.`byRight`, `byNested` (no member of theirs changed) |
| Sets: `+-zero` dropped from `Right`, a third member added to it, or its two members exchanged (test) | `Right`; `Nested` (its row covers `Right`'s); `here`; UsesSets.`Mine`, `byRight`, `byNested`; SetsAbove.`byMine`, two sets and two modules away | the lemmas; `Turned`, UsesSets.`byTurned` |
| Sets: the mark `←` taken from `suc-+` in `Turned` (test) | `Turned`; UsesSets.`Mine`, `byTurned`; SetsAbove.`byMine` | the lemmas; `Right`, `Nested`, `here`; UsesSets.`byRight`, `byNested` |
| Names: a `pub` definition, or a `pub` operator with its fixity, of a name new to the tree inserted; `spare` removed, or its `pub`; the held line `pub from incr.Base use two` added | the new definition alone | every declaration of every other module. **And no other module need be opened**: no text names the row, and no report prints it. (Earlier a checked file was held to the whole table of each module that it imports, and NamesByName, NamesDotted, NamesOwn, NamesPrinted and NamesMidway were each read, scoped, installed from their records and written again.) |
| Names: `use incr.Twins as T` marked `pub` | nothing | every declaration of every module. But NamesPrinted is opened and read again: its header has a qualifier for Names and its report prints an item, which could now be written behind the new row, `Names.T.x`. No other module need be opened |
| Names: the held text `abbrev pub own : ℕ` added | `own` of Names alone | NamesOwn's `own` and `usesOwn`: a module's own declaration is looked up first, and `Names.own` is written nowhere |
| Names: a `pub` data type with a constructor `tag` inserted | Names.`Loop`, which writes `tag`; NamesPrinted.`viaWhere`, whose report prints `tag` and writes it nowhere: `Names.tag` is no longer one row | NamesByName, NamesDotted, NamesOwn, NamesMidway, NamesFar: none names or prints the spelling |
| NamesMidway: the held line `pub from incr.Names use tag` added | NamesPrintedFar.`viaWhere`, whose report printed the constructor by its whole name and now prints `NamesMidway.tag`: what the display found missing in a table is there now; likewise `viaWhere` of NamesPrintedWhole and of NamesPrintedPackage | NamesFar.`far`; every other module |
| NamesMidway: the held line `pub from incr.Names use tag as t` added | nothing | NamesPrintedFar.`viaWhere` too: an item's `as` name is never written |
| NamesPrintedWhole: the held line `from package.incr.NamesMidway use kept as incr` added | `viaWhere`, whose report printed the constructor as `incr.Names.tag` and now prints `package.incr.Names.tag`: `incr` no longer leads to the library | every other module |
| NamesPrintedWhole: the other held text added, a definition `incr` | the new definition; `viaWhere`: `incr.Names.tag` becomes `package.incr.Names.tag` here too | every other module |
| NamesPrintedPackage: the definition `incr` removed | `viaWhere`, whose report printed `package.incr.Names.tag` and now prints `incr.Names.tag` | every other module |
| Names: `pub` taken from `pub use incr.Base as B` | NamesDotted.`through` (`Names.B` is no longer there: rejected) | NamesDotted.`dotted`; every other module |
| Names: `pub` taken from `pub from incr.Base use ℕ, zero, suc, one, Path` | all that names one of the five through Names: NamesByName.`byName`, both of NamesDotted's and of NamesOwn's; NamesMidway's line, with it `midway`, and NamesFar.`far` (rejected) | NamesPrinted.`viaWhere`, which names none of them |
| Base: the field `px` taken out of `Point` | every declaration that names `Point` or `px`; **and HeaderNames, whose `use` line alone names `Point.px`**: the line is refused and the file stops. (Before the change that wrote this row the module's checked file was held valid: a member is no row of a table, and no declaration had read it.) | what names neither |
| Base: `pub` alone taken from the field `px` | every declaration that names `px`; **and HeaderNames**, likewise | what names `Point` and not `px`: a record's hash has its fields' names, and no field's `pub` |
| Base: the same two edits of the field `py` | likewise HeaderPasses, and HeaderPassedTo, whose import has stopped | as above |
| HeaderOps: the fixity of the field `◌⊛◌` changed | `Acts`; **HeaderPasses**, whose table has the row `◌⊛◌` with that fixity; HeaderPassedTo.`infixed`, which is read by it | HeaderPasses.`passesThemOn`, HeaderPassedTo.`takesIt` |
