# long-mismatches

`long_mismatches.py` plants small slips in admitted texts to get long type mismatches, and measures whether AnTT's refusal shows where its two sides differ.
Its docstring lists its commands and options.
It needs Python 3.10 or later, and `tools/paste-back/paste_back.py` beside it, whose reader of texts and whose copies of the tree it uses.

## Why

A refusal's quoted terms can lose their middles just where its two sides differ, or a side "could not be computed".
Authors of hand-written proofs in Rattle's logic met that.
Every design for refusals had been judged on short ones: a planted `refl` gives a refusal of 437 to 496 bytes at the median.
This tool gives long ones, each with what is true of it, so that a new way of wording or cutting can be judged by running the tool on two builds.

## How to run it

```
python3 tools/long-mismatches/long_mismatches.py --antt PROGRAM --whole-antt UNCAPPED --tree . --out OUT --jobs 12 plant
python3 tools/long-mismatches/long_mismatches.py --antt OTHER --whole-antt UNCAPPED --tree . --out OUT2 --jobs 12 again OUT/rows.jsonl
python3 tools/long-mismatches/long_mismatches.py compare OUT/rows.jsonl OUT2/rows.jsonl
```

PROGRAM and OTHER are release builds of AnTT; UNCAPPED is a build whose caps are raised ("The uncapped build", below). OUT must lie outside the tree; a run first deletes `OUT/work`, `OUT/rows.jsonl`, `OUT/table.txt` and `OUT/beside`.
For a consumer's texts, `--tree` is a folder that holds the consumer's project and every library that its project file names, and `--project` is the project's folder below it.
The run prints its tables, and leaves them in `OUT/table.txt` beside `OUT/rows.jsonl`.
The same texts, options and seed give the same first slips: `slips` prints a fingerprint of them, and runs no antt. What `--deep` adds depends on PROGRAM's refusals.
`again` plants the slips of an earlier run's rows, by the edits that the rows hold, so it needs the same texts and no seed. It keeps whole what the earlier run kept, and whatever is long now. Without `--whole-antt` and `--hole` it takes the earlier run's truth: the two whole sides depend on the slip and the text, not on how a build words its message.
`list` makes of a run's rows a list for `again`: the slips, which were kept, the truth, and nothing else of the refusals.
`corpus` takes, of the rows kept whole, one of each kind, place and length in each definition, so that no one definition outweighs the rest: for a quick comparison.
Each row has the `seconds` that its one call of `antt report` took, by the wall clock, and `compare` sets two runs' seconds side by side. They mean something only for two builds that are run alike, on a box that is as busy for the one as for the other: `again --antt PROGRAM --beside OTHER` has each worker give each slip to both programs before it takes the next slip; the slip's name says which goes first. OTHER's rows are left in `OUT/beside/rows.jsonl`. `compare` then also tells the mean of what a slip takes more in the second run, with its standard error. A control, a build beside a byte copy of itself on 4,875 slips at 32 jobs: the copy took 0.0020 s more a slip (standard error 0.0018 s), where the median slip takes 0.54 s; no outcome, length, class or line of `antt check` differed.
`measure` reads a run's rows and measures them anew, with no antt: a row holds the whole error as `antt report` gives it, `antt check`'s lines for it, and the truth.

## The slips

Each slip is one small change by tokens, planted ALONE in its file: what depends on a refused declaration is skipped, so two slips would hide one another.
A row has what stood there (`was`), what stands there now (`now`), the edits, the place, and whether it stands in a definition's statement or in its proof.

| kind | what is changed |
|---|---|
| `swap` | two arguments of a call change places: two whose types the head's signature writes alike (`like_typed`), failing that two neighbors |
| `variable` | a variable of the clause's left-hand side gives way to another of them |
| `sibling` | a name gives way to another that is in scope in the file, whose signature has as many explicit arguments and the same first word in its result; those spelled most alike first |
| `numeral` | n becomes n + 1 or n - 1 |
| `constructor` | another constructor of the same data type with as many fields |
| `field` | `.0` becomes `.1`, or a field's name another field of the same record |
| `step-dropped`, `step-doubled` | a member of a chain by `$`, `∙` or `∘` goes, or stands twice |
| `argument-dropped`, `argument-doubled` | an explicit argument of a call goes, or stands twice: what a caller meets when a signature has gained or lost an argument |
| `signature-gains` | a definition's signature really gains an argument, a copy of one of its own argument types, each of its clauses gets a `_` for it, and the refusals are those of its users in the same file |
| `unfolding-dropped` | a definition's `unfolding` line goes, or one name of it |
| `refl` | a clause's right-hand side becomes `refl`: the control, since earlier measures of refusals used this slip alone |

The texts are read by layout and brackets, not by AnTT's parser, and a word is taken for an operator if some mixfix name of the tree that begins or ends with `_` has it between its underscores.
A slip that is no slip shows as a text that AnTT admits, or that stops the file, and is counted so.
First `--per-kind` slips of each kind are planted in each definition's statement and in its proof. In a definition that gave a long refusal more are planted, up to `--deep` of each kind.

## What is kept

The row's error is the first error of the first declaration that AnTT refuses, which is what an author reads first.
Every slip has a row with the error's kind and lengths.
A refusal that tells two sides (its error has `expected` and `actual`, or its sentence is "`L` ≟ `R`: does not hold") is kept WHOLE if a side has over 1,224 bytes, past which AnTT takes a middle out; of the shorter ones one in `--one-in` is kept, by the hash of the slip's name.

## The truth

AnTT's own prints cannot say what they leave out. Two things can.

**The uncapped build** (`--whole-antt`): the same source with six constants raised, so that a message's terms are printed to 256 KiB and nothing is taken out of them, and one held where it was. It is an instrument, and is never to land. `cargo build --release -p antt` takes nine and a half minutes at 12 jobs.

```
crates/antt-elab/src/report.rs     SHOWN_CAP 4096 -> 1 << 18;  SPAN_CAP 1200 -> 1 << 20;  DIFFERENCE_CAP (160, 60) and SHORTER_PART_CAP (400, 60) -> (1 << 20, 60)
crates/antt-text/src/print.rs      SHOWN_BYTES 4_096 - … -> (1 << 18) - …
crates/antt-text/src/readback.rs   SHOWN_STEPS 65_536 -> 16 << 18
crates/antt-elab/src/elab/seen.rs  one_line_of: `_ => crate::report::PRINT_CAP` -> `_ => 4096 - 1 - antt_text::print::CUT_MARKER.len()`
```

The last line keeps a choice as trunk makes it: a definition that cannot be named where the refusal stands is printed unfolded only if the result fits in a message, and else as a mark, `‹private …›`. With that room raised too, the uncapped build printed other terms than trunk: 142 of 491 long refusals of a trial had no truth.
It is asked for the same error, at the same place. What it tells is taken for the truth only if every piece of the two sides in PROGRAM's report (`expected`, `actual`) stands in the same side of the uncapped build's report: `agrees to the letter`, or `agrees` by its words, where a piece of fewer than three words is not asked.

**Words.** AnTT prints one term in two forms. Where the printer stops at its cap, that part of the term is printed long, every implicit argument written and every operator in front, `◌∷◌ 1 []` for `1 ∷ []`, and so is the other side beside it. The uncapped build stops nowhere, so it prints the short form of the same term. So texts are compared as their WORDS: the tokens in order, without brackets, without what stands in braces (but a record's), without operators, each name by its last part. An operator's operands stand in the same order in both forms. In a trial all 514 refusals with both sides within 4 KiB agreed to the letter, and 92 of the 96 with a side past it by their words.
What that gives up: a difference that lies only in an implicit argument, a level, an operator or a name's path is not seen. Two sides that differ in nothing else count as ALIKE.

**A hole** (`--hole`, and under `plant` wherever there is no uncapped build): what stands at the error's place, T, gives way to `(let lm· = (T) in ?lm)`. The hole's goal is the expected type and `lm·`'s line has the found one, each up to the 64 KiB of a goal's record. It needs no special build. It fails where the found type is decided only by the comparison that is refused, as a `refl`'s is.

Failing both, the two sides as PROGRAM's own report has them (`expected` and `actual`, or the sentence's `L` and `R`) are the truth, if nothing is cut from them.

## The measure

A type mismatch's message has a sentence, "expected type `…`, but this has type `…`", and clauses on where the two differ: "as printed, the two types differ only where one has `…` (expected) … and the other has `…` (found)", "computed as far as they go, …", "compared part by part, …". A mark, such as `…[168 bytes]…` or `…[cut: …]`, stands for what was left out of a quoted term.
A comparison that had to wait for a metavariable has another sentence, "`L` ≟ `R`: does not hold …", and clauses on "the two sides". Its report has no `expected` and `actual`, so its two sides are taken from that sentence, in PROGRAM's message and in the uncapped build's; no hole is asked for them. A row's `form` is `expected and found` or `L ≟ R`. (The tables under "What a run gave" were made before the tool read such refusals. Of that run's 39,001 slips, planted again under a later build, 676 are refused with that sentence: 169 have a side over 1,224 bytes, 59 over 4,096; of the 169, POINTED 132, IN VIEW 33, COMPUTED PAIR 2, NOT KNOWN 2, CUT AWAY 0.)
By their words, the two whole sides have a first difference. Each part of the message that quotes something of both sides is asked whether it SHOWS that difference: the words of some piece between its marks stand in the whole side over the first word that differs, on both sides. (`all`: over all from the first word that differs to the last.)
A message can quote another print of a side than the report's data has: a call, `shadow (each …)`, where `expected` has 1,539 bytes that begin `elim ((elim xs as …` (187 of the 1,530 refusals of the first run whose report has a side over 1,224 bytes). So the sentence's two sides, if something is cut from them, are held to the uncapped build's sentence, if their pieces stand in that, and failing that to the two sides of its report. A sentence that quotes both sides whole is its own truth. The parts "as printed" may be of either print: they are held to the report's sides, and then to the sentence's. `in_the_sentences_print` says whether such a part stands over the first difference of the sides as the sentence prints them, which are what a reader sees. On the first run it does for 1,132 of the 1,133 long refusals that are POINTED.
What a clause quotes of the COMPUTED sides is held to what the same clause quotes in the uncapped build's message; failing that, to itself if nothing is cut from it.
If no truth fits two quoted sides, the tool compares their heads. A head is what a side shows before its first mark, less the chunk at the cut, so it is the start of the whole side. If the heads differ at a word that both show, that is the first difference of the whole sides, and the place has `by_the_heads`. If they agree as far as both go, the place stays "not known".
A side's first piece is held to the beginning of the whole side and its last to the end: of `T ≡ T` the head stands again after the `≡`, perhaps under the mark. A part may stand anywhere.
In the tables a side's length is that of the side as the uncapped build's sentence quotes it.

| class | the message |
|---|---|
| POINTED | has a clause that quotes the two parts that differ as printed, and they show the place |
| IN VIEW | has no such clause, but two sides that it quotes, as printed or computed, both show the place: the reader has to find it |
| COMPUTED PAIR | shows the place only in a pair of parts of the computed sides |
| CUT AWAY | quotes both sides, and the place lies under a mark on one side or the other wherever it does |
| ALIKE | quotes two sides that have the same words, and no computed clause helps |
| NOTHING | nowhere quotes both sides: also where all that stands for a side is "(not shown: writing it out takes more than 65536 steps …)" |
| NOT KNOWN | there is no truth in which what it quotes stands, and the heads of its two sides agree as far as both go |

`reach` is how many bytes of `antt check`'s lines for the error a reader reads, from their first byte, to the end of the place on the second side, at the first place that serves.
The numbers of unsolved `?N` are taken off before anything is compared: `?774` of one run is `?12` of another.

**The slip's own words** are a second, weaker truth (`slips_words`): does some quoted pair hold the words that `was` has and `now` lacks in one half, and the others in the other? It fails wherever a slip shows far from itself. After "an `fsplit !` too many" a good message speaks of `feq` against `fsep`, and has no word of the slip.

## What a run gave

At 16 jobs, with trunk's release build and seed 1.
The figures marked * were counted again by separate code. The tables were made before the tool's version 3, which reads more refusals; version 4 leaves fewer "not known", and version 5 holds no sentence that is whole to another build's print.

| texts | slips | minutes | refusals that tell two sides | a side over 1,224 bytes | over 4,096 |
|---|---|---|---|---|---|
| Rattle's logic (637 files): steps everywhere, the other kinds in one definition of three, `--deep 2` | 39,001 | 32 | 25,097 | 1,504*, from 478 definitions of 191 files | 345*, from 164 definitions |
| `lib` and the three ports (556 files): steps in one definition of two, the others in one of eight | 24,528 | 9 | 17,102 | 3 | 0 |

So long mismatches are a matter of Rattle's logic, and there of the libraries whose proofs walk a program step by step.
Long, of the refusals that tell two sides: numerals in proofs 350 of 918, doubled steps 348 of 1,141, dropped steps 331 of 1,144; over both runs, swaps of two arguments whose types are written alike 155 of 1,656, of two neighbors 11 of 4,761, and a planted `refl` 0 of 5,002. (The extra slips of `--deep` raise these shares.)

| the larger side, in bytes | rows | POINTED | IN VIEW | COMPUTED PAIR | CUT AWAY | NOTHING | NOT KNOWN |
|---|---|---|---|---|---|---|---|
| 1,225 to 4,096 | 1,159 | 957 | 192 | 0 | 10 | 0 | 0 |
| 4,097 to 16,384 | 243 | 117 | 12 | 12 | 64 | 37 | 1 |
| over 16,384 | 102 | 59 | 27 | 7 | 9 | 0 | 0 |
| all | 1,504* | 1,133 | 231 | 19 | 83* | 37* | 1 |

The sentence's two sides show the place in 999* of the 1,504 and hide it in 500*.
The truth: the uncapped build agreed in 3,830 of the 3,887 rows that were kept, in 3,498 to the letter.
*A reader's word.* A reader who had not seen the classes read thirty long refusals as an author would, and gave 26 the class that the tool gives; 26 of the 27 that have a truth and quote both sides. It could act outright on 14 of the 21 that it called POINTED.
*The slip's own words* stand in the pair of 245 of the 1,462 kept refusals that are POINTED: numerals 103 of 361, steps 0 of 657.

## What it does not reach

- An unsolved `?N` counts as a word like any other, though it may stand for anything. AnTT's own matcher says nothing of a difference at an unsolved `?N`.
- In 8 of the 83 refusals that are CUT AWAY the shown pieces do differ, only later than the first place. A reader could call those IN VIEW.
- A pair that lies in what the words leave out, an implicit argument or a lone operator, is not credited: 20 of 1,160 pairs of the long refusals. About 12 of them point at `𝓤` against `record {op = 𝓤.op; …}`, its η-expansion, which comes before the real difference.
- The first place where two prints differ is not always what an author must mend. Two sides can differ at many places, and the first may follow from a later one.
- "Shows" asks for the first word that differs, not for enough around it to understand it. A pair's halves begin at or near the difference, so a pair that is cut further on still "shows" it: the table "is all of that shown somewhere" is the stricter count.
- A slip by tokens is not an author's slip. Nobody has held the spread of kinds against what authors do.
- In a definition that gave one long refusal many more slips are planted, so the long rows come from fewer definitions than their number suggests: the table says from how many.
- `signature-gains` reads the users in the same file alone.
- A mismatch at a boundary ("this λ's body is `…`, but the extension (path) type requires `…` there") also tells two values, and is not read: 44 of the first run's refusals.
