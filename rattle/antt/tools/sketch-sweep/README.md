# sketch-sweep

`sweep.py` makes each clause of AnTT's accept fixtures a hole in turn, and runs two builds of AnTT on every text so made: the build before a change (the base) and the build with it (the head).
Its last line says how many of these sketches end differently on the two builds, names them, and says what they cost in steps.

## What it is for

AnTT's user works by sketches: a declaration that still holds a hole `?`, checked with `--allow-holes`, and filled in piece by piece.
The fixtures, `lib` and the ports are nearly all finished text, so the gate (`./devloop.sh`) says little about what a change does to a sketch.
This tool makes several thousand sketches out of texts that AnTT accepts, so each is a sketch of something right.
About a quarter of them end in `rejected:user` on both builds: not the declaration with the hole is refused, but another one that needs the clause that is gone, such as a test by `refl`.
They are compared like the rest.

**Its first finding.**
A change to which variables a hole lists passed its author's test sets and a comparison over all finished text.
The sweep then showed that four right sketches went from `accepted:with-holes`, at under a million steps, to `step-limit`, at fifty million (with 8 GB they run out of memory first), and that a new debug assertion failed on eight others.
That change did not land as it was.
The four, which AnTT accepts with their holes:
`clauses/AShortChainIsWrittenOutInACompiledCase:30`, `clauses/ASolutionMetOnceIsWrittenOutInACompiledCase:25`, `clauses/ACompiledCaseIsCutOnceTheSharedSolutionThatItNamesIs:37` and `hits/IndexedRecursionBeneathCircles:58`.

## When to run it

Run it on a change to the elaborator, the clause compiler or the unifier (`crates/antt-elab`), beside the gate or after the landing.
It is a reminder, not a gate: no landing waits for it, and the gate runs only `--cases`, which takes a few seconds and needs no antt.
To meet debug assertions, run it once more with two builds that have them on.

## How to run it

```
python3 tools/sketch-sweep/sweep.py --base PROGRAM --head PROGRAM --work DIR --jobs 12
python3 tools/sketch-sweep/sweep.py --cases
```

Both programs are builds of AnTT; build them alike (two release builds, or two with debug assertions).
Everything is written under `DIR`, which must lie outside the tree.
A run first empties `DIR/sketches` and `DIR/out`.
A run that cannot begin, as after a mistyped `--head`, leaves them as they were and writes only `DIR/out/line.txt`.
A whole sweep of two release builds takes one to four minutes with 12 jobs on a calm machine, and about ten on a busy one.

| option | meaning |
|---|---|
| `--tree TREE` | the AnTT tree whose texts are swept, which is only read; default: the one that holds this tool |
| `--jobs N` | how many sketches are worked on at a time; one program runs for each (default 4) |
| `--only GLOB` | only the texts whose path below `TREE` fits the pattern, as in `'*/hits/*'` |
| `--every K` | only every K-th sketch: a quick sample |
| `--text PATH` | one more text, by its path below `TREE`, as in `lib/src/Nat.antt`; once for each; `--only` applies to it too |
| `--timeout S` | how many seconds one run of a program may take (default 600) |
| `--memory GB` | how much address space one run of a program may take (default 8) |
| `--words` | compare the goals' and obligations' whole records too, not only how many there are |

What a run does:

1. It lists the `.antt` files under `TREE/fixtures/surface/accept`, and the texts that `--text` names.
2. It finds each text's clauses, and makes one sketch for each: the text with that clause's right-hand side replaced by `?`.
3. It writes each sketch to a folder of its own under `DIR/sketches`, as a project that AnTT can check.
   A text that imports nothing but `Prim`, as every accept fixture with a clause does, becomes `Lib.antt` beside a project file of its own.
   Any other text is replaced in a copy of its whole project, which shares the tree's files by hard links.
4. It runs `PROGRAM report --no-cache --allow-holes FILE` there, first the base, then the head.
   Each run has the time of `--timeout` and the address space of `--memory`.
   A declaration that meets that bound is refused for want of memory, where an author, who has no such bound, may see `step-limit` or an ordinary refusal.
   The verdict is then `out-of-memory`, unless something else is wrong with the text too.
   With `--no-cache` a text's imports are elaborated again for each sketch, so a text deep in `lib` or a port is slow.
5. It compares the two reports, writes a row to `DIR/out/rows.tsv`, and keeps the folder under `DIR/out/differs` if they differ.

## Several holes at once

```
python3 tools/sketch-sweep/multi.py --base PROGRAM --head PROGRAM --work DIR --jobs 12
```

`multi.py` is `sweep.py` with another maker of sketches: two and three clauses of a text are made holes at once (clauses i and i+1; i and i+2; all three), in the texts that mention a dimension.
A sketch is named `FILE:N`, where N is ten times the line of its first clause, plus 0, 1 or 2 for which clauses go with it. Some 10,700 sketches of 309 texts; about four minutes with 12 jobs.

**What it can see that `sweep.py` cannot.**
With one hole and all else right, at most one open thing stands in any comparison, and a helper with a hole is the only thing wrong with what rests on it.
So a change to what AnTT does once it has MET something open (goes on, waits, gives up) is hardly tried.
With several holes, two open things meet in one comparison, and a helper that does not compute stands beside a hole in the function that calls it.
Its first finding: a second look at a face that went on past what is open passed 8,361 sketches with one hole, 951 of which reached it, and refused 7 of these 10,695 that had stood.

**Ask of either sweep what reaches the code that was changed.**
`alike` from a sketch that never comes there says nothing. Count it: a line written to a file from the changed place, in a build of its own.

## How a clause is found

`antt report` gives each declaration's place in the text, but not its clauses'.
So the tool reads the text by layout and brackets, with the reader that `tools/paste-back/paste_back.py` has for this (`outline`), not with AnTT's parser.

- A definition is a signature, `name : type`, with or without `pub`, `abbrev` or `unfoldable` in front.
  Its clauses are the items that follow it at its indentation and hold a `=` outside every bracket.
- Definitions are found in the file itself and in `mod _`, `mutual` and `where` blocks, at any depth.
- A definition of one clause counts like any other.
- The right-hand side runs from the `=` to the clause's end, or to its `where`.
  If it takes several lines, they all go.
  The `where` block stays.

No sketch is made of:

- a clause whose right-hand side is a hole already;
- a clause with no signature above it;
- a part of a right-hand side: a case of an `elim`, the body of a λ or a `let`, an argument;
- a `data`, `record` or `ruleset` declaration, or a signature;
- a core-format text (`.core.antt`);
- a text whose brackets do not pair up, which the last line names under `not read`.

A clause that the reader misses leaves no row, so the count of sketches is the only sign of it.

## The last line and the exit status

| word | exit | meaning |
|---|---|---|
| `SAME` | 0 | no sketch ends otherwise on the head than on the base, shows other goals or obligations there, shows a fault on the head alone, or costs a tenth more there; a text that was not read, and a sketch on which both builds failed, ran out of time, or ran out of memory or stack, do not change this word, so read those four counts too |
| `DIFFERS` | 1 | some sketch ends otherwise on the head, shows other goals or obligations there, shows a fault on the head alone, or costs a tenth more there: the line names it |
| `COULD NOT RUN` | 3 | a program cannot be run, `DIR` lies in the tree, a text is not given by a path below the tree or lies behind a symbolic link, a project's library lies outside the tree or is the tree itself, `DIR/out` or `DIR/sketches` is a symbolic link, too few sketches were made, the base showed a goal in too few of them, or this script failed |

The line is the last of standard output, and `DIR/out/line.txt` holds it too:

```
SKETCH-SWEEP SAME: texts T of L; not read r (NAMES); sketches S; the base shows a goal in G; alike a; verdict or status differs d (NAMES); goals or obligations differ g (NAMES); internal errors or panics on the head alone p (NAMES); internal errors or panics on both q (NAMES); timed out on both t (NAMES); out of memory or stack on both o (NAMES); steps, on the n sketches with one verdict on both builds and neither out of memory or stack: base B, head H (xR); up by x1.1 or more u, the worst xW (NAME); down by as much v
```

`texts T of L`: `L` texts were looked at, and a sketch was run of `T` of them; the others have no clause, were not read, or fell to `--every`.
`the base shows a goal in G`: every sketch holds a hole, so `G` should be `S`, or very nearly.
A sketch's name is `FILE:LINE`: the text's path below the accept fixtures (for a text of `--text`, below the tree) without `.antt`, and the line on which the clause begins.
A list names at most twelve sketches and then says how many more there are; a list with nothing in it reads `none`.
After `COULD NOT RUN:` the reason comes first, and then the counts as far as the run got: `SKETCH-SWEEP COULD NOT RUN: REASON; texts …`.

| count | a sketch is counted if |
|---|---|
| `verdict or status differs` | the exit status, the report's `verdict`, the list of declarations, some declaration's `status` or the kinds of its errors differ (of a `ResourceLimit`, also which limit raised it); so also if one build alone ran out of time or gave no report |
| `goals or obligations differ` | some declaration has another number of goals, or of obligations (what AnTT could not determine: the report's `obligations`, and those that it lists with a hole's goal, under `decides`); with `--words`, also if a goal's or an obligation's record differs in anything |
| `internal errors or panics on the head alone` | the head shows a sign of a fault of AnTT's own and the base shows none: `panicked at` in its output, an end by a signal, no report, the verdict `rejected:elaborator-bug`, or a note of the kind `internal` |
| `internal errors or panics on both` | both builds show such a sign, the same or not: nothing is learned of the change, so it does not change the word, but it is a fault to look at, and the folder is kept |
| `timed out on both` | both builds ran out of time: nothing is known of it, so it does not change the word |
| `out of memory or stack on both` | on both builds the process's memory or the thread's stack stopped some declaration: the rest is compared as for any sketch, but its steps are not (below), so by itself it does not change the word; the folder is kept |
| `up by x1.1 or more` | the head takes at least a tenth more steps than the base, and at least 1,000 more |
| `alike` | none of the above |

A sketch can be counted under several.
Steps are the sum of `steps.elaboration` and `steps.kernel` over the text's declarations.
They are summed and compared only over the sketches for which both builds gave the same verdict: a sketch that runs into the step limit on one side would drown the rest.
Steps do not depend on the machine or its load, with one exception.
A declaration may be stopped by the process's memory or the thread's stack, not by a count of steps or rows, and then its steps say only how far it got.
The tool knows this by the error's `limit` (`memory`, `stack`, or `term-arena`, an arena that is sized from the address space), or by the verdict `out-of-memory` or `out-of-stack`, which stands only if nothing else is wrong with the text.
It does not know it where AnTT gives no such error: memory may give out while a refusal that was already found is put into words, or while a goal is made ready to be shown.
No run has met either.
For memory, how far that is turns on small things in the process's memory, such as the length of `DIR`'s path.
With `--memory 8`, one build stopped at two sketches of `core/WhatWasKeptIsRunBeforeAnAttemptIsGivenUp` after 39.4 million steps in every run where `DIR`'s path had 21 characters, and after 29.3 million in every run where it had 22.
With `--memory 24` each of the two takes 39.6 million steps in either place, and ends in `rejected:user`.
For the stack, it turns on how large the build's stack frames are (`crates/antt-terms/src/stack.rs`), which a change can move without costing a step.
So the steps of a sketch in which that happened, on either build, are neither summed nor compared.
To compare the steps of a sketch that ran out of memory, run it again with a larger `--memory`.
Time does depend on the load: on a busy machine a sketch that runs to AnTT's step limit has taken over two minutes.
So `--timeout` is only there to end a run that hangs, and must be several times that long.
With 120 seconds, a build compared with itself on a busy machine ran out of time on one side of one sketch, and the word was `DIFFERS`.

`--words` is off by default because many changes reword goals on purpose.

## The controls

- **A program against itself must say `SAME`**, with equal steps: `--base P --head P`.
  Run this if a `DIFFERS` is hard to believe.
  If it says `DIFFERS`, look for `timeout` in `DIR/out/rows.tsv`: the machine was too busy for `--timeout`.
- **A floor.**
  A run without `--only` and `--every` that makes fewer than 6,000 sketches is `COULD NOT RUN`, so a sweep over an empty folder is not `SAME`.
  If fixtures go, lower `FLOOR` in a change that says why.
- **The base must be AnTT, and must see the holes.**
  Every sketch holds a hole.
  If the base shows a goal in fewer than nine sketches in ten, the run is `COULD NOT RUN`: two programs that refuse every project alike, or give no report, are not `SAME`.
- `--cases` shows, with made-up reports and stand-ins for AnTT, that each kind of difference is seen and named.

## Reading a DIFFERS

`DIR/out/rows.tsv` has a row for each sketch: its name, its text, its classes (`alike`, or some of `verdict-or-status`, `goals-or-obligations`, `internal-on-the-head-alone`, `internal-on-both`, `timed-out-on-both`, `out-of-memory-or-stack-on-both` and `dearer`, with commas), both exit statuses, both verdicts, both builds' steps and seconds, and what differs in words, as in `qr3: status has-holes>rejected` (base, then head).
`DIR/out/differs/NAME/` (the name with `__` for `/`) holds each sketch that is not alike, as the project that was run, with `base.json`, `head.json` (the whole reports), `base.stderr` and `head.stderr`.
To run one by hand: `cd DIR/out/differs/NAME && PROGRAM check --no-cache --allow-holes Lib.antt`; for a text that imports, give its path below the tree in place of `Lib.antt`.
In such a project every file but the sketch is a hard link to the tree's own: never edit one in place.
Above its last line the run prints the twelve sketches whose steps rose by the largest factor, a line `DEARER:` each.

A difference is not yet a fault.
If memory stopped a declaration on one build alone, run that sketch again with a larger `--memory` before you believe the difference: the other build may have come through by a hair.
A change that is meant to refuse less, show another goal or cost more will show here; what the line gives is the list to read.
Weigh the steps as a whole, with judgment: how many sketches rise and fall, by how much, and whether any loses its verdict.

## What it does not see

- **The reject fixtures.**
  A sketch of a text that AnTT refuses has no known right answer.
- **Consumers' texts**, `lib` and the ports, unless `--text` names a file of the tree.
- **A hole anywhere but a whole right-hand side**, and more than one new hole in a text (for two and three: `multi.py`, above).
  `tools/paste-back` makes holes in more places, and asks another question: whether what AnTT prints there can be pasted back.
- **Whether either build is right.**
  It compares two builds.
  A sketch that both treat wrongly is `alike`.
- **Debug assertions**, unless both programs were built with them.
- **What `antt check` prints**, the wording of errors and notes, and, without `--words`, that of goals and obligations, or an obligation that moves between a declaration's list and a goal's `decides`.
