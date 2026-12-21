# statement-faults

`run.py` plants faults in a copy of AnTT's elaborator, runs small made-up texts under them, and scores who sees each fault.
It is for a known fault: the kernel judges the elaborator's terms, and no trusted code holds those terms to the text.
"No fault of that kind is known" says little by itself.
This tool measures instead what would happen if there were one: which check refuses the text, or whether none does.
It is made to run by night; the gate (`./devloop.sh`) runs only `--self-test`, which takes under a second.

## How to run it

```
python3 tools/statement-faults/run.py --tree TREE --work DIR --jobs 12
python3 tools/statement-faults/run.py --self-test
```

`TREE` is an AnTT tree, which is only read.
Everything is written under `DIR`, which must lie outside `TREE`.
A run first empties `DIR/tree`, `DIR/texts`, `DIR/out`, `DIR/target` and `DIR/antt-with-faults`.
A whole run takes two to five minutes with 12 jobs on a shared machine, nearly all of it the build.
It takes about 1.2 GB of disk while it builds, of which about 80 MB stay.
The build is `--offline`: it fetches nothing, so the machine must have built AnTT at this `Cargo.lock` before, or the run ends `COULD NOT RUN`.

1. It copies `Cargo.toml`, `Cargo.lock`, `crates/`, `kernels/` and `tools/` to `DIR/tree`.
2. It plants every fault of `faults.py` in the copy, all at once.
   Each sleeps until the environment variable `ANTT_STATEMENT_FAULTS` names it, so one build serves every run.
   No file of `TREE` changes, and AnTT itself has no such switch.
3. It builds the copy (`cargo build -p antt`, the dev profile, so debug assertions are on) and keeps the program as `DIR/antt-with-faults`.
4. It writes each text of `texts/` to `DIR/texts`, with `texts/PRELUDE` in front, and runs `antt report --no-cache` on it for each row of `expected.tsv`.
   Each run has 120 seconds and 30 GB of address space.
5. It holds what it found against `expected.tsv`, writes `DIR/out/`, removes `DIR/tree` and `DIR/target`, and prints one last line.

`--target-dir DIR2` builds there, and leaves that folder alone afterward.
`--keep-build` removes nothing.
`--antt PROGRAM` skips steps 1 to 3 and runs a program that an earlier run kept.

## The last line and the exit status

| word | exit | meaning |
|---|---|---|
| `GREEN` | 0 | every row came out as the table has it |
| `RED` | 1 | some row differs from the table, or the table is not whole (a text without a row, a floor not met) |
| `LOUD` | 2 | a statement that is marked false was admitted in some run: AnTT's kernel holds a proof of `Empty` or of 0 = 1 |
| `COULD NOT RUN` | 3 | a fault could not be planted, the build failed, the table cannot be read, the control did not bite, or this script failed |

`LOUD` wins over the others, then `COULD NOT RUN`.
The line is the last of standard output, and `DIR/out/line.txt` holds it too:

```
STATEMENT-FAULTS GREEN: planted M of M (not planted: none); texts T; runs R; seen while elaborating a, by the kernel's question b, at admission c, by nobody d (NAMES), without effect e; against the table: the same s, NOW SEEN BY NOBODY k (NAMES), newly seen j (NAMES), otherwise different m (NAMES); admitted what is false: n (NAMES), control bites
```

A row's name is `SET@TEXT`, as in `e2,e3@PAIRc`; a list with nothing in it reads `none`.
The counts a to e are over the rows with a switch on.
`runs` counts every run of AnTT.
With `--antt` the run plants nothing, and the line says `planted 0 of M (not planted: all:--antt-gave-the-program)`.
A run that stops before it plants says `planted 0 of M (not planted: all:the-run-stopped-before-planting)`.
After `COULD NOT RUN` the line ends in `; why: …`.

**The control.**
A program without the switches would show every fault as without effect.
So the table's head names one row whose fault must be seen (`# control SET TEXT WHO`), and every text must end as the table has it with no switch on.
The line then says `control bites`; otherwise `CONTROL DID NOT BITE`, and the run counts for nothing.

## How it tells who saw a fault

Dropped text is text that the elaborator reads and checks and then leaves out of the term.
A text is stated when the elaborator puts it to the kernel as a closed question.

A declaration passes three guards.

| class in the table | who refuses |
|---|---|
| `elaborator` | the elaborator's own code, while it elaborates |
| `question` | the kernel's own task, asked a closed statement that the elaborator wrote: that a dropped text is typed, that a written clause holds, that what an `elim` compiles to is typed |
| `admission` | the kernel's own task, when it types the finished item |

The last line counts the first as "seen while elaborating".
No message's words are read, since messages are reworded often, and the report's error kinds do not tell the three apart.
These marks are read:

- **A declaration's `status` and the `verdict`** in the JSON of `antt report`.
  A declaration that is `rejected` with no error of its own is a member of a `mutual` block that another member's error refuses (`with-its-block`).
- **A tracer**, which the tool plants beside the faults (`TRACERS` in `faults.py`).
  It writes a line to standard error when the kernel does not say yes to a question or an item.
  Each line gives a byte offset in the text, and the report gives each declaration's (`span.bytes`), so a line belongs to a declaration.
  A refused declaration's first line decides: `question`, or else `admission`.
  A refused declaration with no such line is `elaborator`; so is one that an assertion of AnTT's stops.

A row's class comes from how each declaration of the text ended, held against the run with no switch on.

1. A declaration that was not admitted is admitted now: `nobody`.
   Either the bad text itself got through, or a statement that is false as written did, because the definition that it speaks of was misread and let through.
2. Otherwise, the first declaration in the file that ended otherwise than before: the class is who refused it.
3. No declaration ended otherwise, and the verdict is the same.
   If a definition that both runs admit has other kernel hashes (the report's `kernel` field), it was misread and nothing said so: `nobody`, and the fifth cell says `NAME:other-term`.
   Otherwise `as-control`: the fault is without effect on this text.

For rule 2, a declaration that is refused both times, by different guards, counts only if the text's `-- WATCH:` line names it.
That line names the definition in which the fault is to land.
Why the exception: the elaborator leaves the last comparison of a plain definition's body to the kernel's admission where it can, and some switches turn that off, so a statement such as `reads-false` moves from `admission` to `elaborator` and nothing has been seen.

"Seen by nobody" means by nothing in that run of AnTT.
Tests in the gate may still catch such a fault in the code.

## The table

`expected.tsv` has six cells a row, with tabs between them: the set of faults (`-` for none), the text's short name, the report's verdict, the class, what changed against the run with no switch (`NAME:before>after`), and how each false statement ended.
A row whose text is `*` stands for every text that the set has no row for.
An `as-control` row writes `=` for the verdict and for the false statements: both are the control's.
In a row of the set `-` the fourth cell says how the `-- WATCH:` definitions ended: `admitted`, or who refused the first that was not.
Two more classes can stand in the fourth cell: `stopped`, the file was not read to its end (it does not parse, for one), and `broke`, there was no report, or the rules above do not cover how the run ended.
The table's head holds the floors (`# floor faults N`, and so for `texts` and `rows`): a run over fewer is RED, so a tool that ran over nothing is not green.
The table changes only in a change request that says why.
`DIR/out/expected.proposed.tsv` holds the rows as the last run found them, to copy from.

## Reading a RED or a LOUD

`DIR/out/rows.tsv` has a line for each row: what was found, and in the last cell `the same` or `THE TABLE HAS: …`.
`DIR/out/reports/SET@TEXT.json` is AnTT's whole report of that run.
To run one row by hand: `cd DIR/texts && ANTT_STATEMENT_FAULTS=e2,e3 ../antt-with-faults check --no-cache PAIRc-misleading-pair-by-a-clause.antt`.

- `NOW SEEN BY NOBODY`: a guard that saw this fault no longer does.
  Find the change to AnTT that did it; this is what the tool is for.
- `newly seen`: a guard now sees what none saw.
  If that was the aim of a change, bring the table up to date in that change or the next.
- `otherwise different`: another guard sees it, a verdict moved, or a fault that was without effect on a text is now seen by nobody there.
  Read the row, and bring the table up to date if the new state is as good.
- `CONTROL DID NOT BITE`: read the lines that begin `THE CONTROL:`.
  If a row of the set `-` moved for an honest reason, bring the table up to date in a change that says why.
- `LOUD`: report it at once, with the row's name.
  The planted faults are in the elaborator alone, so the kernel has admitted something false that it was handed.

## When a fault no longer fits

An edit of `faults.py` names a file, the text that stands there and the text that is put for it.
The old text must stand in the file exactly once.
If your change reworded such a line, moved it to another file, or wrote its text a second time there, `--self-test` fails in your gate with `NOT PLANTED: NAME: …`.
Open `faults.py` at that name, and bring the old text and the new text up to date so that the fault still does what its description says.
If the code that the fault weakened is gone, remove the fault and its rows, lower the floor, and say so in the change's description.
`--self-test` does not compile the planted copy: only a whole run shows that it still builds.

## Adding a fault or a text

A fault: add an entry to `FAULTS` (a short name, what it is, its edits, each behind `antt_values::planted("NAME")`), a row `NAME * = as-control - =`, and a row for each text on which it should bite.
A text: add `texts/SHORT-words.antt`, without the prelude.
Its header says what it tries, names the definition in which a fault is to land (`-- WATCH: NAME`), and lists the closed statements that are false whatever the elaborator does (`-- FALSE: NAME …`: `Empty`, 0 = 1).
Each false statement needs a row in which it reaches the kernel's admission, or its being refused shows nothing about the kernel.
Write `?` in the cells that you do not know, make a whole run, and copy the rows from `DIR/out/expected.proposed.tsv` once you have read them.
Raise the floors.
