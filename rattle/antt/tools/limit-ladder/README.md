# limit-ladder

`limit_ladder.py` runs texts that are right under ladders of small limits, and fails if AnTT calls one of them refused.
Its last line says how many runs there were, how often each kind of limit was met, and which runs were not clean.

## What it is for

Whoever runs AnTT goes by its exit status: 0, all is admitted; 1, something is refused, so the text is at fault; 3, a limit was met, and AnTT could not tell.
"Refused" has to be true at every larger limit.
So a text that AnTT accepts at the default limits must end in 0 or in 3 under any smaller limit, and never in 1.

A known fault broke that: where a limit stopped one declaration, another that needed it could be refused in words that blamed its author.
It was found, and its cure was checked, by sweeps like these.
A unit test holds one road (`crates/antt-elab/src/tests/skipped_for_anothers_sake.rs`).
The ladders reach the roads that nobody has thought of yet.

## When to run it

It is made for the night's runs on trunk, after the night's build with debug assertions.
Run it by hand on a change to what AnTT does at a limit, or to what it tells of a declaration that rests on one that was not admitted.
It is no gate: no landing waits for it.
The gate runs only `--cases`, which takes a few seconds and needs no antt.

## How to run it

```
python3 tools/limit-ladder/limit_ladder.py fixtures --antt PROGRAM --work DIR
python3 tools/limit-ladder/limit_ladder.py choices --antt PROGRAM --work DIR
python3 tools/limit-ladder/limit_ladder.py projects --antt PROGRAM --work DIR
python3 tools/limit-ladder/limit_ladder.py --cases
```

`PROGRAM` is a build of AnTT; take one with debug assertions, since the texts meet AnTT in states that no other run reaches.
Everything is written under `DIR`, which must lie outside the tree.
A run first empties `DIR/control`, `DIR/rattle`, `DIR/choices` and `DIR/out`.
No run takes anything from a cache, and the tree is only read.

| option | meaning |
|---|---|
| `--tree TREE` | the AnTT tree whose texts are swept; default: the one that holds this tool |
| `--jobs N` | how many runs of antt are under way at a time (default: 12 for `fixtures`, 4 for `projects`) |
| `--timeout S` | how many seconds one run may take (default: 120 for `fixtures`, 1500 for `projects`); a run that takes longer is not clean |
| `--process-memory SIZE` | handed to antt, which bounds the whole run by it (default: `6GiB` for `fixtures`, `24GiB` for `projects`) |
| `--only GLOB` | `fixtures`: only the fixtures whose path below `fixtures/surface/accept`, without `.antt`, fits the pattern, as in `'clauses/*'` |
| `--every K` | `fixtures`: only every K-th fixture: a quick sample |
| `--threads J` | `projects`: antt's `-j` (default 6) |
| `--project DIR` | `projects`: one more project, which must be right and stand by itself; once for each |
| `--rattle-logic DIR` | `projects`: the folder that holds the `antt-project.json` of Rattle's logic; default: what `ANTT_RATTLE_LOGIC` names; with neither, it is not swept |

With the defaults, all the runs of `projects` together may take `--jobs` times `--process-memory`, 96 GiB, and use `--jobs` times `--threads` threads.

## What `fixtures` runs

Every accept fixture of the surface language (`fixtures/surface/accept`), where it lies, with the flags of its `-- flags:` line, by `antt report`.

1. At the default limits. It must end in 0.
2. Under `--step-limit N`, for each rung `N` of a ladder that is read off that first report.
   For what the dearest task of each declaration took, in elaboration and in the kernel: one step less, and each eighth of it.
   These are the limits that stop one declaration and spare those that need it.
   And from the dearest task of all downward, each rung nine tenths of the last, down to 16.
   These are the limits that stop a task half-way.
   And above the dearest task: twice its steps, 15,000, 105,000 and 900,000.
   These find a tactic that leaves out or shortens a try because few steps are left.
3. Under five values of `--memory-limit`, from 1 to 16 MiB. Few fixtures meet these, so this ladder need not bite.

The errors are read from the report: the file's own (`declarations`), those of the modules that it imports (`declaration_reports` of each entry of `modules`), and what stopped either.

## What `choices` runs

Texts that the script makes: `first_of` over a tactic whose work comes near a bound of its own, and another way behind it that gives another term; and the same dear work in a list's entry, a case, a `where` function, a look-up and a goal.
Each is run as a fixture is, under fixed ladders of steps and memory. A limit may stop such a text; it may not choose its term.

## What `projects` runs

Whole projects that are right, by `antt check .` in the project's folder: `lib`, `lib/native`, `lib/native-text`, `port/cubical`, `port/collections`, `port/seplogic`, what `--project` names, and Rattle's logic.
Rattle's project file names AnTT's libraries as `../antt/…`, so its texts are copied to `DIR/rattle/logic`, beside a link `antt` to the tree.

Each is run at the default limits, where it must end in 0, and then under each rung of three ladders: `--memory-limit`, `--arena-nodes` and `--step-limit` (`RUNGS` in the script).
AnTT refuses an `--arena-nodes` under 65536 as a usage error, so that is the lowest rung there.

The errors are read from what AnTT prints: a line `FILE:LINE:COLUMN: Kind: words`.

## When a run is clean

A run of a right text under a limit is clean if all of this holds.

- It ends in 0 or in 3.
- It shows no error of a kind other than `ResourceLimit` and `DependsOnUnadmitted`. An error that names a `limit` in the report counts as a `ResourceLimit`.
- It shows no sign of a fault of AnTT's own: `panicked at` or `internal error` in what it prints, an entry in the report's `caught`, or a note of the kind `internal` in the report.
- What it admits has the kernel's hashes that it has at the default limits: by declaration, or in `projects` by module, off the files that the run writes into an empty cache.
- `fixtures`, `choices`: no declaration meets a step limit that lies above the steps that it reported at the default limits, since the cache goes by them. (Not so for memory: what a tactic's call holds is not in the reported peak.)
- It ends within its time, and `antt report` gives a report that can be read.
- If it ends in 3, it shows a `ResourceLimit`: otherwise the 3 came of something else than the ladder's limit.
  Not so under `--arena-nodes`: where the term arena is full, AnTT ends the whole run with one line and shows no error of any declaration's.
  Such a run is clean, but all that it shows is the exit status, so the last line counts these runs for each ladder.

## The controls

A sweep that finds nothing may have checked nothing.
Of the sweeps that came before this tool, one gave `--arena-nodes` values under AnTT's minimum: every such run was a usage error, exit 2, and nobody saw it.
In another, `--memory-limit` was met in 70 of 5,792 runs.
So each sweep carries three controls, and `--cases` holds each of them with a stand-in for AnTT that fails it.

1. **A text that is wrong on purpose is counted as blamed.**
   Before anything else the sweep runs such a text, in the same way and through the same reading as the rest: at the default limits, and under a step limit that stops another of its declarations.
   Both runs must end in 1 and show an error that is counted as blaming the text, and the second must show a `ResourceLimit` too.
   `fixtures` also runs a file with no fault of its own that imports the wrong text, and holds it to the same: there the only such error is an imported module's, which the report keeps in another place than the file's own.
   Otherwise the way in which errors are counted no longer fits what AnTT prints, and the word is `COULD NOT RUN`.
2. **Each ladder was met.**
   The last line says for each ladder how many of its runs ended in 3.
   If that is none, the ladder checked nothing, and the word is `FAULT`.
3. **The default limits give 0.**
   A fixture or project that does not end in 0 at the default limits is not a right text for this build, so its ladder would say nothing.
   It is named, and the word is `FAULT`.

**That it finds the fault.**
`fixtures --every 3` was run on a build from which the rule that a refusal gives way to what it rests on had been taken out for functions.
The word was `FAULT`: 258 of 26,466 runs were not clean, in 7 of 243 fixtures, each with exit 1 and `NotYetSupported`, `IndexEquationNotSolved` or `MissingCases`.
On a build of the change that brought this tool, both modes, run whole, were `CLEAN`.

## The last line and the exit status

| word | exit | meaning |
|---|---|---|
| `CLEAN` | 0 | every text ended in 0 at the default limits, every run under a limit was clean, and every ladder was met |
| `FAULT` | 1 | some run was not clean, some text did not end in 0 at the default limits, or a ladder was never met: the line says which |
| `COULD NOT RUN` | 3 | the program cannot be run, the first control failed, `DIR` lies in the tree, a project has no project file, an option is out of range, there was nothing to sweep, or this script failed |

The line is the last of standard output, and `DIR/out/line.txt` holds it too:

```
LIMIT-LADDER CLEAN: projects P; runs R; not 0 at the default limits n (NAMES); --memory-limit: runs r, exit 0 a, bit (exit 3) b, c of them with no ResourceLimit shown; --arena-nodes: …; --step-limit: …; errors shown: ResourceLimit x, DependsOnUnadmitted y, others z; runs not clean m, of t texts (NAMES); S s
```

For `fixtures` the line begins `fixtures F, k of them import a module`.
A list names at most twelve and then says how many more there are; a list with nothing in it reads `none`.
A text with a run that is not clean is named once, by the first such run, with its rung and what is amiss, and then how many more there are: `clauses/Foo at --step-limit 812 [exit 1; blames the text: NotStructural] and at 36 more`.
After `FAULT:`, a ladder that was never met comes first.
After `COULD NOT RUN:` comes the reason.

`DIR/out/rows.tsv` has a row for each run, the control's two first.
`DIR/out/kept/` holds what each run that was not clean printed, under the run's name.

## What it does not do

- It does not sweep wrong texts. That a wrong text is still refused under a small limit wherever AnTT can tell is a question of how much is lost, not of soundness.
- It does not run over a cache.
- It does not say which declaration was blamed: the kept output does.
