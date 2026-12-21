# When an AnTT check is slow, or stops at a limit

For whoever writes AnTT proofs, in the minute a check comes back slow or refused.
Read this page, then the one entry under `slow-checks/` to which its questions send you.
It goes on from `primer.md` §6.2.
The looks want the program `antt`, which a Rattle kit does not have: there, go by the refusal's words and the questions.
A figure beside a toy's name was run on that toy.
So were the figures of AnTT's ports, by hand and once.
Paths are from `docs/`: the toy `E1Fun` is `slow-checks/toys/src/E1Fun.antt` ([how to run them](slow-checks/toys/README.md)).
**Costs move within days here.
Measure again on the tip before you engineer anything.**

## When to stop

This page is for a declaration at or near a limit, or a check that takes minutes.
In AnTT's libraries and its three ports nothing is refused, and no task comes near the limit.
If the cost grows in proportion to the text or the run, raise the limit and go on.
If it doubles with each step of size, ten times the limit buys three steps: find the cause.
Files that say "Do not edit by hand" are generated: mend the generator, not the file.

## Words

- *E* is elaboration steps: your text is turned into a term.
  *K* is kernel steps: that term is checked.
  Do not add them.
- A *task* is one declaration's elaboration with its `where` helpers, the check of its written clauses, one call of a tactic, one kernel item's check, or one normal form.
  Limits are held against each task, so a sum can pass them.
- The *phases* of E: `signature`, `terms` (what you wrote, and tactics' work), `unification` (comparisons), `zonking` (solutions are put in place), `clauses` (a match is compiled), `confirmation` (it is held against your clauses).
- An *unknown*, or *blank*, is an implicit argument, a level or a `_` that AnTT has to fill in.
- A definition *unfolds* where it is an `abbrev` or the proof's `unfolding` line reaches it (primer §4.11).
  A call of any other stays shut, and is compared by its arguments.
  A call that has not been opened yet is *folded*.
- Steps are the same on every machine and in every run, unless the machine stopped a declaration (`out-of-memory`, `out-of-stack`): its steps say how far that run got.

## Which limit?

| AnTT says | the limit | what moves it |
|---|---|---|
| "stopped at the step limit" | 50,000,000 steps a task | `--step-limit N` |
| "past 512 MiB new values count as steps" | the same: the kernel's check counts some 14,000 steps for each further MiB | `--step-limit N`; entry [4](slow-checks/4-long-run.md) |
| "one operation alone was charged more than the N left" | the same | perhaps nothing: below |
| "stopped after copying or re-reading N parts of very large terms" | 32 for each step of the limit; the report's `steps.toil` | `--step-limit N` |
| "the task's values outgrew the memory limit" | 8 GiB a task | `--memory-limit SIZE`; entries [4](slow-checks/4-long-run.md) and [7](slow-checks/7-function.md) |
| "`simp` broke off", or `rw`, `search` … (`TacticRefused`) | 10,000,000 steps a call (`hlevel` and `assumption` have no count), or what it computes nests too deep | `steps n` at the call's end, no flag: entry [9](slow-checks/9-tactics.md) |
| "deep recursion: checking this needs more than the 1024 MiB of stack" | the stack | no flag: entry [7](slow-checks/7-function.md), or cut the run |
| "antt: out of room: this process holds …" | nine tenths of the machine, for the whole run | `--process-memory SIZE`; fewer jobs (`-j`); a `--memory-limit SIZE` under a quarter of it names a declaration that takes the memory, after it has checked the imports again |
| "the session's term arena is full" | 536,870,912 term nodes | `--arena-nodes N`, at most 1,073,741,823 |
| "built and dropped as many temporary terms as the checker can number" | three billion for each thread of a check | no flag: more jobs, or check in batches |

`antt help` defines each flag.

**Read a refusal whole.**
"99% went to comparisons (unification)" tells little.
What follows shows the two types that were being compared; if a blank `?N` stands in them, write it first.

The first words "in the check of `NAME`" or "in the kernel's check of it" mean that K met it; after the second, the figures are those of a second elaboration.
So do the later words "what met the limit is" a question put to the kernel, or the kernel's check of the finished term.

## One charge too large

Such a task had over half of its steps left, and one operation asked for more than all of them at once.
The kernel charges some work by its size, such as a native operation (`--allow-native-ext`) on very large numbers.
A higher `--step-limit` helps only if it covers the charge.
A power whose size may pass 2³⁰ bits is refused under every limit: `2 ^ 2000000000` is refused at 50,000,000 steps and at a thousand times that.
Compute with smaller numbers, or state the fact without computing it.
If half of the steps were spent before such a charge, the refusal has the plain words of the step limit.

## Four looks

```
# 0. Which module?  This fills a fresh cache.  Keep the shell: looks 1 to 3 use that cache.
export ANTT_CACHE_DIR=$(mktemp -d); antt report DIR > p.json
jq -r '.modules[] | select(.steps) | .steps as $s | [([$s.largest_task[]] | max), $s.elaboration, $s.kernel, .verdict, .file] | @tsv' p.json | sort -rn | head

# 1. Which declaration?  Largest task, E, K, name, status, phases, unknowns, peak bytes and microseconds of E and of K.
antt report F.antt > r.json
jq -r '.declarations[] | .steps as $s | [([$s.largest_task[]] | max), $s.elaboration, $s.kernel, .name, .status,
  ($s.phases | to_entries | sort_by(-.value) | .[0:3] | map("\(.key) \(.value * 100 / ([$s.elaboration, 1] | max) | floor)%") | join(" ")), .counters.metas_created,
  .memory.elaboration_peak_charged_bytes, .memory.kernel_peak_charged_bytes, .counters.elab_micros, .counters.kernel_micros] | @tsv' r.json | sort -rn | head
jq -r '.declarations[] | .name as $n | .notes[] | "\($n): \(.message)"' r.json
# the costliest calls of tactics
jq -r '.declarations[] | select(.steps.spent) | .name as $n | .steps.spent | (.tactic_calls[] | [.steps, $n, "call of", .tactic, "line \(.span.start[0])"]), (.solved_late[] | [.steps, $n, "waited for", .what, "line \(.span.start[0])"]) | @tsv' r.json | sort -rn | head

# 2. What was unfolded for NAME?
antt print "$ANTT_CACHE_DIR/records/$(jq -r .module r.json).decls.oantt" |
  awk -v n=NAME '/^record/{p=0; split($0,a," — "); k=split(a[2],b,", "); for(i=1;i<=k;i++) if(b[i]==n) p=1} p' | grep '^  body'

# 3. Refused?  Give it room, with a bound; then take looks 1 and 2 with the same flags on antt report.
antt check --step-limit 500000000 --memory-limit 4GiB --process-memory 16GiB F.antt

rm -rf "$ANTT_CACHE_DIR"; unset ANTT_CACHE_DIR
```

**Look 0** took 10 s on a library of 841 modules, with `-j 4` added; it also checks what the project mounts.
The first column is the largest task, which is what the step limit is held against.
A refused call of a tactic may be made again for advice, which E counts too.

**Look 1** over that cache takes a fraction of a second: an unchanged declaration has its recorded steps, and microseconds that mean nothing.
For time, add `--no-cache`, which elaborates every import again.
What the rows of the last command mean: `elaborator/s7-report-and-formatter.md` §7.1.
The rows tell of E alone, and a `refl` that is a whole right-hand side costs K alone (entry [4](slow-checks/4-long-run.md)).
To see what one unfolds, write it as `let e : T = refl in e`, so that the elaborator runs it too, and read `steps.spent.unfolded`.
The elaborator runs only some 260,000 steps, then asks the kernel: the rows cover that start, and K counts the run twice.
No look prices a `where` helper: entry [0](slow-checks/0-where.md).

**Look 2** names each definition that was unfolded for the declaration, in E or in K; an abstract `f` shows as `f` and `f.@unfolding`.
It prints nothing for a refused declaration, unless a tactic refused it: take look 3 first. After look 3 a list can stand twice, once for each limit.
For K alone, and item by item: `antt print --standalone F.antt NAME > X.core.antt; antt check --timings X.core.antt`, the columns `steps` and `bodies`.

**Look 3** elaborates the imports again the first time: a cached file serves only the step limits that it was checked under (it keeps each), and no lower `--memory-limit`.
Still refused?
State it smaller until it is admitted, and ask the questions of that.

## Which entry?

In real proofs costs are mixed, and one cause can hide another: go by the largest, cure it, and look again.
Ask in this order.

| | Ask | Go to |
|---|---|---|
| T | Did a tactic break off, or has look 1 a large row "call of"? | [9: tactics](slow-checks/9-tactics.md) |
| W | Does the refusal name a blank, does a note say `solved late`, or has look 1 a large row "waited for"? | Write that argument, and look again |
| 0 | Has it a long `where` block? | [0: `where`](slow-checks/0-where.md); then ask on, of the piece that is costly |
| A | Does a note say `large solution`, or is it a chain of steps whose rule's type holds a λ or record literal over implicit arguments? | Write the arguments that the note names; name the composite in the rule's type: [1: chains of `let`s](slow-checks/1-lets.md) |
| B | Is `confirmation` or `clauses` the largest phase? | [2: matches](slow-checks/2-clauses.md) |
| C | Is nearly all of it K, or does `unification` lead, with E about equal to K? Then a comparison computes. | D if one side is a value written out, so that the other has to be run; G if both sides are calls |
| D | At three smaller sizes, do the steps grow faster than the work on paper? | [7: the function's shape](slow-checks/7-function.md) |
| E | Do sibling facts hold the same closed call? | [3: sibling facts](slow-checks/3-siblings.md) |
| F | Is it one long run? | [4: one long run](slow-checks/4-long-run.md) |
| G | Do both sides begin with the same definition, or with two different ones? | [6: attempts](slow-checks/6-attempts.md) if the same, [5: two definitions](slow-checks/5-order.md) if not; if one's test shows no fall, take the other's |
| H | Did a figure move though the declaration did not? | [5](slow-checks/5-order.md), and [what is left of that limit](slow-checks/5-order-known-limit.md) |
| I | Seconds, but few steps and few microseconds in your own declarations? | [8: loading, the cache, `-j`](slow-checks/8-loading.md) |
| J | None of these? | [None of the signs fits](slow-checks/none-of-the-signs.md) |
