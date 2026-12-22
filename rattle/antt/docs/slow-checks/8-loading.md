# 8. The time goes into loading, the cache or `-j`

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
Seconds at every run, and few steps in your own file.

**Test.**
The summary line of `antt check` says what came from the cache; lines on axioms or on the verdict may follow it.
Look 1 with `--no-cache` gives your own declarations' microseconds: if they are small, it is the imports.
If they are large and the steps are few, it is work that no step counts (a known fault).

A file on cardinality in a math library has 336 imported modules, and E 22,233, K 2,958 of its own (release build, one run each, a busy machine):

| `antt check` | the last line | seconds |
|---|---|---|
| `--no-cache -j 1` | | 7 |
| `--no-cache -j 4` | | 3 |
| `-j 4`, an empty cache | "nothing from the cache (336 imported module(s) elaborated)" | 3.5 |
| over the cache | "from the cache ON TRUST … 336 of 336 imported module(s) whole" | 0.3 |
| `-j 4` over the cache, `--memory-limit 2GiB` or `--step-limit 10000000` | "nothing from the cache" | 4 |

**Cure.**
Leave the cache on while you work; `--no-cache` is for a hand-over and for measuring (primer §2.1).
Keep to one set of limits: a run takes a cached module only if it has the step limit under which that was checked, and at least its memory limit.
Give each build of AnTT, and each tree whose texts differ, an `ANTT_CACHE_DIR` of its own, by an absolute path (`antt help`, "the cache directory").
`-j N` elaborates modules side by side, on threads (`parallelism.md`, "Modules side by side").
In a long file idle threads check the bodies of abstract definitions. The rest of a file goes on one thread, and so does each declaration with its tactics' calls. `antt report FILE` takes no `-j`.

**Price.**
A cached verdict rests on the cache directory; N threads can hold N tasks' memory, in one process.

**What users have met** (known faults):

| what happens | way round |
|---|---|
| one costly proof, or definitions that aren't abstract, set the time of the whole check | split the proof |
| after a run with `--allow-holes`, the first plain run checks again what rests on a hole | keep to the flag, or give flagged runs a cache of their own |
| some modules that stop are read anew at each check, with all above them | mend that line first |
| a tactic's kept refusal is made again when only the spelling of a name in its words has moved | an import that gives the file its own way to the name |
| some other refusals are made anew after each edit | none known |
