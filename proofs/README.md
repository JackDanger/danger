# Proofs

When it is unclear whether something in Danger's design works, write a proof of it here in AnTT
and run it, instead of arguing it in prose. A design document cites the proof by file and
declaration name.

```
ANTT_HOME=/path/to/rattle/antt ANTT=/path/to/antt proofs/check.sh
```

The build host has both:
- `ANTT_HOME=~/rattle/antt`;
- `ANTT=~/rattle/rattle/build/cargo/release/antt`.

`check.sh` checks every declaration with `--no-cache`, so nothing is taken on trust from an
earlier run.

| File | What it settles |
|---|---|
| `src/Relations.antt` | Finite relations and a cycle search. A cycle among n events has at most n edges, so n steps of search decide it. `search_finds_a_triangle` and `search_passes_a_chain` check that the search answers both ways. |
| `src/LoadBuffering.antt` | The load-buffering test under the ARMv8 axiomatic model (Pulte et al., POPL 2018). The model keeps only the parts of observed-before that these executions exercise: external reads-from, coherence and from-reads, dependencies to writes, and barrier order after acquire loads and before release stores. |

**Why one candidate execution settles each verdict:** in the load-buffering test each read
returns 1, and exactly one write of 1 exists to each location. That fixes reads-from, and each
location's coherence order is its initial write followed by the one store. So the outcome is
allowed exactly when this candidate is consistent.
