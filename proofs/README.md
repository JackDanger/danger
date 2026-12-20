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
| `src/AcquireOrder.antt` | The general form of the load-buffering result. `acquire_loads_forbid_every_reads_from_cycle`: in any ARMv8-consistent execution where every load is an acquire, program order together with reads-from has no cycle. It assumes only the model's facts it names in `Execution`: observed-before is acyclic, external reads-from and program order after an acquire load are in observed-before, and a read from the same thread follows its write in program order (coherence). So emitting Danger's relaxed loads as acquire on AArch64 gives executions without load buffering, the ones Danger's checker explores. `stronger_orderings_only_remove_executions`: when a stronger ordering only adds observed-before edges, every execution it allows was allowed before, so the dev back end's strengthening of `relaxed` to acquire/release never adds a behavior. |
| `src/Races.antt` | `fewer_edges_report_every_race`: a race detector that tracks only some happens-before edges reports every race the full relation has. The prototype's clocks leave out release sequences and fences, so they can refuse a robust program but never pass one with a race. The DRF-SC theorem the checker then applies is RC11's (Lahav et al., PLDI 2017), cited and not proved here, and the claim that the prototype's step semantics is an instance of RC11 is also unproved. |
| `src/Mailboxes.antt` | A send by one process commutes with a receive by another from a non-empty channel, and sends by two different senders commute (`a_send_commutes_with_a_receive`, `sends_from_two_senders_commute`). With one inbox per receiver instead of one channel per sender and receiver pair, two senders' order is observable (`with_one_queue_…`), so per-pair FIFO is what makes sends left movers. |
| `src/Locks.antt` | A held lock cannot be acquired or released by another process, and steps on two different locks commute. |
| `src/Reduction.antt` | Lipton reduction for the checker's coarse steps. `reduction`: if every event marked as a left mover commutes back over any other process's event, then every run of a grounded trace (each left mover comes after some earlier event of its process) is also a run of `coarsen t`, which ends in the same state, and `coarsen t` is coarse (each left mover directly follows an event of its own process). So every state a fine interleaving reaches is reached by an interleaving of whole `(R\|N) L*` steps. |

**What `Reduction.antt` does not yet cover:**
- A coarse trace may stop partway through a step, after some of its left movers. The checker only visits states at step boundaries. Closing this needs the fact that a step's remaining left movers are always enabled (sends and unlocks never block), so the step can be finished. Until then, invariants are checked on step-boundary states, and `danger test` runs `--fine` as the cross-check.
- The tie from these abstract events to Danger's step semantics. That events Danger marks as left movers (sends, unlocks) satisfy `LeftMover` is shown for the channel and lock state components separately, by `Mailboxes.antt` and `Locks.antt`, not for the product state.

**Why one candidate execution settles each verdict:** in the load-buffering test each read
returns 1, and exactly one write of 1 exists to each location. That fixes reads-from, and each
location's coherence order is its initial write followed by the one store. So the outcome is
allowed exactly when this candidate is consistent.
