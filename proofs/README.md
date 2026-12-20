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
| `src/Reduction.antt` | Lipton reduction for the checker's coarse steps, over any event type `E` with `ev : E → Event`. `reduction`: if every event marked as a left mover commutes back over any other process's event of `E`, then every run of a grounded trace (each left mover comes after some earlier event of its process) is also a run of `coarsen t`, which ends in the same state, and `coarsen t` is coarse (each left mover directly follows an event of its own process). So every state a fine interleaving reaches is reached by an interleaving of whole `(R\|N) L*` steps. |
| `src/Finishing.antt` | States partway through a step. `finishing_keeps_a_sticky_error`: if left movers are always enabled and a predicate `bad` stays true across left movers, appending a step's remaining left movers to a run that reached a `bad` state reaches a `bad` state. `the_boundary_check_sees_a_sticky_error` combines it with `reduction`: the finished trace is grounded (`a_finished_trace_is_grounded`), so a coarse trace reaches a state where the error still holds. An invariant that a left mover can turn from false to true is not sticky, and then the boundary check misses a violation that `--fine` sees: a step that counts a message and then sends it breaks `count = sent` only mid-step (`whole_steps_reach`, `the_invariant_holds_at_every_boundary`, `a_send_repairs_the_invariant_mid_step`). |
| `src/World.antt` | The tie to Danger's state for channels and locks. The state is `Channels × Owners`, and the events are sends, receives from non-empty channels, acquires of free locks and unlocks. `a_send_moves_left` and `an_unlock_moves_left` give `LeftMover` over that product for every other process's operation, and `every_marked_op_is_always_enabled` gives what `Finishing.antt` assumes, so `the_world_check_sees_a_sticky_error` holds with no assumption left. An unlock by a process that does not hold the lock does nothing. That keeps unlocks total, and `unlock_by_its_holder_releases` says the holder's unlock is `Locks.release`. |
| `src/Landing.antt` | The unwinding lemmas of `docs/unwinding.md` (U1), each on the smallest model that states it. `tables_agree_with_checked_returns`: over a stack of frames, each with a flavor and a site (checked with a tail, unchecked, barrier, `attempt`), the personality's search followed by cleanup pads gives the same outcome, events and popped frames as the reference meaning's search followed by checked returns. This needs a search that tests a frame's flavor before `attempt`. The search as written catches at an abort-flavor `attempt`, and the tables abort there (`the_written_search_catches_in_an_abort_crate`, `the_tables_abort_there`). `a_linear_value_is_never_popped`: if every frame holding a live linear part is at a barrier or abort-flavor, no frame the reference meaning pops holds one. `runs_agree_before_the_first_raise`: in one function's steps, the unwind run is the abort run up to the first `raise`, followed by that call's tail. `without_a_raise_the_meanings_agree` is the case with no `raise`. `a_tail_drops_each_full_part_once`: a tail built from each part's fullness (`Full`, `Empty`, or `Either` with a flag) drops each part that is full at the call once and no other, given that each flag equals its part's fullness. `safe_code_stays_typed_after_a_tail`: outer places reached only by calls and assignments are typed after the tail of any panicking call, including the drop of an assignment's old value, whose tail writes the new value. `without_the_assignment_tail_a_place_is_left_dropped` shows that tail is needed. |

**What the reduction files do not yet cover:**
- Invariants mid-step. `Finishing.antt` covers errors that stay true across sends and unlocks once raised, such as a failed assertion or a panic. An `invariant` means "at every step boundary". Today no invariant can be repaired by a left mover: invariants read shared state, `aux` state, process locals and locations, and a pending send or unlock changes only mailboxes and lock owners, which no invariant can name. So a pending send or unlock never changes an invariant's value, and judging invariants in every `--fine` state gives the same verdicts as judging them only at boundaries. When an invariant can name a mailbox or a lock's owner, `--fine` must judge invariants only where no process has a send or unlock pending, and refinement checks must move to boundary-to-boundary steps with them, or the two modes disagree on which property fails first (as a trial on `paxos.dg` showed: `agreement` became `Consensus`).
- The rest of Danger's state. `World.antt` covers channels and locks. Process-local state, shared atomics and `aux` state are not in the product, and receives are modeled from a per-pair channel only.
- The step semantics' own claim that a step's left movers are only sends and unlocks the process can do (holds the lock). `World.antt` assumes it for unlocks by making a non-holder's unlock a no-op.

**What `Landing.antt` does not yet cover:**
- Its models are separate. Nothing proves that `mir-llvm`'s tables are `compile` of the frames, that the elaborator's flags equal fullness (the hypothesis of `a_tail_drops_each_full_part_once`), or that it writes a barrier wherever a linear part is live (the hypothesis of `a_linear_value_is_never_popped`). The erasure test of `docs/unwinding.md` and the U4 and U5 programs test them.
- `safe_code_stays_typed_after_a_tail` assumes that safe code moves out of no outer place and writes no field with a `ghost` invariant, counting a `&mut` lend of such a field as a write. Rattle makes an invariant a goal after each such write or lend (`compiler/proving/statements/README.md`, "Invariants"). An emptied `Box`, a pinned value and a coroutine's `poll` are not modeled and stay barriers.
- A panic raised inside a tail, and two panics in flight.

**What the DRF-SC instance needs** (the `Races.antt` row). Not proved. It needs:
1. A map from a prototype run to an RC11 execution graph: events with location, kind and ordering, `po` per process, `rf` from the write each read returned in the interleaving, and `mo` as the interleaving's order per location.
2. That this graph is RC11-consistent, with the interleaving as its SC order, so that each run is an SC execution.
3. That every SC execution of the program within the bounds is such a run. This is the reduction above, and it also needs a race in a fine interleaving to show up in a coarse one, which `Reduction.antt` does not state.
4. That the prototype's happens-before (program order, `release` writes read by `acquire` reads, unlock to lock) is inside RC11's, with locks as release/acquire read-modify-writes. Then `fewer_edges_report_every_race` applies.
5. That its conflict relation is RC11's: same location, at least one write, not both `seqcst`.
With these, RC11's theorem gives that a program with no reported race within the bounds has only SC behaviors.

**Why one candidate execution settles each verdict:** in the load-buffering test each read
returns 1, and exactly one write of 1 exists to each location. That fixes reads-from, and each
location's coherence order is its initial write followed by the one store. So the outcome is
allowed exactly when this candidate is consistent.
