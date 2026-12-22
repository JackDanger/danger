# simplify

Optimizes Mid. A *step* (`src/steps`) builds a new function and keeps it if a check passes. A *stage* (`src/stages`) is a sequence of steps. Most steps are followed by tidying the graph, building SSA form and a walk.

## The order

| Stage | What it does | Where |
|---|---|---|
| First rounds | Parts switches and long divisions, and threads jumps | `stages.rt` |
| Shape | Gives an iterator's states their own loops, peels first turns, and nests loops | `stages/shaping.rt` |
| Rotate | Versions loops for their bases, rotates them, carries loads between turns, and hoists invariants | `stages/widening.rt` |
| Prepare | Versions loops, if-converts short ones, unswitches them, and copies them without their bounds tests | the same, and `stages/maps.rt` |
| Unroll early, fuse, widen, unroll again | Full unrolling, a loop of one block for a chain of counter tests (`vector::chain`), and `vector` | the same, and `stages/early.rt` |
| Hold, unroll partly | Keeps cells in registers, and unrolls what is left | `stages/holding.rt`, `unroll.rt` |
| Last | The last walk, hoisting, merging stores, sinking, packing, and tidying | `run_stages` in `stages.rt` |

The stages from Shape to the last unrolling are optional: one that stops the pass is undone (`stages/optional.rt`, and `stages/holding.rt` for Hold).

Threading jumps takes up to 5 rounds, or 11 for nested branches (`stages/threading.rt`). A round tidies, drops idle loops, walks, flattens diamonds, and then threads the edges that the walk proposed (`steps/round.rt`). The first round also computes what chains of tests pick, and the second turns ladders into switches (`stages/lookups.rt`).

## Passes with usual names

| Usually | Here |
|---|---|
| Global value numbering, with ranges | `walk` |
| If-conversion, and invariant code motion | `diamonds`, `motion/hoist` |
| Loop versioning | `motion/versions`: registers for words of memory behind alias tests (`search`), sums with no overflow tests (`sums`), and a copy of the last turn (`last`) |
| Superword vectorization | `sink/{merged,ranks,packs}` put like lines side by side, and `mates` pairs their words in vector registers |
| Partial redundancy of loads | `motion/carried` |
| Code sinking | `sink`, `sink/delay`, `sink/steps` |

## The walk's rules

`rewrite` and `computed` in `walk.rt` pick the first rule for each kind of instruction. A rule that doesn't apply calls the next, so the order is that of the calls.

| Instruction | Rules, in order |
|---|---|
| Two integers | `deciding/taken`, `words/drained`, `bytes/masks`, `bytes/fields`, `chains`, and then `arith::by_rules` |
| With a constant | `arith/nearby`, `words/above`, `words/shifts`, and then `arith::with_constant`, by operation |
| With a register | `arith/nearby`, `words/negated::of_top_bit`, `arith/limbs`, and then `arith::on_registers`, by operation |
| Division | `divide` |
| Test, select | `deciding/picked`; `bytes/masks::select` |
| Extension by zeros | `deciding/taken`, `bytes/fields`, and then `arith` |
| Extension by the sign | `words/extended` |
| One integer | `arith::un` |
| Load, store, address | `memory`, `memory/stores`, `memory/address` |
| Two floats | `lanes/floats/relaned`, and then `words/joined` |
| Negated float | `words/negated`, `lanes/floats/singles`, and then `words/casts` |
| Cast, fused product | `words/casts`, after `divide/floats` for an integer that becomes a float |
| Lanes | `lanes/floats/singles`, and then `lanes` |
