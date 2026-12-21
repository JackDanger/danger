# The optimizer's passes

These passes go from Mid to Low with its registers allocated, and are proved under a refinement that covers endless runs.
Every code generator takes x86-64's instructions, their bytes and the proof that the x86 model performs them from `compiler/backend/x86`.
`../NOTICE` names the outside work that they follow.

## Big ideas

- **`⊑` covers endless runs.** Unless the source may get stuck, the target makes only calls and returns that the source may, and goes on forever only if the source may.
- **A pass never sees threads.** An atomic is a call, and a thread holds the same bytes from one call to the next.
- **Searches aren't trusted.** Most passes search, and then a proved check accepts or refuses what they found.
- **The passes assume two things:** the function's constants lie in read-only memory, and floats are the processor's.

## Reading order

| Read | What it has |
|---|---|
| `../run/specs/Run.antt` | `⊑` |
| `../ir/mid/specs/Meaning.antt`, `../ir/low/specs/Meaning.antt` | What Mid and Low do |
| `../assumed/specs/Assumed.antt` | What the passes assume |
| `simplify/src/lib.rt`, `share/src/lib.rt` | Two contracts that end in `⊑` |
| `simplify/README.md` | The order of the largest pass, and of its rules. Their lemmas are in `lemmas/Walking/` |
| `specs/Internal.antt` | What each pass ensures, in order |
| `src/lib.rt` | The function that runs the passes |

## The crates, roughly in the order in which they run

| Crate | What it does |
|---|---|
| `simplify` | Optimizes Mid, in [stages](simplify/README.md). It calls `loops` and `vector`, and checks itself by `check_rename` and `check_reshape` |
| `loops` | Drops loops that do nothing and surely end |
| [`vector`](vector/README.md) | Loop vectorization, and keeping a loop's memory cells in registers |
| `check_rename`, `check_reshape` | Check a function against its source after registers, or blocks, changed |
| `columns` | Turns a switch that only picks numbers into loads from a table. `simplify` then runs again |
| `expand` | Lowers switches, copies and divisions to what selection takes. It also spells missing operations on lanes before `simplify`, which calls parts of it |
| `select_base` | The walk of instruction selection, over `../x86/select`'s rules. `../x86/double` then joins pairs of 128-bit lines |
| `alloc` | Register allocation, which is an untrusted search |
| `tails`, `share`, `check_alloc` | Merge common tails, and check the allocation |
| `order` | Orders the blocks for `../x86/layout` |

## Words

| Here | Usually |
|---|---|
| line, row | An instruction, and its place in a function's table. In `alloc`, a row is any table's |
| turn, head, way | An iteration, a loop's header, and a path or a direction |
| total line | One that can't get stuck, so it may run early or be dropped |
| walk | One pass of global value numbering |
| part, thread, flatten | Duplicate a block, thread a jump, if-convert |
| version | A copy of a loop behind tests at run time |
| wide, lanes, mates | Vectorized, a vector's elements, and two words in one vector register |

## Choices

- A loop that does nothing goes only if a check shows that it ends (`loops/src/counted.rt`).
- A shared tail can't leave a loop of empty jumps behind (`../theory/back/alloc/specs/Merged.antt`).
- A float of 32 bits crosses a call with anything above it. Lowering cuts what arrives, and `simplify/src/cleanup/loose.rt` drops the cuts that nothing needs.
- `Address` names a symbol by its number, so no step of `simplify` reads statics or adds to that number.
- No function calls itself. A search of fixed depth is a loop, over `compiler/base/shallow` where it branches.
- The theorems here are about one function, and nothing here links a program.
- The tables are large, and lie in zeroed pages that are touched only as they are used (`../worker/src/zeroed.rt`).
  So no step may clear a whole table, or keep one on the stack.
- The only target is x86-64-v3. Words have 64 bits.
