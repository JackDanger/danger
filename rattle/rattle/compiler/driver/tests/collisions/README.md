# Hash collisions

An id is a weak hash of a path, and anyone can find a name with a chosen id. So the compiler must never take two things for one because their hashes are equal.

This test renames the items of a few programs, which shouldn't change what they mean. Each renaming must be refused for a collision, or else run as the original does or give the same errors. It is built twice, from scratch and as an edit of the original, and those must agree.

| `run.sh TEST ..` | Build `TEST` | What it does |
|---|---|---|
| `pairs` | as it is | Gives one id to each pair of a program's paths. That takes minutes, and `EVERY=20` runs one in twenty. |
| `seeds` | after `cut.sh ids` | Renames everything in many ways, with ids so short that each way has a few collisions. This reaches ids that `pairs` doesn't know of. |
| `outputs` | as it is, and after `cut.sh buckets` | Prints checksums, which must be the same for both. |

The test isn't proved, and `cut.sh` breaks some contracts, so build it without proofs and run it in a sandbox.

## The programs

Each file in `programs/` is a crate `app`, but for its dependencies `low.rt` and `side.rt`, and the module `outer.rt`.

The test finds the ids of their items, of all that is in their MIR, and of a dev build's statics and recipes, by itself. A `// id:` line adds one that no item has, such as a macro's, a built-in type's, or one that the compiler only looks for. When you add a kind of id, use it in `runs.rt`.

A renaming that compiles is run as a dev build and with `--baseline`. O3 and the proof steps aren't tested.
