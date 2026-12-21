# Remaking the compiler's profile

`compiler/cli/rattle/profile.txt` guides O3 when it builds the compiler. A function that has changed since finds most of its counts again by its blocks' marks. So a stale profile costs a little speed, and nothing else. Remake it when much has changed.

The compiler has no counting mode. A counter in each block would break the contracts of the code that lays out and links functions, so `counting.patch` goes on a copy of the tree. There O3 marks each block, the link turns the marks into counters, and each run adds its counts to the file after a last `--counts`.

`train.sh` has the counting compiler build the library and the tests' programs, whole, by steps and by edits. It checks no proof, so the prover keeps its plain order. The calls are counted first. Inlining the hot ones changes the functions' blocks, which a second build then counts.

The checked-in file was made this way, with each compiler in a sandbox:

1. `build.sh` built the patched copy with `-O3`, which gave a compiler that marks blocks.
2. That one built the copy with an empty profile, and `train.sh` wrote the lines of `calls`.
3. It built the copy again with those lines as the profile, and `train.sh` wrote the lines of `functions`.
4. The file is the first lines followed by the second.
