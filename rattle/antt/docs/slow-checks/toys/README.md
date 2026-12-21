# The toys of docs/slow-checks.md

Small AnTT files that each show one cause of a slow check, its cures, and what is no cure.
[`../../slow-checks.md`](../../slow-checks.md) and the entries beside this folder quote their figures.
They are a project of their own (library `toys`) and use nothing but each other and AnTT's prelude.
A file's second line (below the license head, where there is one) says which page it serves and what is meant to be slow.

**Verdicts.**
A file's first line (so counted) is the header of AnTT's fixtures ([`fixtures/README.md`](../../../fixtures/README.md)), and states the verdict under `--step-limit 10000000`, a fifth of the default.
`crates/antt/tests/project_gate.rs` holds the files to it.
Nothing holds their steps.

**One toy:** `antt report --no-cache --step-limit 10000000 src/E1Fun.antt`, in this folder.

**All of them:** `bash run-all.sh PATH-TO-ANTT | diff RESULTS.txt -` says what has moved since the pages' figures were taken.
It takes about a minute and 3 GB, and needs `jq`; its exit status says nothing of what AnTT printed.
When you bring a page's figures up to date, replace the results file.

| page | slow | cures, and what is none | cured in AnTT |
|---|---|---|---|
| index | | | ZonkAllOrNothing |
| 0, `where` | E0Where | E0Section; E0Shut (the price) | E0Mutual |
| 1, `let` | | | E1Fun, E1Slow, E1Written, E1Clause |
| 2, matches | E2Long, E2Recursive, E2Index | in the same files | E2Many, E2Clause |
| 4, one long run | E4Whole, E4Place | E4Cut, E4Doubling, E4Shared | |
| 5, two definitions | E5UseBoxLast (over E5Base, E5Box, E5Prod), E5OneProdLast, E5Refused | in the same files; E5OneBoxLast | E5UseProdLast |
| 7, the function's shape | | | all E7… |
| 9, tactics | E9Tree | in the same file | |
