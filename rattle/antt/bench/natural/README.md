# bench/natural: what a person naturally writes

Six small cubical programs at two sizes each, with the four library modules they import.
They come from a corpus of 52 programs (167 files) in the style of a small library and its use: path algebra, compositions, transport, small higher inductive types, proofs by computation, over closed data of growing size.
These six are the ones whose cost moved when a change to the evaluator was measured on the corpus.
They are kept so that the next change of evaluation strategy can be run on them, before and after.

They are not part of the gate.
The folder is a project of its own whose library depends on `lib` (`antt-project.json`).
To run one, from `bench/natural/src`: `antt report --no-cache Natural/ModTwo128.antt` gives each declaration's status and its steps in both phases.

Kernel steps summed over the file (they move with the kernel and with `lib`, so run both sides of a change):

| program | what it is | sizes | steps |
|---|---|---|---:|
| ParityQuotient | ℕ quotiented by "same parity" (a set quotient by hub and spokes), parity out of it, paths between closed classes | 32 / 128 | 84,938 / 1,001,782 |
| BinTransport | transport of numbers and of functions along `ℕ ≡ Bin` | 32 / 128 | 65,167 / 494,922 |
| ModTwo | ℕ with n identified with n + 2, parity out of it with a lemma at a dimension, long chains of steps | 32 / 128 | 119,935 / 1,403,408 |
| BinAdd | the laws carried from ℕ to binary numbers, at closed numerals | 8 / 16 | 28,288 / 59,586 |
| Palindrome | `xs ++ rev xs` is its own reverse, the composite written as `hcom` over list lemmas | 8 / 32 | 76,691 / 1,228,288 |
| Winding | winding numbers of n-fold loops on the circle | 8 / 32 | 159,249 / 3,982,535 |

ModTwo and ParityQuotient compute through `suc-add`, so they depend on the argument on which `◌+◌` recurses.
With an addition by recursion on its first argument, ModTwo's `chain-parity` at 128 takes 332,351 steps for 470,159.
