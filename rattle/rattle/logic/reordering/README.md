# Counting a `close` at its request

Linux frees a descriptor before `close` returns, so another thread may be given that number first. A claim sees only completed calls, among which both files then look open.

But a claim holds of every run, and any run can be reordered so that each `close` replies at once. So the claim also holds with each `close` counted at its request. There, given Linux's table of descriptors, the numbers say which file each call is on.

No contract or verdict assumes any of this. Read `src/Early.antt` and the two results in `src/Proofs/Claims.antt`. `tests/programs/reopen/proofs/Race.antt` applies the one about `always` to a verdict, and then to what is seen of the executable.

`src/Proofs/Paired.antt` shows that each reply follows a request by its thread. Each of MIR's operations needs a line in `Actions` or `Trees`, and std's lemmas import them.

## Limits

- The program has no foreign code, and no call's allowed replies depend on the trace.
- `ensures` is covered when `main` returns, and not when the program exits. `always` is covered on every run.
- `Proofs/Claims` fits only a `main` that never panics, since any other claim first drops the reports.
- A `close` that hasn't returned counts as failing.
- Any other call counts only at its reply, so nothing is said of one that is still in flight. One that is in flight while its descriptor is closed and given again counts as the new file's. A `File` rules that out, since its calls borrow it.
- std's lemma leaves out descriptors 0 to 2, any that `dup2` or `dup3` replaces, and an `openat`'s directory.
