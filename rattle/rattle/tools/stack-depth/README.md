# Stack depth

This checks that a program's stack is bounded, whatever its input. It reads the program's MIR and its baseline objects, and runs nothing. So its sizes hold only for a proved program with `baseline = True`. A dev build's frames, and O3's, may be larger, and an unproved baseline build has the library's code at O3. It refuses those programs, unless `as_baseline = True` says that a baseline build's sizes will do.

```python
load("//tools/stack-depth:defs.bzl", "stack_test")

rattle_binary(name = "app", baseline = True)

stack_test(name = "stack_test", program = ":app", recursion = "recursion.txt", stack_size = 8 << 20)
```

- **It follows instances,** from `main`, the statics and each thread's entry. So a generic function is in a cycle only at the types whose methods lead back to it. Drops, derives, closures and tail calls are ordinary calls in MIR.
- **A call through a pointer may reach any function whose address is taken,** except what a new thread starts with, which only the spawn calls. And a call through a `dyn` may reach that method of every type that becomes such a `dyn`.
- **Every cycle has to be listed whole.** A line has a bound and then the cycle's functions, as the errors print them. The bound is how often the cycle's frames can be on one stack, and a `#` line above says why. If another function joins the cycle, the line no longer matches.
- **The deepest stack has to fit in `stack_size`,** the size that a spawn asks for, which doesn't include thread locals or the runtime's reserve. It adds up frames along the deepest chain of calls, and prints that chain.

**The ARM64 back end** links the whole program at once, and always optimizes it. With `--arm64` in place of the objects, the tool optimizes the MIR as that link does and compiles each instance, so the calls and the frames are those of the executable. Its list differs from x86-64's, because the optimizer moves functions into others. `arm64.sh` checks the AArch64 compiler, against the stack that its workers get and `compiler/cli/tests/recursion/arm64.txt`.

It trusts the list's bounds, and doesn't notice a new call among one line's functions. It counts a deferred closure as called by `defer`, so it assumes that the closure starts within 4 KiB of the caller of `defer`, or of a thread's start. It assumes that foreign code fits in the reserve and calls no export by name, and it refuses `with_witness`. It has no spec, so nothing proves its answers.

`compiler/cli/tests/recursion` checks the compiler and the formatter with it.
