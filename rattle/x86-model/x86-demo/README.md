# A verified compiler

This compiles an expression over 64-bit integers to a Linux executable that computes the value and prints it. `X86Demo/Compiler.lean` has the language, the compiler and the theorem, `CompilerCorrect`. `X86Demo/Output.lean` defines `Prints` and `reliableOutput`, which the theorem uses. The model's encoder turns its instructions into bytes. The proof is in `X86Demo/Proofs`. It uses the program logic for one thread, integer registers, `write` and `exit_group` in `X86Demo/ProofInfra`. The statement depends on neither folder.

The theorem is about the processes of `../x86-user`, in Lean only, not antt. It assumes a file that ends below its stack, valid settings, a valid launch with descriptor 1 open, whose seccomp filter passes `write` and `exit_group`, a finished `execve`, a fair run and a world in which every write succeeds and that never acts (no signal from outside, stop, kill or paging error). `../x86-user/docs/CLAIM.md` says what links that to real systems.

    lake build
    .lake/build/bin/compile 1 2 add 7 mul neg > program &&
      chmod +x program && ./program

On x86-64 Linux this prints -21, as does `../x86-run/.lake/build/bin/x86-run program`, once built, which runs it on the model. `Main.lean` reads the expression in postfix notation and writes the file. It is trusted, as is Lean's compiler.

Expressions have no inputs, so the theorem would also hold of a compiler that works out the value itself. `Expr.code` shows that this one does not.

The program writes one byte at a time, so its output may mix with that of others on a shared pipe.
