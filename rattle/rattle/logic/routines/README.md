# Routines

What an `asm fn`'s code means to MIR. In a proved program that has the code, the function's MIR is a stub, which calls a *routine*: a function with no MIR, whose tree runs the instructions.

| Step | Where |
|---|---|
| The author shows that the code gives the contract's answer | `../assembly` |
| So the stub meets the contract, and the program is `IsVerifiedWith` its routines | `../swapping` |
| Any code's bytes do what its tree allows | the compiler's own proof |

So such a program has the code, and not the reference. Only the contract relates the two.
