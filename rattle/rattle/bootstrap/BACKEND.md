# Bootstrapping

The compiler is written in Rattle, so something else has to compile it first. AnTT does that from source. [The reference](../reference/stage0/README.md) makes MIR, and a small backend here turns it into an x86-64 Linux executable. That page has the command.

The backend is proved. Plain AnTT checks the proof, so it rests on no Rattle binary.

| Part | What it does |
|---|---|
| `backend/` | Compiles MIR's own AnTT values. Read `Program`, then `Control`, `Simple`, `Words` and `X64`. |
| `proof/` | Its proof. `Theorem` has the statement. |
| `mounts/` | Lets plain AnTT load the compiler's theory of x86-64, Linux and the runtime. |
| `assemble.sh`, `modules.sh` | Run the backend in many AnTT processes. |
| `steps.sh`, `image/` | The steps of `../bootstrap.sh`, and the foreign code that it links into the compiler. |
| `skipped`, `uncompiled` | The headers, impls, constants and statics that the reference may leave out of stage 1, and the functions that the backend may. Anything else of these kinds stops the build at the end of that stage, which prints the lines to read and add. |
| `check-steps.sh` | Checks that a stage's files stay in its folder. |

`assemble.sh` checks the proof, for the program at hand as `Compiled.antt` states it. To check it by hand, run `mounts/generate.sh` and then `antt check proof`.

## The theorem

The executable is computed in pieces, each by an AnTT process of its own. If the MIR is for x86-64 and every piece has a value, the pieces in order are a file that [`IsCompiledFrom`](../compiler/backend/refinement/DETAILS.md) the MIR. That is the compiler's own theorem, with the same assumptions and limits. So it says nothing if the MIR can fault on any run, as by calling something that the front end left out. It also holds of a file whose functions all overflow, so only running it shows that it works.

The program is the front end's MIR, with the statics that the build lists. For `reference/` that is all of them, and there is a `main` that turns the status into a byte. Contracts aren't proved of the reference's MIR, so nothing carries them over to stage 1. `pieces_meet_claim` does that only for the MIR that a verdict is about.

## How it stays small

- **Generic code is specialized,** starting from `main`. The semantics already says how to fill in a type, find a method and lay out an enum. So all tables are constants.
- **Every local is in memory.** Most statements become commands in a small language of words, which means a function of memory's bytes. One proof takes that language to x86-64, and the others never see an instruction.
- **Hints say where everything goes.** `Survey` and the shell make them, and each piece checks what it uses. The theorem holds for any hints, though they can add unused items, which take memory. A piece also has no value if it needs a function or a static that the program lacks, or if it would make a function overflow that other hints could compile. That last check isn't proved complete.
- **The runtime is the compiler's own,** assembled from its spec.

## What it leaves out

A function with any of these overflows as it starts, which the theorem allows. `Survey`, which isn't proved, lists such functions, and a program may contain them as long as it doesn't call them:

- The operations on floats that `Floats.antt` and `Scalars.antt` don't list, and those on vectors that `Vectors.antt` doesn't.
- A constant that is reached through a `dyn`, and C function pointers.
- An atomic `fetch` other than adding and subtracting, and an atomic of 16 bytes.
- Bit deposit and extract, carryless products, and widening products and funnel shifts of 128 bits.
- A value that is written in several steps to one of its own operands.
- A type that the program lacks, a frame of 1 GiB or more, or MIR too ill formed to compile.

`with_witness` and a generic method of a `dyn` overflow where they are reached, and aren't listed. All of these end with a silent `SIGTRAP`, as a full stack or heap does. A function with no MIR is an error if compiled code needs it. One that calls through an impl that the front end left out overflows too, but its MIR faults there. If a program has infinitely many instances, compiling it never ends.

## What is trusted

- The front end, which here is `reference/` and its `stage0.sh`. The theorem says nothing of a program whose MIR can fault, and nothing shows that the reference's can't.
- The statement, the semantics of MIR and the model of x86-64 and Linux, as for the compiler. `Theorem` adds `AreComputed`, `file_from`, `program_of` and `usual_config`, with the definitions that they use. That configuration has no AVX-512.
- `mounts/generate.sh`, the model's lock file and the project files, which choose the modules that those names mean.
- AnTT with its libraries, its evaluator, its cache, and the toolchain that built it. It uses the allocator and memory functions in `image/`.
- `../bootstrap.sh` and `steps.sh`, with what they run and read. They pick the crates, write the table of system calls, and hash the logic that the compiler will accept.
- `modules.sh`, `imports`, `Compiled.antt`, and the lines of `assemble.sh` that check the proof, list the statics, and print and join the pieces. Also the shell's tools.
