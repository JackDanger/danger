# Inlined frames

`perf` charges inlined code to its caller. This tool says which inlined function each instruction of an O3 build came from, and leaves the code as it is.

1. **Build the recording compiler.** It is the compiler with `hooks/` in place of `compiler/backend/hooks`, whose functions are empty.
2. **Build the program and its libraries with it, at O3.** It writes the same code as the usual compiler, and prints a record of each function. Keep its standard output.
3. **Run `frames`.** It prints a copy of the executable, with the records as DWARF after its end. It leaves out a function whose bytes aren't those recorded.
4. **Profile the copy.**

None of this is proved, so run every command below in a sandbox. That includes `report.sh`, and anything else that parses the copy, such as `perf report` or `tests/check.sh`.

In a copy of the checkout, this leaves the recording compiler as `build/rattle`:

```sh
rm -r compiler/backend/hooks && cp -r tools/frames/hooks compiler/backend
./bootstrap.sh PATH/TO/rattle &> log    # Its last stages print records.
```

Then, with `frames` from `//tools/frames/cli:frames`:

```sh
build/rattle build --unproved -O3 --output app .. > records
frames app records > app.frames && chmod +x app.frames
perf record --no-buildid ./app.frames
tools/frames/report.sh perf.data app.frames
```

`report.sh` sums each event by source function, with and without what that inlines, by inlined call of the library, and by crate. It needs `llvm-addr2line`. `perf report --sort srcfile` also sums by inlined function, since each is written as a file of its own.

A program with foreign code keeps its image's build id, so without `--no-buildid`, `perf` may take another build's symbols from its cache. With it, `perf record` doesn't open the copy. So if it won't work in the sandbox, put the sandbox's command before `./app.frames` instead.

## How it works

No pass carries frames. The hooks show each version of a function, and the recorder matches its lines with those of the version before, as a diff would. It goes by the registers and blocks that a pass kept, and then by operators, constants and order. So a new step needs no hook of its own, if it ends where the others do.

| Folder | What it has |
|---|---|
| `hooks/` | The recorder. Start at `src/matching.rt` |
| `records/` | What it prints |
| `cli/` | `frames` |
| `tests/` | A program whose constants say where each instruction belongs, and `check.sh` for its copy |

## Limits

- **A frame is a guess.** On generated programs, about 97% of the instructions whose function is known get the right one. An instruction that stands for several functions' code goes to one of them.
- **A timer's sample lands just after the slow instruction,** which may be in the next small function. Use a precise event, such as `cycles:pp`, where the machine has one.
- **Only O3 is covered,** and a dev build's inlined code still goes to its caller.
- **There are no source lines or unwind tables,** so a stack ends at the first call that wasn't inlined.
- **The recording compiler is unproved,** so take no verdict from it.
