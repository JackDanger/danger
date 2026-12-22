# Mounts

A crate's specs normally check only with the compiler, which makes their `types` from its source. `generate.sh` writes `build/mounts`, a library for each crate, so that plain `antt` can load the ones that the backend and its proof use. It also lays out the model of x86 and its table of system calls.

| File | What it has |
|---|---|
| `modules` | The modules that are imported. All that they use comes along. |
| `sources` | Each crate's folder, and the files whose types and constants are translated. |
| `stand-ins/` | Types that are written by hand, and modules that replace ones which import much more. |

Nothing checks that these types agree with the compiler's, and nothing has to. The proof is checked with them, and `IsCompiledFrom`, `MeetsClaim` and `file_of` don't mention them.
