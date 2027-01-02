# Danger

**Agents: start with [AGENTS.md](AGENTS.md)**, or run `danger help agents`.

**Danger adds checked and proved concurrency to Rust and Rattle.** It builds your Cargo and Rattle projects, explores every schedule of a small model of your concurrent code, proves claims for runs of any length, and uses those proofs to optimize past `rustc`.

Keep your Cargo, Rattle, or Go project. Write the parts that share state in `.dg`, one file at a time: `danger check` finds the exact schedule that breaks a rule, `danger prove` looks for a proof that covers runs of every length, and `danger build` compiles the same source to native code.

I built it to push [gzippy](https://github.com/JackDanger/gzippy), my concurrent gzip, further than Rust could take it. I hope it helps you too.

## Try it

```sh
brew install jackdanger/tap/danger
# or: curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash

danger demo
```

The demo shows two workers losing an update, then the exact schedule where it happens. It runs offline, without Rust.

## Beyond Rust and Rattle

- **Beyond Rust:** every schedule of a small model, races between weak atomics, liveness, an audit that breaks your program to test your claims, proofs for runs of every length, and a machine-checked memory-safety verdict for release builds (`--verdict`).
- **Beyond Rattle:** Cargo packages with procedural macros, build scripts and unwinding, an LLVM `-O3` and ThinLTO backend, native Apple Silicon and AArch64 Linux builds, and the concurrency checker and prover.

[What the results mean](docs/power.md) says what is proved, what is checked and what does not hold yet.

## Use it on your code

```sh
danger                                 # what Danger sees in this checkout
danger example counter -o counter.dg   # a model to start from
danger check counter.dg --variant racy # watch it fail
danger test counter.dg                 # compare every result with its `expect` line
```

Or ask your agent: *"rewrite the concurrent parts of this in github.com/JackDanger/danger."*

In a Cargo package, `danger check`, `danger test` and `danger run` work with the Rust you have. Native builds by Danger's own compilers need its toolchain, for Apple Silicon macOS or x86-64 Linux:

```sh
danger toolchain install
danger doctor --backend llvm   # says what is missing, such as clang and lld on Linux
danger build --release         # optimized native build
danger fast --watch            # rebuild on every save
```

Without the toolchain, `danger build --backend rustc --release` uses your own Cargo and rustc.

## How fast

The compiler drops work that the model proves no one can see. On the [eight benchmarks](bench/README.md#december-21-2026), Danger builds ran 1.4–4× faster than `rustc`, and 20–58× faster where the work disappeared entirely. In gzippy, decompression took [29% less time](bench/gzippy-2026-12-22/README.md).

## Learn more

- [Installation](docs/installation.md)
- [Tutorial](docs/tutorial.md)
- The language: `danger help language` on one page, [what each construct means](docs/syntax.md), [the grammar](docs/syntax-v3.md)
- [CLI and JSON output](docs/cli.md)
- [Go](docs/go.md)
- [Backends](docs/backends.md)
- [What the results mean](docs/power.md)
- [Contributing](CONTRIBUTING.md)

## Thank you

Danger builds on [Rattle](https://github.com/anthropics/rattle) from Anthropic, and on generous work from:

- [xymoxy](https://github.com/xymoxy/rattle), [bthnmrgz](https://github.com/bthnmrgz), [roscopeco](https://github.com/roscopeco/rattle/tree/arm64-verified) and [punnerud](https://github.com/punnerud/rattle-mpe) for ARM64 and Apple Silicon
- [apenugon/maraca](https://github.com/apenugon/maraca), [mysticriverx/maracas](https://github.com/mysticriverx/maracas), [guizo-lang/guizo](https://github.com/guizo-lang/guizo), [rattlex-org/rattlex](https://github.com/rattlex-org/rattlex) and [Krshs90/rattle-guard](https://github.com/Krshs90/rattle-guard) for proof auditing
- [openrattleorg](https://github.com/openrattleorg/rattle) and [rattle-foundation](https://github.com/rattle-foundation/rattle) for keeping Rattle open

## License

[Apache 2.0](LICENSE). [NOTICE](NOTICE) lists the upstream work included here. Danger isn't affiliated with Anthropic PBC or Open Rattle.
