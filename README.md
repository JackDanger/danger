# Danger

**Agents: start with [AGENTS.md](AGENTS.md)**, or run `danger help agents`.

**Danger is a strict superset of Rust and Rattle—more powerful than either.** It compiles your Rust and Rattle code, checks every concurrent schedule, proves properties across runs of any length, and uses those proofs to optimize past `rustc`.

Keep your Cargo, Rattle, or Go project. Write the parts that share state in `.dg`, one file at a time: `danger check` finds the exact schedule that breaks a rule, `danger prove` settles it for all executions, and `danger build` compiles the same source to native code.

I built it to push [gzippy](https://github.com/JackDanger/gzippy), my concurrent gzip, further than Rust could take it. I hope it helps you too.

## Try it

```sh
brew install jackdanger/tap/danger
# or: curl -fsSL https://raw.githubusercontent.com/JackDanger/danger/main/install.sh | bash

danger demo
```

The demo shows two workers losing an update, then the exact schedule where it happens. It runs offline, without Rust.

## Beyond Rust and Rattle

- **Beyond Rust:** built-in concurrency verification (exhaustive schedules, weak-memory checks, liveness, mutation auditing), unbounded SMT proofs, machine-checked whole-program memory safety (`--verdict`), millisecond incremental builds (`danger fast`), and proof-driven optimization that beats `rustc`.
- **Beyond Rattle:** Rust and Cargo ecosystem reach (edition syntax, procedural macros, build scripts, unwinding), an LLVM `-O3` + ThinLTO backend, native Apple Silicon and AArch64 Linux builds, and an integrated multi-process concurrency checker and SMT prover.

## Use it on your code

```sh
danger                                 # what Danger sees in this checkout
danger example counter -o counter.dg   # a model to start from
danger check counter.dg --variant racy # watch it fail
danger test counter.dg                 # compare every result with its `expect` line
```

Or ask your agent: *"rewrite the concurrent parts of this in github.com/JackDanger/danger."*

In a Cargo package, these are the commands you already know:

```sh
danger fast --watch      # rebuild in milliseconds while you edit
danger build --release   # optimized native build
danger test --workspace
```

`danger build` compiles through Danger's proof-guided LLVM backend for peak release speed, while `danger fast` uses the native incremental backend for millisecond rebuilds (and `--verdict` attaches a machine-checked memory-safety proof). Run `danger toolchain install`, then `danger doctor` to check your setup. You can also pass `--backend rustc` whenever you want Cargo's stock toolchain.

## How fast

The compiler drops work that the model proves no one can see. On the [eight benchmarks](bench/README.md#december-21-2026), Danger builds ran 1.4–4× faster than `rustc`, and 20–58× faster where the work disappeared entirely. In gzippy, decompression took [29% less time](bench/gzippy-2026-12-22/README.md).

## Learn more

- [Installation](docs/installation.md)
- [Tutorial](docs/tutorial.md)
- [Language guide](docs/syntax-v3.md)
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
