# Contributing to Danger

Thanks for helping! Everything lives in this one repository.

## Get building

You need [stable Rust](https://rustup.rs), a native linker, and Go 1.23 or later (Danger's SMT solver is built in):

```sh
scripts/test.sh
./danger demo
```

`scripts/test.sh` runs the whole suite in parallel, prints only failures, and skips parts that already passed (`--again` reruns them). While you work on one area, run less:

| You changed | Run |
|---|---|
| The prover (`crates/dangerc/src/formal/control/`) | `scripts/test-part.sh prover` |
| Anything else in `crates/dangerc/src/` | `cargo test -p dangerc --bins -- <module>` |
| A command's output | `cargo test -p dangerc --test <file in crates/dangerc/tests/>` |
| The explorer (`crates/danger-rt/`) | `cargo test -p danger-rt` |

To see whether an edit compiles and to run what it does, use an installed `danger` (`danger toolchain install` gets the compiler):

```sh
danger fast -p dangerc      # prints the path of a `danger` that runs
```

The first build takes a minute. After an edit it takes about 0.1 s, and `cargo build` 20 s. Rattle checks the types and borrows there, so let `cargo test` have the last word.

While you change the prover, build it with a profile that keeps what an edit leaves alone, and hold it to the last version:

```sh
cargo build --profile prover -p dangerc                         # target/prover/danger
python3 scripts/compare-prove.py OLD_DANGER target/prover/danger   # exits 1 if a verdict got weaker
```

`compare-prove.py` keeps what each binary said, so the old one runs once.

## Layout

| Path | What it is |
|---|---|
| `crates/dangerc/` | The `danger` CLI and the `.dg` frontend |
| `crates/danger-rt/` | The local model checker |
| `rattle/` | Danger's fork of [Rattle](https://github.com/anthropics/rattle), with AnTT and `mir-llvm` |
| `examples/` | Models with `expect` lines |
| `proofs/` | Proofs of Danger's semantics |
| `tools/danger-go-check/` | The Go checker |
| `bench/`, `corpus/` | Benchmarks, and how much published Rust compiles |
| `docs/` | Guides |

## The Rattle fork

Once `rattle/rattle/build/` has a Rattle binary, Danger finds it automatically.

```sh
scripts/build-toolchain.sh --test                              # CLI and the LLVM backend
cargo test --manifest-path rattle/antt/Cargo.toml              # AnTT
cargo test --manifest-path rattle/rattle/tools/mir-llvm/Cargo.toml
```

Building Rattle itself takes a large Linux host. See [rattle-fork.md](docs/rattle-fork.md). To build on another machine, set `DANGER_BUILD_HOST` (see [backends.md](docs/backends.md#build-from-another-machine)). On Apple Silicon and x86-64 Linux, `danger toolchain install` gets you a working Rattle.

Before editing `.rt` or `.antt` files, read `rattle/skills/rattle/SKILL.md` and `rattle/skills/antt/SKILL.md`.

## Rules for every change

- **Read the [invariants](FEATURE_REQUESTS.md#invariants) and the requests in your area first.** When you finish, note how the feature could be faster, more powerful or easier to use, and delete any request you shipped.
- **Prove it, don't argue it.** If you're unsure whether part of the language works, write a proof in `proofs/` and run it. If it depends on outside behavior, like what LLVM emits, run the tool to check.
- **Every example states its verdicts in `expect` lines.** `scripts/verify.sh` checks them.
- **Never make release binaries slower.** Give up a little compile time first.
- **Work on `main`.** Pull with `--rebase` often and push after each commit. Run `scripts/lint.sh` first: it is what CI runs, with the Rust version that CI pins, and it compiles every test. Use a branch only for experiments you might throw away.
- **Keep the loop fast.** A slow step is a bug. If something is slow twice, measure it and fix it.

## License

Danger's own code is Apache-2.0. `rattle/` comes from [anthropics/rattle](https://github.com/anthropics/rattle), also Apache-2.0. If you modify an upstream file there, keep its header and add a modification notice (see [rattle/CHANGES.md](rattle/CHANGES.md)).
