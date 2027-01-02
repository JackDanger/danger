# Go Support in Danger

Danger checks the concurrency of Go programs, and builds `.dg` models into Go modules. It works inside
existing Go modules (`go.mod`) and on single `.go` files, and leaves no generated files in your
repository. It needs [Go](https://go.dev/dl/) 1.21 or later on your `PATH`. Checking a `.dg` model alone
needs Rust instead (see [Install Danger](installation.md)).

## Quick Start

Run `danger` inside any Go module (`go.mod`):

```sh
danger                  # show detected Go module, .go files, .dg models, and commands
danger doctor           # inspect go version, detected Go module, and .dg models
danger check            # model-check Go concurrency (and any .dg models)
danger test             # check .dg expectations and run `go test ./...`
danger build            # build via `go build` (with clean `-overlay` for .dg files)
danger run              # run via `go run` (with clean `-overlay` for .dg files)
```

When a directory contains both `Cargo.toml` and `go.mod`, pass `--go` to target Go or
`--cargo` to target Cargo (or pass an explicit path like `danger check main.go`).

---

## Checking Existing Go Programs (`danger check`)

`danger check` runs Danger's built-in Go concurrency model checker (`tools/danger-go-check`,
which the first check builds with `go build`, offline, from Go's standard library only).

It parses your Go package (`go/parser` + `go/ast`), models goroutines (`go fn(...)` /
`go func() { ... }()`), channels (`make(chan T, cap)`, `<-`, `close`, `select`),
`sync.Mutex` / `sync.RWMutex` (including `defer mu.Unlock()` and `defer func() { ... }()`),
`sync.WaitGroup` (`Add`/`Done`/`Wait`), `sync/atomic`, captured closure variables, and
struct fields, then exhaustively explores interleavings with exact `file.go:line`
counterexample traces.

### Bug Classes Detected

1. **Data races** (concurrent unsynchronized read/write or write/write on shared variables or captured closure vars)
2. **Deadlocks** (all active goroutines blocked on channels, mutexes, or `WaitGroup.Wait`)
3. **Goroutine leaks** (spawned goroutine permanently blocked after the entry function returns)
4. **Send on closed channel / double close**
5. **Lock-order inversions** (two goroutines take two locks in opposite order), reported as a `DEADLOCK`
6. **User `//danger:invariant <expr>` violations** (both package-level state invariants and inline postconditions such as `//danger:invariant count == 2` after `wg.Wait()`)

### Example: Catching Real Go Bugs (`examples/go_bugs/`)

```sh
danger check examples/go_bugs/race_counter.go
#   FAIL  main (race_counter.go:12)  DATA_RACE
#         data race (read/write) on `count` between goroutine 1 (race_counter.go:12) and goroutine 2 (race_counter.go:16)

danger check examples/go_bugs/goroutine_leak.go
#   FAIL  main (goroutine_leak.go:8)  GOROUTINE_LEAK
#         goroutine leak: 1 goroutine(s) still blocked after main returned (goroutine 1 blocked at ch <- 2)

danger check examples/go_bugs/lock_inversion.go
#   FAIL  main (lock_inversion.go:24)  DEADLOCK
#         deadlock: all 3 active goroutine(s) are blocked: ...

danger check examples/go_bugs/closed_channel.go
#   FAIL  main (closed_channel.go:12)  CLOSED_CHANNEL
#         send on closed channel `ch`
```

### State counts and incomplete searches

The Go checker has no preset state limit. Use `--max-states N` to bound each
entry function separately, especially when a loop can keep spawning
goroutines or changing data. The limit must be positive. Use `--entry FUNC`
to select one function.

```sh
danger check main.go --json --max-states 50000
danger check --go --entry RunWorkerPool
```

The initial state counts as one. At the limit, the search can still finish
a cycle by revisiting a known state. The first unseen state beyond the
limit stops that entry with exactly N states. If no entry failed, a cutoff
returns exit code 2 with JSON `"outcome":"incomplete"` and `"verdict":null`.
An invalid limit exits with code 4 and gives `"outcome":"error"`.
A failing entry takes precedence over incomplete entries in the summary.

In a Go module, `danger check --json -- --max-states 5` applies the same
limit as `danger check --json --max-states 5`. Each `.dg` model and Go entry
gets its own budget. A mixed report includes the state count for each
model and counts cutoffs in `dg_incomplete` separately from `dg_failed`.
A cutoff in either language makes the combined result incomplete unless
another check finds a failure, refuses to run or reports an error.
`danger test` also honors the limit for `.dg` expectations. An incomplete
case cannot match an expectation.

[GoCheckSummary.antt](../proofs/src/GoCheckSummary.antt) proves that a
mixed check passes exactly when every component passes (`mixed_pass`).
A later check cannot turn a cutoff into a pass (`cutoff_survives`).
The proof assumes each checker reports its status correctly.

The Go extractor follows resolved helper functions, methods and goroutine
calls. If execution reaches a recursive call, the entry returns
`incomplete` with a source location in `reason`. Increasing the state
limit cannot resolve recursion. Model construction stops with an error
if it would exceed 512 active bodies or expand more than 8 MiB of nested
body source per package. These bounds protect the extractor from deep
or exponentially repeated code. They do not count runtime states.

[GoCallExpansion.antt](../proofs/src/GoCallExpansion.antt) checks the rule
for a path of resolved declarations. Re-entering an active declaration
stops the path (`repeated_stops`), as does resource exhaustion
(`exhausted_stops`). A successful expansion preserves the whole path
(`no_short_success`). This assumes the extractor resolves the declarations
and maintains the active call stack correctly.

The visited set compares [complete encoded keys](../tools/danger-go-check/state_key.go).
Two schedules can agree on program locations and values while only one
orders a read after a write. The key includes each goroutine's clock,
the read and write history, and the clocks saved by channels, locks,
wait groups and atomics. Within each clock component, the checker sorts
the distinct live epochs and stores their ranks, reserving zero for an
unseen event. This lets a loop close when only the absolute times change.

[GoClockRanks.antt](../proofs/src/GoClockRanks.antt) proves that an ordered
list of distinct epochs preserves their order (`ranks_keep_order`), the
race comparison (`same_race_test`), and the componentwise maximum
(`same_join`). The owner increments its component from the largest live
epoch. Under that assumption, `tick_keeps_order` proves that the increment
preserves the correspondence. [StateBudget.antt](../proofs/src/StateBudget.antt)
proves `exact_budget` and `no_implicit_cutoff` for finite admission sequences.
These proofs assume that the implementation collects every live epoch and
recognizes revisits correctly. They do not verify the Go source extractor.

Taking a local step alone can save work, but repeating that choice on a
loop could hide another runnable goroutine. The checker takes a local
step alone only when it reaches a new state. On a revisit it considers all
enabled steps. [GoLocalCycles.antt](../proofs/src/GoLocalCycles.antt)
proves `no_reduced_cycle` for this rule. The discovery index strictly
increases along each step taken alone under this optimization.

Only queued states keep execution snapshots. Expanded states keep their
keys, trace steps and parent indices, so available memory and machine index
width still bound exploration. The [limit tests](../tools/danger-go-check/limits_test.go)
include a 41,000-iteration mutex loop that finishes at 205,004 states.
Run `go test ./...` from `tools/danger-go-check` to check it.

---

## Mixing Verified `.dg` Models into Go Modules (Zero-Pollution `-overlay`)

Add a `.dg` concurrency model directly inside any Go package:

```sh
danger init --model --go handoff
```

Every `.dg` file compiles to idiomatic, zero-dependency Go:

| Danger `.dg` construct | Generated Go |
| --- | --- |
| `param` / `variant` | `const` (respecting `--variant NAME`) |
| `shared` atomics (`u64`, `i64`, `bool`, arrays) | `sync/atomic` (`atomic.Uint64`, `atomic.Int64`, `atomic.Bool`, ...) |
| `shared` `Mutex<T>` + `lock` blocks | `sync.Mutex` (plus `sync.Cond` for `lock ... until`) |
| `mailbox<M>` + `send` / `receive` | Buffered Go `chan` + `select` |
| `proc` / `proc name[i in lo..hi]` | Goroutines + `sync.WaitGroup` |
| `log!(...)` | `fmt.Printf(...)` |
| `aux`, `invariant`, `property`, `spec`, `refines`, `monitor`, `expect` | **Completely erased** (zero runtime overhead) |

Inside an existing Go package, `foo.dg` matches the `package` name of sibling `.go` files and
exports `RunFoo()` plus PascalCase wrappers for any `pub fn` helpers. Your existing `.go` code
calls straight into `RunFoo()` as an ordinary Go function—see [`examples/go_app/`](../examples/go_app/).

### How `-overlay` Keeps Your Repo 100% Clean

When you run `danger build`, `danger run`, or `danger test` in a Go module containing `.dg` files:

1. Danger compiles each `pkg/foo.dg` into `<cache>/go-overlay/<mod>/<hash>/pkg/foo_dg.go`.
2. Danger writes `<cache>/go-overlay/<mod>/<hash>/overlay.json` mapping `"<abs>/pkg/foo_dg.go"` to the cached file.
3. Danger runs `go build -overlay=<overlay.json> ...` (or `go run` / `go test`), forwarding all Go flags (`-o`, `-tags`, `-race`, `-v`, `-run`, `./...`) and environment variables (`GOOS`, `GOARCH`, `CGO_ENABLED`).

**Zero `*_dg.go` files are ever created in your working tree**, so `git status` stays completely clean.

### Standalone `.dg` to Go & Cross-Compilation

```sh
# Inspect generated Go for a standalone .dg model
danger emit --go examples/peterson.dg

# Build and run a standalone .dg model with the Go compiler
danger build examples/peterson.dg --backend go -o /tmp/peterson
danger run   examples/peterson.dg --backend go

# Cross-compile a Go + .dg app for x86-64 Linux directly from macOS
cd examples/go_app
GOOS=linux GOARCH=amd64 danger build -o /tmp/go_app_linux
file /tmp/go_app_linux
# /tmp/go_app_linux: ELF 64-bit LSB executable, x86-64, ...
```

---

## An example to copy

[`examples/go_app`](../examples/go_app/) is a Go module with a model, `handoff.dg`, and a worker pool,
`pool.go`. In that folder, `danger check` checks both, `danger test` runs the model's `expect` lines and then
`go test ./...`, and `danger build` builds the program.
