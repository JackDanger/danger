# What the compiler can remove

The [inbox program](inbox.dg) sends 200,000 one-kilobyte vectors to its own
worker and receives each one immediately. A general channel supports other
senders. Danger sees all the send sites and can [rule those senders out](../../PROTOTYPE.md#choosing-a-native-mailbox).
The source still uses messages. The compiled loop passes the value directly.

| Implementation | Median wall time | Middle 50% |
|---|---:|---:|
| Danger before, `371cd86` | 14.97 ms | 14.54–15.49 ms |
| Danger after, `492aadc` | 11.31 ms | 11.03–11.89 ms |
| [Rust channel](inbox.rs) | 14.22 ms | 13.84–14.88 ms |
| Rust local `VecDeque` | 12.13 ms | 11.72–12.63 ms |
| Rust direct move | 11.46 ms | 10.99–11.86 ms |

The new binary took 24% less time than the old one on this
workload. It ran faster in 99 of 100 paired rounds. The direct Rust version
had essentially the same performance. This measures self-delivery only.
A message sent to a different thread still needs synchronization.

## Single-owner mutex

[The counted loop](ordinary_lock.dg) acquires the same mutex on every iteration.
Omitting unused notifications alone yielded no measurable improvement
(20.68 ms before and 20.69 ms after). The compiler can now hold the guard
across all two million iterations when the mutex has a unique owner.
The optimizer can simplify the resulting arithmetic too. Startup is included.

| Implementation | Median wall time | Middle 50% |
|---|---:|---:|
| Danger before, `13d26d9` | 21.01 ms | 20.60–21.33 ms |
| Danger after, `1e1a578` | 3.56 ms | 3.23–3.87 ms |
| [Rust locking each time](ordinary_lock.rs) | 21.03 ms | 20.63–21.52 ms |
| Rust with the guard outside the loop | 3.57 ms | 3.28–3.77 ms |

Danger beat the previous compiler in all 100 rounds and the manually tuned
Rust version in 48. This optimization does not apply to a contended mutex.
See the [samples](lock.csv) or run `python3 bench/native/run.py --task ordinary_lock`.

## What a proof removes

`danger build --prove --release` also relies on what was proved. These programs do the same work with
and without `--prove`.

| Program | Proved | Without | With `--prove` |
|---|---|---:|---:|
| [`index.dg`](proved/index.dg) | Each index is in range | 337.7 ms | 294.3 ms |
| [`writer.dg`](proved/writer.dg) | One process at a time uses the words | 448.8 ms | 14.8 ms |
| [`lock.dg`](proved/lock.dg) | Nobody waits for the lock | 617.2 ms | 16.1 ms |

These are medians of 40 pairs in random order with `--backend rustc`, on a busy Core i9-14900K with Linux
and Rust 1.99.1. The proved build was faster in 37, 40 and 40 pairs.

## Reproduce

From the repository root with Python 3 and Rust installed, run

```sh
python3 bench/native/run.py --csv /tmp/native.csv
```

Add `--before PATH_TO_OLDER_DANGER` to include a previous compiler in the
same randomized rounds. The [runner](run.py) checks both atomicity modes,
compiles once, warms up each binary three times and checks each result.
The [samples](samples.csv) are milliseconds for 100 fresh processes per binary,
including thread creation and output. Builds and model checks are untimed.

Measured on an Apple M1 Pro, macOS 27.2.1 arm64, Rust 1.100.1. Both Danger
compilers used `--release --backend rustc`. The Rust baselines used `rustc -O`.
The three inbox baselines differ only in how they transfer the payload.

## Cross-thread FIFO

[Stream](stream.dg) passes 200,000 integers between two threads and checks
an order-sensitive digest. The old Danger CLI locked the inbox for each receive.
The new one takes the waiting messages in one batch when it needs a refill.
The sender still publishes every item immediately.

| Implementation | Median wall time | Middle 50% |
|---|---:|---:|
| Danger before, `13d26d9` | 10.44 ms | 10.03–10.82 ms |
| Danger after, `961a804` | 7.16 ms | 6.79–7.87 ms |
| [Rust channel](stream.rs) | 7.36 ms | 6.65–8.31 ms |

The optimized binary beat the earlier one in 96 of 100 rounds. It beat Rust in
53 rounds, too close to call. [Raw samples](stream.csv) use the same machine
and procedure as above. Run only this workload with
`python3 bench/native/run.py --task stream`.

### What closed the gap with Rust?

The earlier runtime used one mutex for both ends of a mailbox. It locked on
each receive and called `notify_all` after every send. In the installed Rust
1.100.1 sources, `sync/mpsc.rs` delegates to `mpmc::channel`. Its
`sync/mpmc/list.rs` advances head and tail positions with atomic operations
in linked blocks. In `sync/mpmc/waker.rs`, an atomic check avoids taking the
notification lock when nobody is waiting.

To isolate the costs, we compiled four variants of the same generated stream
program with `rustc -O`. The [100-round comparison](stream-variants.csv) used
the ordinary or batched receive method and the ordinary or conditional send
method. The column names are in parentheses.

| Receive path | Notify all on every send | Notify one on empty-to-nonempty |
|---|---:|---:|
| One lock per receive | 9.19 ms (neither) | 8.73 ms (signal) |
| Batched | 5.45 ms (batch) | 5.90 ms (both) |

The Rust channel took 5.80 ms in that run. The main gain came from taking
fewer locks. A [200-round follow-up](stream-notify.csv) with batching held
constant measured 6.14 ms for unconditional `notify_one` (onlyone), 6.17 ms
for unconditional `notify_all` (batch), 6.37 ms for conditional `notify_one`
(both) and 6.43 ms for conditional `notify_all` (ifall). These ranges overlap.
Apple Silicon macOS now uses unconditional `notify_one`. Other targets keep
the empty check. On Linux the standard library calls through to a futex wake.

In a [fresh 100-round run](stream-mac.csv), the median was 9.48 ms before
(`13d26d9`), 5.85 ms after (`b281af7`) and 6.10 ms for Rust. Danger beat
the earlier binary in every round and Rust in 74. Compare within each run
because machine load and scheduling affect all three times.
