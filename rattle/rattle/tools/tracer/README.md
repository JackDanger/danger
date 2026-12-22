# The tracer

This shows what each thread of a Rattle program did, and what it waited for. It adds probes to a copy of the executable, so the program needs no rebuild, and isn't changed. **No theorem covers the copy.**

```sh
tracer instrument build/rattle traced /dev/shm/trace tools/tracer/probes/compiler.txt
chmod +x traced
./traced build ...                    # Each run overwrites /dev/shm/trace.
tracer report /dev/shm/trace
tracer json /dev/shm/trace > trace.json
```

The command is `//tools/tracer`. `report` prints 26 rows of each table, or a number that follows the path. `json` writes the Trace Event Format, for a viewer such as `chrome://tracing`. It leaves out zones under 10 microseconds, or under such a number.

## The report

A run lasts from the program's first instruction to its last event. That leaves out Linux's freeing of its memory at exit, which can be a tenth of a short run.

Time is charged to a thread's innermost *phase*. A thread is *busy* unless it waits, or spins for a lock.

| Column | What it has |
|---|---|
| `wall` | The phase's share of the run. Each moment is split among the busy threads, so serial work stands out. A moment with none is in no phase. |
| `threads` | How many were busy meanwhile. |
| `alone` | The time when no other was. |
| `busy` | The sum over its threads. |
| `cpu` | The time that Linux ran them. If it is less than `busy`, they were preempted, or slept in a system call or a page fault. |
| `kernel` | The part of `busy` in system calls. |
| `locks` | The time spent getting a `Mutex` that another thread had. |
| `faults` | The page faults that read no disk. Most are first touches. |

Next come a timeline for each thread, and *the longest chain*. That goes back from the run's end, and at each wait moves to the thread that ended it. It stays on a thread that waited for a lock, or went straight from one job to another. `from` is when a part first joins it.

A zone's `total` includes the zones in it, and its `own` doesn't. The heap's table has the `blocks` that each phase allocated, and the most that the whole program had `live` meanwhile. That is rough with several threads, since an allocation or a count is dated by its thread's last zone.

## Probes

A list has a line for each, `KIND PATTERN [WORD] [as NAME]`. The pattern is a function's name as `nm` prints it, without the `#` and hash of a copy, and `*` stands for any text. `WORD` is one of the six registers for arguments, from 0, or `result` if the function has a zone. A function gets its zone from the first line that has one for it.

```
phase app::parse as parse
label app::parse 0
zone app::lexer::*
```

| Kind | What each call does |
|---|---|
| `zone` | It is timed. |
| `phase` | It is a zone, and a phase. |
| `label` | The `&str` at `WORD` labels the innermost zone, and those that then start in it. |
| `count`, `sum` | It adds 1, or `WORD`, to a counter. |
| `allocate`, `free` | It takes or frees `WORD` bytes. |
| `offer`, `join` | A zone that joins `WORD`, usually an address, takes the label of the last to offer it. |
| `task` | It is a zone that takes the phase too when it joins. So a pool's work is charged to its caller. |

[Every trace has](src/instrument/always.txt) `main`, threads, waits, locks and system calls. [`heap.txt`](probes/heap.txt) adds allocations, and [`compiler.txt`](probes/compiler.txt) the compiler's phases, crates, queries and pool.

To mark a part of a function, use [the `trace` crate](trace/src/lib.rt). It is proved, so a proved program can keep its marks.

```rattle
let _zone = trace::zone("parse");
trace::label(path);
trace::count("tokens", count);
```

## Costs

We measured these on a server where reading the processor's clock takes 13 ns.

| Probe | Nanoseconds | Bytes |
|---|---|---|
| `zone`, which reads that clock twice | 36 | 16 |
| `sum`, `count`, `allocate` or `free` | 5 | 8 |
| `phase` or `task`, which makes four system calls | 750 | 48 |
| `trace::zone` | 55, or 3 untraced | 48 or more |

## Limits

- **A probe misses the calls that were inlined.** `instrument` says so only if none is left. Add `#[inline(never)]`, or a mark. That goes for the allocator too. `heap.txt` sees all of a baseline build, and most of one at O3 a crate at a time, as the compiler is. Don't use it on others.
- **A wrong `WORD` gives nonsense, and for a `label` it may crash the copy.**
- A mark doesn't ask for `cpu` or `faults`, so those go to the phase around it. A phase that never ends may show 0 for them.
- Foreign code's threads, waits and system calls aren't seen.
- A thread that gets an ended one's stack goes on in its row. There may be 4,095 rows, and 16 GiB.
- Zones that nest over 2,008 deep aren't recorded. A text is cut at 64 bytes, and a word at 48 bits.
- The copy keeps a file descriptor, which the program mustn't close or replace.
- The cores' clocks have to agree, as they do if Linux uses them for its own. If a trace has only a few thousand events, its times may be 1% off.
- Two runs at once need two copies, with different paths.
