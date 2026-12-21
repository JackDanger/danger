# What the compiler proves

> **Notice:** Modified from upstream `anthropics/rattle` by Jack Danger for Danger (2026). See [CHANGES.md](../../../../CHANGES.md).

Contracts are proved of MIR. `IsCompiledFrom` says what the compiler has to prove of an executable, so that those contracts hold of it too.

## Big ideas

- **Every fair run of the executable looks like a fair run of its MIR, unless it is killed.** Each thread, numbered as it starts, makes the same system calls. Requests and replies come in the same order, and the runs end the same way. Runs may be endless, so this keeps termination and deadlock freedom. MIR also explains every state of every run, so it keeps safety.
- **The world may send a fatal signal at any time, but never has to.** That is `SIGKILL`, or one that kills by default and that no fault raises, such as `SIGTERM`, `SIGINT` or `SIGQUIT`, unless it is subscribed to, was blocked or ignored at the start, or is for process 1. `SIGPIPE` isn't one. One that dumps core is covered if the process dies before it first tries to start a thread. Threads may go on for a while, and a call under way may get no reply. A process that is sent one may never die, and then only safety holds. The process counts as killed only if it dies of a signal that the world sent it as a fatal one. MIR has no kills, so it then looks like a program that is still running. An exit, panic, crash or ending by the program's own signal that wins the race counts as itself, unless `SIGKILL` comes while it dumps core. A dump, as after a panic too, may create or replace a file, which no trace shows. An executable can't switch these signals off unseen: ignoring or catching one is a crash, and a block shows in the trace.
- **Pages are anonymous, or a file's.** `map_file` gives read-only private pages that hold a file's bytes as they were when it was mapped, or null, which MIR may always give. A write to them, or a remap of them, faults in MIR, so the executable's `PROT_READ` and `MAP_PRIVATE` mapping never has to take one. `advise_file` passes `MADV_SEQUENTIAL`, `MADV_WILLNEED` or `MADV_DONTNEED` for such pages, and changes nothing in MIR, since Linux reads discarded pages from the file again. A mapping counts toward the bytes asked for, and its refusal isn't a lack of memory. `unmap_pages` frees it.
- **The executable can't invent a lack of memory or threads.** The executable aborts only if MIR does, or where MIR asks for stack or tables. A remap may be refused for no reason. Otherwise it fails to get memory or a thread only if Linux refused a matching request or MIR asked for more than the address space holds, and it can't ask `mmap`, `mremap` or `clone` for more than MIR and the `RuntimeConfig` allow. MIR itself may abort for lack of heap though Linux has refused nothing.
- **A program gets its real arguments and environment.** They are three more statics, made from `inputs_of` the launch. The strings and the lists of their addresses are Linux's own, on the first stack.
- **`ulimit -s` sets `stack_size`.** The compiler's default applies only if the limit is above about 21 TiB, as when it is unlimited. `main` runs on Linux's own stack. Ours claims the limit, or the machine's memory and swap if that is less. Then its other threads get the default. Starting a thread may take the size that the spawn names, or `stack_size` if it names none, plus `thread_overhead`. That is the room that the compiler keeps for its runtime, which `codegen::runtime_config` states, and the room that MIR's layouts give the thread locals. Nothing promises that a thread gets that much.

## Reading order

These definitions are trusted, with [MIR's semantics](../../../logic/semantics/README.md) and [the claims](../../../logic/guarantees/README.md) that they cite. A crate's are in its `specs/`, and none is in `lemmas/`. A build's contract covers a claim in `Type 0`.

| Library | Read | Then skim |
|---|---|---|
| `behavior` | `Behavior`, `Budget`, `Locals` | |
| `linux` | `Executable`, `NewMemory`, `Rights`, `Settings`, `Claim` | `Observe`, `Subset`, `Vdso` |
| `x86` | | `Subset`, the instructions that an executable may run, and what AVX-512 needs of the host |
| `../../../logic/linux/inputs` | `Inputs` | |
| `../../../logic/linux/calls` | `Calls`, `Translation`, `Vectored`, `Messages`, `Attributes`, `SystemCalls` | `Proofs` |
| `../../../logic/linux/descriptors` | `Table` | |
| `../codegen` | `Program`, whose `IsBuiltFrom` is what a build ensures, and for a claim above `Type 0` the statement in `Lemmas/AnyClaim` | `Crate`, `Closed`, and the struct `Named` |
| `../../mir` | | `Items`, `Meaning`, `Constants`, `Bodies`, and `Internal`'s `Grammar`, `Parser` and `Nesting`. Their types are the crate's structs and enums, some by way of `Types` |
| `../link` | | `file_of` in `Loading` |
| `../../base` | | `Bytes` in `Text` |
| `../abi/tables/model` | | `Item` and `IsIn` in `Table` |
| `../codegen/baseline/refinement` | | `function_constants` and `in_constants` in `Internal/Uses` |
| `../../lemmas` | `IfOk` in `Results`, which wraps what each build ensures | `from_le_bytes` in `Digits`, `Width` and `bytes` in `Widths`, and `get_or_zero` in `Lists` |
| `../build/assembled` | With an `asm fn`, `IsBuiltWithRoutines` in `Assembled`, and likewise `Lemmas/AnyClaim` | |
| `../codegen/common/assembly` | With an `asm fn`, `IsAssembled` in `Assembly` | |

## What is assumed

- If the `RuntimeConfig` has `uses_avx512`, which only `--processor` sets, the processor has the parts of AVX-512 that `HasAvx512` lists, and Linux enables them. The executable neither tests for that nor records it. On another processor, even one that is x86-64-v4, it may die by `SIGILL`, as a panic does.
- The model of x86-64 and Linux is right, the processor is x86-64-v3, and Linux enables AVX. That takes the conditions in the model's `CLAIM.md`: on the chip, hypervisor, kernel, launch, resources and platform, on what the world may do, and for progress its premises of fairness, and that no step is held up: Linux starves no thread and leaves none hanging. Most of its conditions on programs are demanded instead: the file may have no writable code, and has to keep to a subset of instructions, but for calling the vDSO's `clock_gettime`.
- Outside the vDSO, no instruction needs a page for data that isn't promised to its thread (proved). Threads use new memory only after the call that maps it has returned (proved). We take these, with the subset and the allowed calls, to meet L20 in the model's `CLAIM.md`, by an argument that isn't checked. `waits_for_return` is silent on a buffered store, a wake's look-up, the kernel's probes, another thread's unmapping, and a second address of a frame.
- The kernel acts as Linux 6.18 intends, and no defect of it or of the chip shows. The model claims no release, and admits a few known or suspected bugs of its own, in rare cases such as a race of a call with a freeze or with older stores. It also misses some rare runs after an event that it counts as harmless or a reply that it allows. Its Lean twin is what is tested, and the two are taken to be equal.
- A new or moved mapping goes in free pages, and spares the gap below the first stack. `RunsAs` and `RunsWell` assume no more of Linux's search for room, since they hold for every `Allocator` that doesn't page on demand. `linux/specs/Lemmas/Placement.antt` gives the model's usual one, which `AnyWorld.antt` keeps to.
- The kernel is built with the calls that the runtime makes, and with those that the model says can't fail, such as `getresuid`. Another call may be missing, if failing is all that it does.
- If a freeze makes Linux start a call again, the call's inputs haven't changed since it first started, but for a time limit. That isn't proved.
- A thread may have a real-time or deadline policy, inherited or set from outside. A thread that never sleeps can then starve another, and only safety holds. The heap and std sometimes wait without sleeping, as when an allocation waits for another thread's free, so even a total program may hang. A thread with a deadline policy can start no thread, unless the policy resets on fork. Either policy's limits may send `SIGKILL`, which is covered, or `SIGXCPU`, which isn't once the program has tried to start a thread or if it was blocked at the start.
- No uprobe is set in the process, since the model then says nothing.
- The vDSO's `__vdso_clock_gettime`, if there is one, acts as the system call does, and uses at most 4088 bytes of its caller's stack. Its code isn't proved.
- If the program reads a clock, `RDTSC` isn't turned off, as by `PR_SET_TSC`. Otherwise ours may die by `SIGSEGV`.
- `execve` finishes. The file reserves room for its statics and tables, so `ulimit -d`, `ulimit -v` and the machine's memory and swap have to allow for them. Otherwise Linux kills it with `SIGSEGV`.
- No unsubscribed signal that kills by default, other than `SIGKILL`, is sent:
  - if a fault can raise it, as with `SIGSEGV`,
  - if it dumps core, as `SIGQUIT`, `SIGABRT`, `SIGXCPU` and `SIGXFSZ` do, and the program has tried to start a thread or tries to before it dies, even if the signal came during the call that subscribes to it,
  - once the program has blocked a signal after trying to start a thread,
  - during a freeze or other disturbance in `CLAIM.md`, or while its mark lasts,
  - to process 1 once it has trapped, or
  - if a `signalfd` of the process, even an inherited one, could read it though the program hasn't subscribed to it.

  std makes no such block, and makes such a `signalfd` only in its raw `os::linux::signalfd4`, and in `Signals::new` just before that subscribes. In each of these cases, `keeps` holds at every state before the signal is sent, but nothing covers the rest, in which threads may still make calls. In the model, one thread may start a call again while another takes the signal, which MIR's trace wouldn't show.
- No other process has access to a file that the program maps, so none changes or truncates it while it is mapped. The program doesn't do that either, through another handle, and no proof checks it. Otherwise a read of its pages may differ from MIR's, after a discard too, or raise `SIGBUS` past a shortened file's end.
- The executable doesn't change and stays readable. Each of its pages can be brought in, which a hole on a full tmpfs can't. No other process changes the limit on its stack. A lack of memory doesn't make Linux fail in a way that the model lacks (L17 and L18 in `CLAIM.md`).
- Linux doesn't refuse to grow `main`'s stack where the executable touches it within its limit. Ours grows it only by a system call, and tries smaller sizes if that is refused, as under `ulimit -v`. The theorems cover that.
- Every timed wait expires, though Linux may treat one of centuries as endless.
- If Linux grows the first stack where the model doesn't, as it may for a profiler, the run doesn't depend on it.
- No open file is the process's own memory, as `/proc/self/mem` is. No proof checks this, any path can be a link to such a file, and without it even memory safety is lost: with `lseek` or `pwrite64`, a write to that file reaches any address.
- Descriptors 0, 1 and 2 are open at the start. Otherwise a file that the program opens can take one of those numbers, and a print can land in it. The theorems about calls hold either way.
- The model assumes more of files, with the same risk. The process isn't sent and doesn't hold, open or try to open a special file, such as most devices or a file in `/sys/kernel/debug`, and it changes nothing in `/proc` or `/sys`, even through another file or by opening or reading a file. It doesn't write to or otherwise change a raw disk, such as `/dev/sda`, that is mounted or otherwise in use, or a file that backs a device, swap, mount or layer in use. Nor does it set up, change or remove devices through a socket. U1 and U2 in `CLAIM.md` list the files. No file server, such as a FUSE or network one, answers outside what the model allows, and no other event of U9 happens. Other processes may change any ordinary file but the executable, or one that backs a device, swap, mount or layer in use.
- A system call may raise `SIGPIPE`, which the executable has to ignore and which isn't blocked at the start. It raises no other, not even a fatal one, so a `SIGXFSZ` from the program's own write isn't covered. If the program blocks a signal before it first tries to start a thread, that signal may arrive once the call has returned, and wait for a `signalfd` to read it. One that it could block may arrive at any time if it is blocked at the start. No other signal but a fatal one arrives or is pending, even one that's blocked, that only stops the process, or that comes from a timer, a terminal, a child, an inherited descriptor or a limit on CPU time or file size. One that Linux drops at once doesn't count, such as a hang-up's `SIGCONT` unless that is blocked.
- No seccomp filter refuses `restart_syscall`, or a usual use of a call that this program needs. `NeedsCall` says which: `sysinfo`, `getrlimit`, an `rt_sigprocmask` that only reads an address, `rt_sigaction`, `exit_group`, and those for each operation that some run of its MIR gets to with these inputs. For a call with commands, such as `ioctl`, that means only those commands. A filter may ban all others, so the executable can't make them. It may compare the whole registers that a call uses, since the upper half of a `u32`'s is zero.

A program can break these by its own calls, and no proof sees that:

- Memory files, tmpfs, pipes, sockets and queues take memory outside the budget, so it can get itself killed. With huge pages, one touched byte may cost 2 MiB and a partial unmap may not free at once, so memory runs out sooner. A map of exactly 2 MiB asks for a huge page. Other multiples of 512 KiB get what Linux gives by default, any other size declines them, and a remap keeps that.
- If it blocks a signal after a spawn, which std doesn't offer, one that Linux would have dropped can interrupt another thread or kill the process.
- Its terminal may send a signal if it reads or writes there from the background, where surviving Ctrl-C can leave it, or if closing it makes the other end hang up.
- An inherited descriptor needn't meet `may_open`. With an owner, a lease or a watch, or as the master of its terminal, it turns an ordinary call into a signal, and a full queue turns a blocked real-time one into `SIGIO`. It may also be the executable.
- An inherited socket may have options that `may_pass` would refuse.
- It can ask a service, as over a socket, to signal or trace it.
- Dropping a capability lets its user's other processes change its scheduling, and trace it if it is dumpable.

## Limits

- The theorem holds of what the compiler writes. That it writes anything is tested, and not proved.
- Nothing is claimed of a program that can fault on any run with this launch's inputs.
- At a `max_type_depth` of 0 the inputs have no layout, so every program faults and nothing is claimed.
- Only MIR makes the inputs read-only. A write to them by unproved code doesn't trap.
- A program's only system calls are `report` and those in `allowed`, and it has no foreign code.
- `report` writes to descriptor 2, whatever file that is by then. It may block, fail or send only part of its text. Linux sees a `pwritev2` with an offset of -1 and no flags, which a filter has to pass if the program can panic. A program's own `pwritev2` faults with that offset and no flags.
- A call with commands has a name for each one that is allowed, such as `fcntl_getfl`, and still takes the command's number. A sleep may end at any time, and a clock may give any bytes. Reading one isn't a fence, so a later load may run first.
- A call faults unless it meets `may_take`, `may_start` and `is_joined`, and each path ends at its only zero within 4096 bytes, or 16 for a thread's name. Only a buffer that is sized in bytes may be empty, and then it has to start at address 1. Reading or listing extended attributes needs room. A path can't be null, nor can a buffer that MIR promises is filled.
- A buffer whose size is in memory, such as the address from `accept`, has 128 bytes, or 512 for `TCP_INFO`. That size has to match, less 8 for a file handle's header, so a longer handle or label is out of reach. Neither may be null, but `recvmsg`'s address may be null or have any size. `accept4_no_address` and `recvfrom_no_address` take a zero for theirs. The last two bytes of each of `poll`'s entries have to be zero. The buffers of `recvfrom`, `ppoll` and both `select`s can't overlap.
- `select` always takes 1024 descriptors, and Linux leaves the bits past the end of its table unchanged. `msgget` makes no queue, and `msgsnd` sends no empty message. `statmount`, `listmount`, `name_to_handle_at`, `lsm_get_self_attr`, `msgsnd` and `msgrcv` each take one more argument than Linux does.
- The sizes and flags that come back may be anything, and don't say how much was filled. `poll` and `select` may give any count below 2^31, and any bytes in their buffers.
- A call like `readv` takes up to 1024 buffers, and one may be empty if it starts at address 0 or 1. No listed buffer may fill the list, or `recvmsg`'s header. `sendmsg` and `recvmsg` take no control data, and the flags that `sendto` and `recvfrom` do.
- `getxattrat` and `setxattrat` take a header of exactly 16 bytes. The trace shows the value, its size and the flags instead.
- On some files, such as an eventfd, `writev` is one write per buffer.
- The trace doesn't show where buffers are. If two outputs overlap, the later one may show the other's bytes.
- Nothing ties what a `signalfd` gives to the signals that arrived, or says that one is ever read.
- Nothing ties a descriptor to a file. In MIR, a call that opens something may give any number, even one that is open already. A call may fill a buffer with any bytes, and one whose result has no limit, such as `lseek` or `dup2`, may give any word, so nothing says that `time` or `times` filled its buffer. `getdents` and `getdents64` skip the padding after each name, so a program can read what its buffer held before, even if that was uninitialized. It can also read uninitialized bytes by sending them through its own pipe or queue, or passing them to `poll` or `select`.
- A filter that passes every call named in `NeedsCall` and `IsCallFor`, those of the table and `restart_syscall` suits every program. If `main` has a limit, a filter may ban each call that the limit doesn't allow and the runtime doesn't make (`needs_only`). That goes by a call's name, and not by its descriptor. To ban the calls for memory, threads or waits takes a proof about the MIR.
- Nothing bounds the stack or the space for tables. The executable may overflow at any call, storage, first use of a thread local or request for tables, so one that always overflows as `main` starts is correct. Only running it shows that it doesn't. Ours does if `ulimit -s` is too small for its arguments and the room that the runtime keeps.
- A panic is a `SIGILL`, which may follow a `report` of its message. An overflow is a silent `SIGTRAP`. Either may leave a core file. An overflow means running out of room, or needing a type that is too large for the target or too deep for the build's `CompilationConfig` (`type_overflow`). Hitting a guard page counts as a crash, so a backend has to check the stack.
- The trace says what each call sent, not what a file ends up with. It lacks the bytes that `sendfile`, `copy_file_range`, `splice`, `tee` and `ioctl_ficlone` move, and `sendfile` and `splice` may deliver what is written to the source later. Writes that overlap in time may mix, and one that fails or gets no reply may have sent some bytes. Closing a socket may drop bytes already written. Ctrl-C may discard what was written to a terminal. A read may discard the rest of a record, as on a datagram socket. Any call that fails or gets no reply may have had its effect, even half done, or after the process is gone. A call that overlaps a `close` may use the old file or the next.
- The loaded file may take up to 5.3 TiB if it is position-independent, as ours is, and otherwise 106 TiB. A padded one may fail to start, be refused memory sooner, or be killed for touching its padding. One that is fixed below `mmap_min_addr` may fail to start too.
- Nothing bounds time. So `wait` may spin, or time out after any time, even where MIR gave no timeout. Ours calls `sched_yield` for a timeout of zero.
- On x86-64, MIR makes `fetch_or` and the like compare-exchange loops. A thread can retry one forever while others keep changing the word.
- Nothing caps `thread_overhead` or the size that a spawn names, and `stack_size` may be 21 TiB. A huge value of any would empty the limit on refusals, since starting a thread could ask for more than Linux ever gives. A size above 2^47 - 8192, which Linux rejects outright, counts as zero. A spawn whose size and overhead total more than that may be refused without asking Linux.
- A caller picks where an overflow comes by setting `ulimit -s`, which Linux caps at 8 MiB for a setuid executable. A large limit lets Linux kill a runaway recursion for memory. Under `ulimit -v` or strict overcommit, what ours claims is lost to the heap. A core dump that is piped to a handler has all of it.
- Nothing promises that a block grows without a copy. Each remap, even a refused one, lets the executable ask for its whole new size and one unmapping, so a huge one, or many, would empty the limit on refusals.
- Memory, mappings and threads are bounded only as totals over the run. Growing `main`'s stack isn't counted, and ours grows it all as it starts. So an executable may never unmap, split its mappings or keep finished threads, and be refused where a careful one wouldn't be. Ours keeps at most two ended threads' regions for later spawns, and unmaps them when Linux refuses memory or a thread. A thread gives up its region only as it exits, which may be after std's `join` returns, so a limit with room for just one stack can refuse the next spawn. An unmap may first discard what the pages hold, which isn't counted. Each map earns one unmapping, for advice on huge pages, which an executable may spend on `munmap` too.

## From a contract to the process

`linux/specs/Claim.antt` says what `main`'s contract means of the process, and it follows from the logic's `IsVerified` and from `IsCompiledFrom`. It means something only beside `IsVerified`, since ill-typed MIR may abort freely. It rules out a panic unless the claim permits one. A panic that is permitted may still show as an overflow. Overflows all look alike from outside, so `has_cause` also gives the whole run of MIR that explains each fair run that isn't killed. Most claims read only completed calls. `linux/lemmas/InFlight.antt` shows that a claim also holds of an unfinished call with some reply, which may be an error. So it limits which call is made, but not the bytes that it sends.

A killed process keeps `always` and `main`'s limit, but `ensures` says nothing of it, and `is_explained` gives a run of MIR with its whole trace. `ends` is about every fair run, so a kill doesn't help to meet it. Nor can an executable that faults or signals itself pass as killed, since it would do so in a run with no kill too.

MIR's `end_by_signal` ends the run with its signal, one that kills by default with no core dump and that no fault raises. The executable unblocks the signal in the calling thread with `rt_sigprocmask`, sends it to that thread with `tgkill` after `getpid` and `gettid`, and calls `exit_group` with 128 plus the signal if it is still alive. So the process ends killed by that signal, as `signalled` in `Behavior`, or exits with 128 plus it, as `outlives_signal`. From the unblock on, the trace leaves out that thread's calls, since MIR shows the ending as one request at the end of its trace. An exit names `exit_group`, so neither ending passes for the other. A process that dies of another signal that the program didn't end by is still a crash.

If `main` has a limit, each request is within it, even one with no reply yet, and so is a panic. An exit looks like a return, and the heap's abort like any overflow, so `linux/lemmas/Limit.antt` bounds those of the run that `has_cause` gives. A ban on mapping, spawning or waiting doesn't carry over, and nor does a limit cover the runtime's own calls, or one that the trace doesn't show.

Its `ends` is weaker than the logic's claim of termination. It drops `threads_return`. Any system call may hang, except those that the claim assumes to return and the untraced `sysinfo` and `getrlimit`. A program can still make a call that it assumes to return wait for itself, and no proof sees that.

Both theorems run the process in `outside`, a world that remembers only which signals it may send, and which fatal ones it has sent. It may give any reply that raises at most `SIGPIPE`, but grants no thread once it has sent a fatal signal that dumps core. `linux/lemmas/AnyWorld.antt` carries the claim over to any world with state that acts on the process only by those signals and the order of wakes, and whose replies keep those two limits (`raises_only_sigpipe` and `grants_no_late_thread`). That world has to describe the process's requests, including the untraced `sysinfo` and `getrlimit`, and keep its own promises, for the process to be `Defined`. For it to end, the world has to promise, from some time on, a reply to each call that the claim assumes to return and to each untraced request. If its clock has state, the model also assumes that no load visibly overtakes a reading (U13). Under a real-time or deadline policy, a world that never orders wakes ends the claim at the first order that Linux forces.

The model's kernel keeps the numbers of open descriptors, which MIR doesn't. So `follows_table` adds that each is unique at any time: a call acts on each of its numbers in one step between its request and its reply, and a number that it gives wasn't live, unless it asked to replace it. A `close` removes its number even if it fails. The table can't show that no descriptor leaks. `IsHost` asks for `Launch-loose`, which lets EPERM refuse a call and turns off the model's optional rules, such as that a new number is the lowest. So nothing assumes that the model sees every new descriptor.

## The proof

None of this is trusted, except `x86`'s `Subset`. `linux/lemmas/InFlight.antt`, `linux/lemmas/AnyWorld.antt` and `Limit.antt` draw consequences from the theorem, so read their statements and definitions if you rely on those.

| Library | Read | What it has |
|---|---|---|
| `instances` | `Program` | MIR's machine, where a call may also run a specialized function. With none of those it has MIR's runs |
| `function` | `README.md` | What a backend proves of one function |
| `threads` | `Theorem` | If every function is implemented, so is the program, on a machine with store buffers |
| `model` | `README.md` | Lemmas about the model of x86-64 and Linux |
| `x86` | `README.md` | That machine follows the model's instructions |
| `assembly` | `Follows` | So does the small machine that an `asm fn` is proved on, with the bytes that it assembles |
| `linux` | `lemmas/Linked` | It follows the model's kernel too, and what is left for the linker |
