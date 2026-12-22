# What a system must match

The claim is a simulation of whole runs: some `Run` of the model follows each real run of a `Defined` program, while the assumptions hold and the world and allocator keep up. It is tested on Linux, not proved. It is one-sided: the model also allows runs that Linux never has, so a program that refines another in the model need not match it on Linux. `../README.md` explains worlds, allocators and scopes, and `COVERAGE.md` what is not `Defined`.

Fix

- an allocator `A` and scope, for `x86Isa` under `Linux.kernel A scope`,
- a `Host` that is `Valid` at a level of evidence (`../../x86/docs/CLAIM.md`), and a `loadable` file and launch,
- a world, with a **map** from a real state and the trace so far to a world state, `Initial` at the start,
- a machine of which the `UserConfig` of the host is true (`Chip/Claim` in `../../x86`), and its kernel, the **system**,
- a **real run** of the file there with that launch, from the end of `execve`.

A **start** is a state that meets `Start`. The Details bound which events a real run **shows**, and when. What they leave open, such as exact times, is a **choice**, except for a few **picks**, which come with the map as a function of the run. The claim holds if, for some choice, until the claim ends:

1. If every start is `Defined`, some `Run` from a start follows the real run. Real times go monotonically to positions in the `Run` with the same trace, status and mapped world state. Outside the vDSO (library code from Linux), each thread completes the same instructions, in order, with the same encodings and, before and after each, the same values in the registers that user code can read.
2. Otherwise that holds until the trace equals or extends that of some state reachable from a start and not `Modelled`.
3. In case 1, if the claim lasts the whole real run and the premises under Fairness hold, the `Run` is `Fair` and the real run passes each of its states.

The claim **ends** as soon as

- an assumption fails, or the run shows an undefined act that the world lacks,
- the world cannot give a sample (as of RDTSC) that the chip gives, or mirror a step of a clock, a device or a process outside the model, or
- the system is Linux and does, by design, what the world or `A` does not allow (Ends).

Ends depend on the choice, so a world or `A` that forbids an open order or form, or whose optional acts or parts depend on one, may lose the rest of the run, as may any where a thing is harmless only under another choice. The map does not see the future, but the claim is about each map and run, so a client may choose the map afterwards, say one that starts the world with the number of stops to come.

A system **matches** `Linux.kernel A scope` on the hosts, launches, worlds and maps that it serves if the claim holds there in every real run and it meets its duties. `Linux.kernel .any` models what Linux 6.18 intends. No release is claimed to match, and ordinary programs can hit defects of Linux and chips.

Memory is compared only through instructions and events, and the outside only as the map reads it.

# Details

Assumptions are listed by the system, cited (A), or about the **Chip** (L1–L7, L10, L19), **Hypervisor** (L8), **Kernel** (L9, L11–L12), **Launch** (L13–L16), **Resources** (L17–L18), **Program** (L20) or **Platform** (L21). The **World** (U1–U13) has undefined acts. Numbers have gaps.

## Terms

From here through Fairness, "Linux" with no version is the system that is to match, and "the process" is any process in the model.

- A **world call** is one that `Linux/` passes to `Signature.external`, whose entries, with what `Linux/` asks of their replies, are **rows**, or, in a shared mapping, `MADV_REMOVE` or a shared futex call. A wake on one word is one just if the word `isExternalFutex` at its last lookup.
- Linux acts **by design** unless a bug of its own is at work.
- An **act** is a step of the world on the process (`WorldAction`).
- An access is **promised** if `State.space` grants it, which it never does on a page that `lingers`, as after `MADV_FREE` or during a discard. A copy by Linux is also promised on a page that the main stack is sure to gain (`mustGrowTo`) with the right for it. That page counts as holding zeros.
- A signal is **due** for a thread if it is pending for it or its process and not blocked. A stop is due from when Linux tells the thread until it halts or Linux drops the stop.
- **World code** is any code of Linux that `Linux/` does not follow, in a call or not, with what it calls.
- A **disturbance** is a freeze (by Linux's freezers), a wake for Linux's own work such as live patching, a start with signals pending or marked as pending, or world code that masks a thread unasked or **marks** it to look for signals (`signal_pending`) other than for a due one.
- A thing is **harmless** if all that appears of it, to the process or in what Linux does outside as the map reads it, shows as a step that world and model allow, is recorded in the `Host` or launch, or is left free by the allocator or model. Otherwise it counts from where more first appears. Any change in what case 1 compares appears, even if nothing reads it.

## Ends

- The third end falls only at a state of the world, even one that user code causes, or at an error, refusal, act or other reply that this document leaves to the world, or that `Allocator.any` allows and `A` forbids. A reply must fit its row, if any. If the call had an earlier effect that no step matches, the claim ends at that effect.
- In the second end, and for what `willMove` owes, a step counts only if the map shows it or it shows as an act.
- Picks count as real and by design. Ends and Fairness are read with choice and picks. Events before an end, even at its moment, are in the `Run`.
- The run is over once the status shows. After that only Processes speaks of the outside.
- Case 2 tests every allowed order of the trace, with or without calls under way. It ends as soon as a hidden schedule or address could lead out of the model, perhaps before proved code inside an unproved program starts.

## What a real run shows

The tables force acts, and other events where Form allows them, and override the other rules. Here, under Ends, and in U lines and assumptions, a line that asks what the model, a row or `A` would do, allow or hold may be read given what Linux really did, in its order.

- **Form.** `Linux/` says which requests, replies and notices (`Linux/Interface`) a call, fault or signal leads to, in what orders, and how they are built from registers and memory. A call that the model fails or starts again before it asks the world has no request or reply. Unless a table or pick asks for or allows it, `queueFull` never shows, `allocRefused` only if `A` can give no grant, and a `cut` only
  - if its call returns, or its thread ends, before the claim ends,
  - for a reply that asks to start again, or
  - as the first request for its reply in a call that has shown a `cut`, fails before it sets the mask that it names, or whose thread is marked from then, and from setting it, until that reply or until the mark goes in world code.
- **Content.** These are the real registers and memory, and a reply has the real result. A request that the model adds, as for a count, gets what Linux uses, or the error. What a request does not carry, such as the address of a buffer or bytes that Linux reads beyond the row, does not show and may change the outcome.
- **Time.** A call's requests, replies and notices lie between its start and return. The effects of a request and, in a world call, Linux's waits and lookups outside (as of a descriptor) for the reply lie between request and reply (but see U13). So do the lookups of paths in `execve`. A lookup that finds a thread of the caller's process is not outside. An act shows while what it stands for happens. An undefined act may instead show just before an event or effect of its call that no step matches.
- **Loose ends.** The last close of a file may follow the reply if a mapping or another call held the file, or the call restores a mask or has several messages. So may all that a call does after it installs the new descriptor that it `returns`, and queued work that uses no buffer of a call, such as data on its way over TCP, which is then no effect of the call, nor U5 or U13. A failed `mmap` may count as a mapping until it returns. `shmat` may set its time and process, and count as two attachments, until it returns, and splits, moves and removing a part change these, and the time of detaching, unseen. While a thread or process starts or ends, or `execve` replaces a program, Linux takes many steps outside that have no request of their own, such as closing descriptors, dropping locks, freeing numbers and moving children to new parents. Those of `clone` follow any request, those of `execve` its reply, and else they have only the order that Processes gives.

Outside `SigInfo`, arguments, results and new numbers, events name a thread by its index in the model's list, which is never used again. The first has 0, and each thread or child that starts in the model has the next, in the order of `started` and `forked`. A data segment with a null selector counts as unusable.

Nothing else is described. Examples, which are no effects of a call unless it asks for them: other timing, memory use, accounting, audit, the kernel's log, core dumps, the times of mapped files, stores to them that no act shows or has read, holes filled as pages are brought in, and what others learn from `/proc` or `process_vm_readv`. A value that the model leaves free may depend on secrets.

### Choice and picks

The claim must hold for whatever the map picks. A pick out of bounds, even by the choice, is void: an act that it adds does not show, and a name, part, list, bit or count is chosen. The map picks

- whether each act marked **optional** below shows, and what an optional read or any `take` asks for, if anything,
- how many further ticks of a timer, `dropWakes`, `lateEnd` and optional acts that only read show, and where: within their bounds, last at their moment or just before a reply, and finding what is there. These are finite in finite time, and no such tick or `dropWakes` falls while Linux posts a signal, changes what is pending or holds the timer, nor a read where that of a device would be U13,
- whether `WorldAction.expire` stands for the act of a sending or tick and the `setTimer` for it,
- whether repeats count as one call and, unless the program is ending, whether an error for `threadId` shows instead as refused by `A`, and whether one for `openMapping` shows instead as a name, where the call asks for no huge pages,
- names of files, how the replies to `readMapping` split the bytes into non-empty parts, `fixedLayout` where L16 allows it, the order of `descriptors` and, if the load fails, all of them, and bits and counts that may be anything, unless it leaves the real ones. Which value never used before a new name gets may also depend on the trace before it, but not which file a read names.

All else is chosen, such as times, forms, the numbers of mappings, and how an access that is not atomic splits into acts.

### Calls

| What | How it shows |
|---|---|
| Input | As it was when the call started or, for one of several messages, when that started. The first starts with the call. After a count, as at its reply. |
| Output | Up to the last byte written for the buffer or promised by the result. A byte shows what was last written there, through any address, for the call or message, other than for a later buffer of the reply, later range of a vector or the count of the message, or else what it holds when the call or message has done its work, before Linux updates an `rseq` area or ends the thread. `PR_GET_AUXV` may show any bytes up to its result. |
| Data that others, or the call itself through a file, change meanwhile (`pinData`) | The request has what is sent or polled as at a chosen moment of the call or message before the request. After a change since then, even before the request, `Request.changed` with its raw bytes (chosen where the call also fills them), a chosen number of times before the reply. Each read for it of a byte that is sent or polled finds what the request or an earlier such `changed` has for that byte, or what the call wrote there. |
| A call that locks (`Locking.drains`) or drains before it asks | Lookups may precede the request until the thread's stores from before the call or message have reached memory. A reply, other than to `timeout`, shows alone only if the model allows that (`drainThenSend`) and the call or message has an effect or its result before then, or fails on those early lookups. In that case it must, or may if another line asks for `cut`. |
| A call whose arguments are copied (`unpinReads`) | Lookups, waits and effects may precede the request until Linux has last read them. This holds of `execve` if its pointers or strings change or go meanwhile, or reading them grows the stack. Its strings, the time of `sigtimedwait` and what the model reads for a futex call before it asks show as Linux found them or, if unread, as at a chosen time. |
| A wake on one word, even by `wakeOne` | A request if it is a world call, which may follow its lookups and their waits. |
| A call that gives descriptors (`FdUse`) | Taking a number and giving it back are effects. If it `returns` one, the reply as Linux installs it. Else the reply after the last install. |
| (a) Other than for `execve`, Linux takes a number that no `FdUse` or `clone` accounts for, given its reply, as for a message over netlink. (b) The soft limit on descriptors changes other than for `setsLimit`. | `WorldAction.forgetFds` as it happens, or just before the reply to a `clone` then under way: for (a) if the process has `lowestFds` and `fds`, for (b) if it has an `fdLimit`, or had one at the request of a `setsLimit` that has no reply yet. |
| A reply does not fit `openFiles` because another process took the file, or an `epoll` list with it, by `pidfd_getfd`, its number was passed in options of `mount` or `fsconfig`, a message over netlink or a write to a file, or Linux, acting for another process, held it past `close` | `WorldAction.forgetFds` just before, if the process has `lowestFds`. |
| Several requests in one call | A lookup for the first may serve the rest. A count that succeeds has no output. Later messages show if Linux tries them. |
| A call interrupted as Linux tells several threads to stop, end or take over signals | Despite other lines, the rest may show once all are told, and a message before the last, or a call that returns a descriptor, may show uncut. |
| A time limit | It may start before the request. The time left in a reply or later message shows as Linux counts it, even if read or stored later. One that is read-only has no output. |
| A call that sets a mask | If it restores the mask itself, its last reply comes then, if at all. |
| A timed wait that is no world call | A request as it last joins its queue (for `futexLockPi`, at a chosen time from then until it sleeps), and a reply only if it fails for time, once the limit that Linux keeps is up. No request need show if it (a) finds the word changed, unreadable or read-only, (b) ends for no reason or for a disturbance that does not show, or (c) leaves its queue unwoken where a wake or move, begun before it is back in user code, would have found it, had it alone stayed. `futexWaitv` joins, and its wait begins, at its last word. For it and `futexLockPi`, no request need show if the call overlaps the end or `execve` of another thread in its address space, or if it does not fail for time and overlaps a futex call of one. |
| The notices `sigaction` and `sigprocmask`, `sigtimedwait`, `halted` | At the effect (if the mask stays, at a chosen time once Linux has read the set), before the wait, and as the thread joins the stop. |
| A call on memory that fails, even `brk`, a `shmdt` that leaves pages, a page that Linux refuses, or a `clone` of a process that fails before its thread's earlier stores reach memory | A refusal by `A` may show, unless (a) a grant by `A`, even one that does not fit (`outcome`), gives the same result and pages, (b) it follows `openMapping` and the pick gave no name, or (c) it is in `shmat`, no pages go and the stack does not split. (b) and (c) spare a refusal for a page. One that `A` forbids shows only if `A` gives none in its place with the same result, and not if the call has no effect and its thread, told to end for another cause, never returns nor gets a frame. Among the changes to mappings or locks by other threads' calls on memory, where each growth of the stack counts as one, unless a pick leaves it out, a forbidden one shows only after those of calls that had made their last in Linux, and only before those of calls yet to make their first. |
| Linux grows the main stack for a call after its `changed` or in a repeat, for a buffer in `expectedFaults` after the request, for a probe (`probeReadable`) before its last try, or other than at an access that the model makes | `WorldAction.growStack` as it grows, with the new start and the oldest thread there in the `Run` whose end has not shown. Nothing while `execve` builds it. |
| A call of the vDSO | At most once in each process, as the system call it stands for. It starts as the chip begins to run it, perhaps before older instructions complete. The reply may differ and, after `Notice.vdsoInterrupted`, be older than that notice. |

Acts `growStack` are optional before the first that is needed. One is needed if, given those picked before it and all later ones, no choice makes the claim hold without it. All are optional if the claim would fail even with all shown, were the world to allow them.

### Instructions

Only threads in the model count. An instruction completes when it moves on, with or without a single-step trap. A fault, INT3, INT 3, or a round of an instruction that stops part way, such as a string or gather, completes none, and "before" in case 1 is at its first attempt since the thread last started, completed one or was sent to a handler. SYSCALL completes each time it runs, and IRET in the `Run` when `iret` returns. Repeats of a call that counts as one, and what an elided lock undoes, are left out. Once Linux begins to end the program of a process, by `exit_group`, a signal or `execve`, nothing is said of its later instructions, nor of a SYSCALL in it whose call never has an effect.

### Samples

RDTSC, RDTSCP, RDRAND and RDSEED outside the vDSO show `Event.sample`. One that faults or is undone shows nothing, and events under an elided lock show side by side at the commit. A draw of two or four bytes is the low part of the value, and the rest may be anything. A sample shows where its instruction falls in the `Run`, after the thread last left the kernel and no later than it completes or commits. The chip may take the value at another time.

### Signals and interruptions

| What | How it shows |
|---|---|
| A signal from outside, or pending at the start | An act while Linux posts it, or at the start if that is later, with the thread's number then, or the one that `execve` is about to give it. One for the process names the thread that Linux tries first, which for a POSIX timer may be the one on the processor. Other processes and world code, as for world calls, timers, limits on processor time, descriptors, terminals and kills for want of memory, count as outside, but for the next case and `pagingError`. Most signals of a process to itself, such as `kill` or `tgkill` with its number, are no world calls. |
| A signal that a row raises on its caller (`Raise`) | In the reply. Instead as a signal from outside if a mark to look for signals then cuts the call short, if it is refused room (below), if an effect of the call, a wait or lookup for the reply or a read for it of what it sends follows, or for `kill` and `pidfd_send_signal` once the process has started a thread. |
| A signal from outside that is dropped at once, or merged with a pending one | An act if it cancels a stop or SIGCONT, or merges only because one lacks a `code`. Otherwise optional, but nothing for SIGKILL to the first process of a PID namespace, or if its action is a default kill or stop and either `execve` is removing other threads or the process is dying of a signal in `dumpsCore`. One that Linux does not send shows nothing. |
| A timer's signal | While it (for `ITIMER_REAL`, any SIGALRM for the process) is pending, further ticks that Linux does not send are optional, as the timer queues it, but none of a POSIX timer whose signal Linux would drop. One that Linux does not queue as its thread is ending counts as sent and dropped at once. Another act when Linux queues it again as `SIG_IGN` is replaced. |
| The state of a POSIX timer | `WorldAction.setTimer`: `stale` each time `timer_settime` or `timer_delete` locks the timer, and just after a taking starts it again; `once` or, if it has an interval, `repeats` with any count, each time it sends the signal or a tick shows, just before any act for that; and `repeats` with the count that the thread gets just before a taking other than by `take` starts it again. A start that finds the clock gone counts. All optional if, with those picked, `State.checked` gives what Linux does with each signal taken other than by `take`. |
| A signal that is refused room for its details | `Notice.queueFull` if the process sends it to itself outside a world call. Otherwise only an act with no `code`, or nothing if Linux refuses it. |
| SIGBUS or SIGSEGV at a promised or `emulated` access by user code, at any by the vDSO, at a load from a page that `lingers`, or at a fetch from a readable page | `WorldAction.pagingError`, if swap or a file system fails to give or take the page, a memory error loses it, or the stack cannot grow other than for `RLIMIT_STACK` or a mapping below it. |
| A world call or `execve` that a due signal or stop interrupts before its reply | A request marked `cut`, if the model cuts such calls, unless it ends with a code to start again and no mark to look for signals, or the signal or stop is due no more when the first request for that reply shows. The reply is the result inside the kernel, such as `ERESTARTSYS` (but see Processes). |
| A process is calm | An optional `WorldAction.dropWakes` finds it so while it is not stopping, stopped or ending, and each thread not ended, even one still being made, has no signal due, no mark to look for signals and no mask set by a file system, and is in user code or sleeps in a call, other than `execve`, `rt_sigprocmask` or an exit, that has no result yet and is not `cut`. |
| A signal read from a `signalfd`, dropped by that read, or lost at a fault in the buffer | `WorldAction.take`, which finds the signals as they were just before. `asked` never has SIGKILL or SIGSTOP. |
| A test of the mask for a terminal, or of the signals for a `signalfd` | An optional `take` of signal zero, between request and reply (or `ending`), but not while a file system has changed the mask. For a terminal `asked` is empty. For a `signalfd`, only while the lock on signals is free or held just for the test, which counts as a lookup outside. |
| A disturbance | A chosen number, even none, of `WorldAction.spuriousWake` for threads of the process while the disturbance, or its mask or mark, lasts, even if only inherited by a new thread. A call of a disturbed thread may show `cut` after a wake for it within the call. |
| A thread takes or is marked for a signal hidden from it (`State.hides`) in a process that was not dying, partly through a disturbance, or a mask or mark that world code set unasked other than by sending a signal | `WorldAction.dropPick` may show while the signal is pending, once that cause has begun. |
| A call that asks to start again because of a disturbance, or though no signal or stop is due or has been since its wait (or the call, if it starts a thread or process or a filter refuses it) began or, if later, the first request for its last reply showed in that start | As an earlier start of one call (below), which is interrupted only in its last, or else `WorldAction.spuriousWake` and then, even if it is hidden, as an interrupted call. It asks so only if Linux looks for signals before the return. `MADV_GUARD_INSTALL` that starts again by itself shows `Notice.guardsRestart` instead. |
| A futex call, `execve` or the end of a thread, once a past or present thread in its address space has had, or was lent, a real-time or deadline policy | `WorldAction.wakeOrder` within it, each time it takes waiters from a queue in the model, with those woken, then those moved. Also just before it writes a new owner to the word of a `PiLock` or leaves its queue, with the new or present owner or, if that has ended, the next. Optional until, with those picked, the model would treat a thread otherwise than Linux does. |

The wakes for disturbances, in either line, are optional, all or none, if the disturbances together bring to the waits, repeats and signals of the process only

- what slow scheduling could bring with no such act, in forms and an order that may show without one,
- another taker of a handled signal, unless taken after a call's mask was restored,
- calls that end early with a result for the program and no signal due, and
- repeats that count as one call if no wake shows.

Finitely many starts in a row, each but the last asking for the next as in the table, may count as one call only if

- the reply of the whole fits its row,
- the call sets no mask, finds the same count each time, if the model asks for one, and has, before its last start, changed no input but bytes that are only a time limit, and each repeat that tries to read them finds in memory the arguments, other than bytes that are only futex words, `pinData` buffers or a limit that it wrote, that the first start read,
- the thread never makes `restart_syscall` itself, and filters pass the repeats,
- between the first start and the last, no wake for a disturbance shows for the thread, it takes no signal and does not stop, and the SYSCALL instruction stays in place, and
- until the call returns, only Linux's update touches the caller's `rseq` area, nothing copies it, and it is part of no buffer.

### Processes

| Event | When it shows |
|---|---|
| The reply to `clone` of a process | Once descriptors are copied or shared, with the numbers that the child and, despite Output, its descriptor will get. If the call starts with the caller alone in its address space, the reply waits until Linux takes the child's number if that was freed during the call. Else the reply to such a caller may wait as long, unless another process shares the descriptors. A control group that the request names is looked up before `childVisible`. Any error comes at the end of the call. |
| `forked`, `childVisible` | `forked` after the reply and, if pages are copied after that, while the space is locked for it. Then `childVisible`, when others can signal the child. A signal sent to the group or to all during the call, before `childVisible`, may reach the child, as an act with no `code` that names no thread. |
| The reply to `execve` | An `Executable`, as the call builds it, or would, for the next program, if the call goes on to end other threads or the old program. `fails` says whether this load fails and the process ends with SIGSEGV for it, and `fixedLayout` and `descriptors` are as in L16. |
| `threadExited` | As soon as the thread has let go of its descriptors or, if earlier, all threads of its process have let go of memory. Once a thread has been told to end, the process has begun to end, or all have called `exit` or been ended by a filter, it may come later or not at all. |
| `ending` with a status | As Linux begins to tell threads to end, if `exitObservable` holds by then and the cause is `exit_group`, or a signal in `dumpsCore` other than for a failed load. |
| The reply to a `Request.syscall` cut short because its thread is told to end | Only if it succeeded or raised a signal, and fits its row, if any. If the model cuts such calls, `cut` and then `ending` with no status come first. `wakeOne` always gets a reply. One that finishes by itself shows its reply. |
| `WorldAction.lateEnd` | Optional for any process at any time. Forced, once a signal that kills has come or Linux has begun to end the program, as a thread lets go of memory and before Linux clears its word, if the model would leave the word only for want of this act and leaving out that store and wake, with those left out before, is not harmless, even if that appears later. A thread whose interrupt comes late, as in a virtual machine, may find the store and make one more call. A call under way, the end of another thread or a child of `vfork` may find it too. |
| The reply to `abandon` | After the last effect of the call. |
| The end of a program, with any `finished` or `execDone` | Once all its threads have let go of memory (in `mm_release`, before it wakes a `vfork` parent). The status in `finished` is as below, for its process. Its mappings end here, unless another process is still in its address space, though Linux may hold files and segments longer. The parent is told of the end after it. Descriptors close after it, or stay open in a table that another process still shares, but other processes may fail to find them earlier, and `execve` or a core dump may copy, remove, unlock and flush them earlier. |
| The status | As soon as every program in the model has ended. It has the real exit code, fatal signal (once `execve` has got a program outside the scope, one that kills as it comes, or SIGSEGV if it `fails`) or next program with which the first process left the model. A `wait` that reports that exit gives the same, late or never, but after a `reboot` (U6). SIGCHLD may differ. |

### Mapped files

A **name** stands for one set of cached pages. Shared anonymous memory, with a new name, and System V segments, rounded up to a page, count as regular files that store data. A shared `mmap` of a `/dev/zero` that is open for writing makes such memory, of the size asked for in whole pages, and maps it from the given offset. A file may lose or change its name once the world has let go of all its mappings and no call that got or uses the name is under way. The name may be reused, even for that file, once each thread that gave up such a mapping by `releaseMappings` has returned or shown a request, reply or notice after that reply, or its program has ended.

| What | How it shows |
|---|---|
| The reply to `openMapping` | Its bit is set if the call removes pages and fails, and else may be anything. |
| The replies to `readMapping` | At one moment, what the new mapping shows up to the end of the file or, once pages go for a smaller size that it is about to get, that size. They may give any bytes for pages whose bytes are already out of reach for good, or that are never again used through a mapping, read by an act or part of a buffer. Likewise, if shared, for pages already read for a shared mapping since `State.allFiles` last had no mapping of the file. Neither holds for a page that the process could load through a readable mapping like the new one, with the same bytes, all through the real run, unless in that time a mapping of it that anyone has or could make shows other bytes, private copies aside. |
| The reply to `syncAtExit` | After the other threads of the process have ended, unless the run is about to end. |
| An access to named pages | An act if it changes them or reveals to others what the process stored, even past the end of the file or for a call of the process. No act if it goes through an address of a thread in the model, and either is made by that thread or serves a buffer of its call. A further `fileAccess` that only reads is optional at any time. |
| A new size | During the change, in Linux's order: a smaller one before the pages go, a larger one as soon as it is set and the new bytes, zeros included, are there. One that a larger replaces before then does not show. If two changes interleave their steps (setting sizes, dropping pages, bringing bytes), their sizes show, and bound `readMapping`, as Linux sets them, a larger one after what is cached in its new part by then, if written or read in, else zeros. A call that grows the file in steps makes one change. |
| Other changes | A write: dropping a page with its private copies, or these alone through the file and below its end, losing stores that could not be written back, bytes that Linux changes as it serves a fault or brings in where a new size showed zeros, and bytes other than zero that a new mapping finds past the end, also those written or read into whole pages that are later used through a mapping, read by an act or part of a buffer. |
| A shared futex in a shared mapping | After its request, Linux's read or change of the word is an act all the same, which may follow a `cut`. |
| A look at the mappings of the thread's space, as in `/proc/self/maps` | An optional `WorldAction.findPages` between request and reply of a call of the thread, while no process in its space is ending or in a call that maps, unmaps, protects or discards. |

## Undefined acts

Each of these shows as `WorldAction.unmodelled`. A process is not `Defined` if its world can make one in a reachable state or otherwise breaks `Closed.Modelled`.

- **U1.** The process has a descriptor, inherited, opened, received or shared, of a kind not listed below, even through another file, or a call goes on with a closed one that has become such.
  - A call tries to open such a file, or drops one that was sent to the process, and this is not harmless.
- **U2.** It has a `mem` of its address space open for writing, reaches that space by `process_vm_writev` with a number other than its own, or writes or changes a file in `/proc` or `/sys`, even through another file. This means Linux's file systems for these folders and those below, wherever mounted. It may write `comm`, `uid_map`, `gid_map`, `setgroups`, `timens_offsets`, `coredump_filter`, `clear_refs`, `oom_score_adj`, `loginuid`, `attr/*create`, AppArmor's `.access`, the files of pressure on `cpu`, `io`, `irq` and `memory`, and SELinux's `access`, `create`, `relabel`, `member`, `context` and `user`.
  - It writes or changes the contents or size of a block device or file that holds a mounted file system, serves as swap or backs another device in use.
  - It sets up, changes or removes devices through a socket, and this is not harmless.
- **U3.** It maps a file that is in `/proc` or `/sys`, on `hugetlbfs` (segments included), on a `cramfs` read in place, or not a regular file that stores data. A fixed `mmap` that fails counts too if Linux rounds its size up to huge pages, of whatever size. It may map `/dev/zero` as above, and the `status` of SELinux, which ends where `read` does.
  - A file grows under an executable mapping where Linux has pages mapped past the end.
  - A file system asks to start an `mmap` again.
- **U4.** The loaded file or its interpreter gets other bytes or another size, or loses private copies of a page through the file. The process, or Linux for it, uses bytes other than zero that one has had past its end since the `execve` that loaded it began, or an event depends on them.
- **U5.** A transfer outlasts its call, or a file it has mapped, other than on `tmpfs`, is written with `O_DIRECT`. A direct transfer (U11) for the process reaches, for a mapping, a page that the file has dropped meanwhile.
- **U6.** A timer sends SIGCONT or a signal in `stopSignals`, or gets the number of an older timer whose signal is pending.
  - The process is the first of a PID namespace, and a timer kills it or is queued again as `SIG_DFL` replaces `SIG_IGN`, its next program fails to load, or another process there calls `reboot`.
- **U7.** Linux begins to set a probe (`uprobe`) in its address space or that of a child it is forking.
  - A tracer is attached to it, or a kernel debugger is entered.
  - A process outside its address space changes its private memory other than for a buffer of a call of the process, its registers, the limit on its stack or, unless they share the table, descriptors, or begins to write or read through its mappings other than as `cmdline` or `environ` or by `process_vm_readv`.
  - Linux has in use a breakpoint on a whole processor, precise sampling or processor tracing. A thread in the model has a breakpoint.
  - Something outside its address space splits one of its mappings.
  - Swap gives a page back with other bytes than paging or hibernation last stored.
  - An image of the system is restored, and this is not harmless.
- **U9.** A server, daemon or device (not its driver) makes a call of the process, now or through what it said earlier, act outside its row or reply other than `Linux/` allows.
  - A call that filters pass seems cut short other than by signals, stops and disturbances alone, and this is not harmless.
  - `autofs` takes back a SIGPIPE in a thread of the process.
  - World code changes the mask of a thread unasked, and this is not harmless.
- **U11.** The process copies its pages for a child while another thread uses its address space and Linux holds them, or believes it does, for a direct transfer of data, as with `O_DIRECT`, `process_vm_readv`, `process_vm_writev` or a file system that does not cache, even after that call has returned.
  - The reply gives a child a number that another thread or process in the model had during its `clone`, which began beside another thread in the address space. This may show from the reply on. A thread or child gets a number freed in a program in the model that has begun to end and has not ended at the reply.
  - The owner of a lock in private memory that inherits priorities ends, and its number is given again, after Linux read the word for a wait or try and before it looks the number up.
  - `execve` fails to copy a table of descriptors that the process shares.
- **U12.** A thread is told to end, even again, before or while Linux handles a page fault or looks up a futex for it, outside a world call, after a reply in one or in the vDSO, and this loses a store or wake that was for shared memory or that another thread misses, if only as stack that did not grow, or brings a signal that is not harmless.
  - An `munmap` locks the address space after its program began to end, `endBeforeUnmapping` counts it as not made, yet it shows in an event, outside the process or in its next program.
  - Linux drops a signal because a process of several threads began to end without `exitObservable`, and this is not harmless.
  - A signal or a stop races with a thread's way to user code, and this is not harmless.
  - For a thread that ends or calls `execve`, what Linux reads or writes for its robust list lies in a page that counts as free, other than one that the stack then gains (`gainedPage`), is not promised, or overlaps `pinnedForWrite`, and this is not harmless.
  - In a program that has begun to end, Linux works on a lock in private memory that inherits priorities, and this is not harmless.
- **U13.** Linux or a device visibly misses or overtakes an effect of a world call or `sigaction` that has returned, before its stores reach memory (MFENCE waits for them).
  - A device visibly overtakes a store that a call waits for in the model.
  - `arch_prctl` misses what Linux changed for a thread that has returned, before its stores reach memory, or visibly falls between the new mask and the new stack of a handler that starts or returns.
  - A call that `Locking.drains`, and that is interrupted, never returns or whose program has begun to end, has an effect before its thread's earlier stores reach memory, and this is not harmless.
  - A call that changes a mask, raises a signal or has a bad buffer returns before its stores to buffers reach memory, and this is not harmless.
  - A page is discarded while Linux copies it from a file that has since changed, in a call or at the end of a thread.
  - An instruction reaches a page given up by `MADV_FREE`, and it shows that it did not stop there, that paging changed the page meanwhile, or that it repeated or reordered its own accesses.
  - An access through a mapping that `MADV_DONTNEED` is discarding reaches a page that the file has dropped meanwhile.
  - A load visibly overtakes the read of a counter in an older call of the vDSO.
  - `futexLockPi` fails with EDEADLK though the word does not name the caller.

The kinds for U1:

- pipes, sockets of `socketFamilies` with no ring of packets and not under repair, timers, descriptors of processes (not of threads), signal, event, message and `inotify` queues, Landlock rule sets and contexts of file systems, of the sorts that `clone` and rows create,
- folders, files that store data, regular files that a server makes up, named pipes, terminals, block devices, namespaces, paths opened with `O_PATH`,
- `/dev/null`, `zero`, `full`, `random`, `urandom` and `kmsg`,
- files in `/proc` and `/sys` outside `debugfs` and `tracefs`.

## Assumptions

Of the assumptions in `../../x86/docs/CLAIM.md`, those in L19 and A1 to A5, A7 to A15, A18 to A23, A25, A28, A31, A35, A40 and A43 hold here too, for each attempt at an instruction, but for harmless breaks. So does what `GUESTS.md` there assumes of chips. The parts of A19 and A22 marked † do not. A suspend is allowed despite A31, and shows as a freeze. L13 to L16 and L20 are assumed of each program in the model.

- **L1. Chip.** While a processor runs code of the process, the host's `cfg` and all that A25 says of the start are true of it, the bits in `fixedMsr` hold those values, and the pages of the process are write-back.
  - The running kernel booted on this model of chip, CPUID showed the same vendor, family and model, and what `featureLeaves` listed once microcode was loaded is still in `CpuModel.features`.
  - No process has written an MSR in `Regs` through `/dev/cpu`.
- **L3. Chip.** A `Defined` process cannot tell, even in its registers, that, on AMD, a load may run before the page walk of an older access. So before it reuses a frame that a processor could read, Linux interrupts or flushes that processor, or waits for its thread.
- **L4. Chip.** An instruction that checks a page for writing marks it as written.
- **L5. Chip.** Code fetched early through one mapping of a file, or of the page of zeros, is not run through another, unless both are shared. Executable mappings of these frames in Linux itself are harmless.
- **L6. Chip.** Once Linux has finished unmapping a page, or making it non-executable or read-only, for a call or for paging, no thread runs code that was fetched through that mapping before, as far as it can tell.
  - In three cases this is assumed, though not promised or tested: INVLPGB (Zen 3 on; `invlpgbKeepsCode`), flushes by a hypervisor, and a call that removes write but changes no entry, so that Linux flushes nothing.
  - Elsewhere it is a duty where case 1 speaks. `membarrier` does not depend on it.
  - Stores through a translation that INVLPGB names, cached or not, have reached memory when TLBSYNC ends, which AMD's manual promises only for write-combining stores (`invlpgbPassesTarget`).
- **L7. Chip.** A thread that resumes on another processor runs only code it could have run on the one it left, even by SYSRET after that processor was idle or ran another thread in the same address space.
- **L8. Hypervisor.** It is outside the model (`UserMode.notGuest`), and hides its scheduling and paging as Linux must. Apart from that, it is harmless but for features that it disables or emulates.
  - Services that Linux asks of it act as documented, and an exit to it keeps a pending trap.
  - What it emulates acts as on the chip as far as user code can tell, after paging it restarts an instruction as Linux does, and a virtual processor that moves meets no old code.
  - The virtual machine has no key of its own (SEV, TDX), is not stopped for good or copied, and moves, since the running kernel began to boot, only between machines and cores that the same `UserConfig` describes.
- **L9. Kernel.** Code of the process runs under `UserMode`, so FRED is off. The strict mode of seccomp may also set CR4.TSD. The kernel runs at level 0. With `linuxGdt`, descriptors 5 and 6 of its GDT are those of Linux 6.18 for user data and 64-bit user code, marked accessed and mapped.
- **L10. Chip.** Saving and restoring the registers of a thread keeps those that `clobber` keeps. The manuals allow exceptions, and the claim ends where one occurs.
- **L11. Kernel.** `Host.vdsoFile` is the vDSO as mapped, or none if none is mapped. It is Linux's code for the calls that `Linux/Vdso` lists, uses or reserves at most `Settings.vdsoStack` bytes of stack, has at most `vvar` pages of data, makes its call on a clock with the caller's RDI if that is at most `CLOCK_AUX_LAST`, and keeps the caller's values as `interruptVdso` finds them before each instruction (`keepCalleeSaved`). `Vdso.entries` may leave functions out.
- **L12. Kernel.** It has restartable sequences, with debug checks off, and POSIX timers. It is built with support for the vendor of the chip and without `COMPAT_BRK` or `CONTEXT_TRACKING_USER_FORCE`.
  - It booted without `setcpuid` or `clearcpuid`, and its fault injection has failed nothing since.
  - `Host.settings` is true of it throughout. `lowestPage` also covers `LSM_MMAP_MIN_ADDR`, and Linux may refuse to start a file below it. The size of stacks for handlers is not checked strictly.
- **L13. Launch.** If the process is the first of a PID namespace, default actions still spare it. If it is the first of the system, they go on doing so, and it does not end.
  - It does not start marked as stopped. The first program does not start dying, unless of a signal that is due and not ignored. Events of U7 or U9 before then, in any process, are harmless.
  - At the start the stack is within its limit and, unless `vm.legacy_va_layout` or `ADDR_COMPAT_LAYOUT` is set, `mmap_base` is no higher than `guard` pages below the lowest page that the limit lets it reach, or the room for the stack is capped (`highestBase`).
  - The personality lacks `STICKY_TIMEOUTS`.
  - No child in the model is born in another PID namespace that the first program inherited for its children.
  - Merging of pages and flushing of the first-level cache are not inherited.
  - Nothing is ever mapped below 4096 (`vm.mmap_min_addr`).
- **L14. Launch.** `Launch.seccomp` gives what seccomp does with calls that it does not pass, and the errors of calls and commands that the kernel was built without and fails before it uses memory. Only calls that the process or its vDSO makes count, with repeats and the `restart_syscall` that Linux makes for them.
  - It may give the one error of a call that `Linux/` lacks and that always fails before it uses memory, takes a number for a descriptor or has an effect. It need not give those that `featureMissing` allows, nor an `errno` that `isRefusal` can accept, for a call with a row that sets no mask, if refusing it is harmless with that as its reply. `Launch.refusals` may be any list, but an error in it does not count as recorded in the launch. `lowestFds` and `keepsIds` may be false and `fdLimit` absent, so any launch has a description that is `Launch.loose`.
  - Answers count as in `SeccompAction.decode`, though TRACE may count as ENOSYS. One that depends on the address of the call is `other`.
- **L15. Launch.** A security module or BPF program, other than a seccomp filter, changes no memory, mapping or register of the process outside its calls or in the `execve` that starts it.
  - It keeps world calls within their rows, changes no new descriptor that they show, and makes no call reply other than `Linux/` allows.
  - It may deny capabilities and fail `execve`, `shmat`, `clone` (errors below 512), and `mmap`, `mprotect` and a move by `mremap` (all EPERM or EACCES).
  - `Launch.seccomp` has `other` for the calls in which it does more, such as skip the call or reset signals for a program in the scope.
- **L16. Launch.** The file is the one that Linux loads, after scripts and `binfmt_misc`, as a 64-bit file whose header it read whole. Neither it nor `Launch.interpreter`, if used, is on `hugetlbfs` or such a `cramfs` (U3). During `execve` they and `vm.legacy_va_layout` did not change, nor a string from the call's first read of it through its last, and no event of U4, U7 or U9 happened. `Launch.path` is the name that Linux first made of the path passed (`execPath`).
  - `Launch.fixedLayout` is set only if `vm.legacy_va_layout` is 0, the new program lacks `ADDR_COMPAT_LAYOUT`, and `kernel.randomize_va_space` was 0 throughout `execve` or the new program still has `ADDR_NO_RANDOMIZE`.
  - `Launch.descriptors` are those open at the start, and any `Launch.fdLimit` is the soft limit then.
- **L17. Resources.** Small allocations inside Linux fail only harmlessly or, with nothing else changed, as an error, refusal or act that Ends leaves to the world or `A`. Limits in `/proc/sys/vm` are not lowered during a call on memory.
- **L18. Resources.** A page that Linux touches for the process, unless that `mustFault` or is `pastEof`, can be brought in and, if promised or given up by `MADV_FREE`, written, or else the process is killed from outside. So no cause of `pagingError` applies to that page. Touching it only to populate a mapping, as for `mlock`, does not count, unless that gives EHWPOISON. Nor does a harmless failure of an access that is not promised, nor a failure at the mapped bytes, other than control data, that `read`, `write`, `recv`, `send` and their kin are to transfer, unless the reply leaves its row, nor Linux's refusal to grow the stack for a probe (`probeReadable`), a wake (`lookUpLate`) or a direct transfer (U11). A page that is `pastEof` when the process reaches it, even in a call, has not been lost to an error of swap or memory. A control group refuses a process pages only harmlessly until it kills it.
- **L19. Chip.** A34 and A44 to A49 of `../../x86/docs/CLAIM.md` hold, as above. No program can ensure all of them.
- **L20. Program.** It does not patch code to INT3, INT 3 or a 64-bit IRET where another thread may still run, from old bytes or from old and new, another instruction that reads a gate or descriptor, such as another of them or one with a prefix. The program runs no byte of a lock that inherits priorities.
  - It makes no non-temporal store that may reach memory while its bytes are executable, through any mapping, for another thread in the model that runs them then or later, unless that thread runs them only after a `barrier` with `syncCore` in its space that the writer made later or that began once the store had landed (SDM 3A §14.3.1, APM 2 §7.5.2).
  - Code that signals stop in one thread goes on in reverse order and, once the program has begun to end, only as Linux returns to it, unless that is harmless.
  - It makes no masked access with an address-size prefix, unless that is harmless, and uses no ENTER with nesting. No instruction stores over its own bytes.
  - It runs no instruction that a hypervisor disables but the chip refuses first, such as VMRUN.
  - In the strict mode of seccomp it runs no instruction that CR4.TSD forbids, such as RDTSC.
  - A thread whose store, flush or check for writing gets its right from another's call or fault cannot tell that a later load ran before that.
  - It does not itself call `restart_syscall`, which its manual page keeps for the kernel.
  - No two threads use one state of `getrandom` at the same time.
- **L21. Platform.** These are harmless, even from before the start:
  - what devices, firmware and debuggers do unasked by Linux,
  - what foreign modules do, and raw access, as by `iopl` or `/dev/mem`, by processes that are no part of the system,
  - settings that turn off what Linux needs,
  - false reports to Linux about the machine. An option to leave something unused is none, and a page reported as failed counts as a memory error instead.

A `Defined` program can itself end the claim or break a premise of fairness, as by running out of memory or time, or by calls that a world `describes` but does not follow.

## Fairness

In short, it is assumed that no thread starves or hangs in the kernel outside its own waits, and that no signal is left to others, and no owed step put off, forever; the claim is that threads wait and wake as in the model. These are the premises:

- The machine is `Fair` (`../../x86`), its devices answer, and its interrupts leave time for instructions and reach code that blocks them only briefly. Stores reach memory, non-temporal ones too.
- Nothing panics, halts or replaces Linux, or stops for good a processor in use.
- Following the run needs none of these without end, which `KernelChoice.retries` rules out: `orRetry`, `interruptVdso`, restarts of `MADV_GUARD_INSTALL` or ends of `sigtimedwait` for no reason that shows, at every `boundedChance` in a row on one count of one thread, with no handler in that thread between; rounds at futex queues, stops and pending signals within one entry to the kernel. Otherwise only finite parts are followed.
- In each choice and `Run` that follow the whole run, no step that `Run.Fair` asks for is **held up**, that is, never comes again because
  - what must be harmless or must not show, even by a U line, prevents it, or its thread stays frozen,
  - a reply or step that the world owes (`willReply`, `willMove`) does not come in the real run,
  - whenever the lock on signals is free, pending signals are due for or awaited by its thread, which is not stopped, but left to others that Linux once marked,
  - again and again its thread leaves signals to others just after taking one (`leavesAfterTaking`),
  - a wake of its thread begins and never ends, or
  - its thread **stalls**: from some time on and for good it neither completes instructions outside the vDSO nor sleeps, off its processor, in an own wait. Once dead or a zombie, it stalls only if a live thread of its process stays frozen or stalls.

**Own waits** are a stop, the wait in `vfork`, and each sleep that a mark for signals would end, in a call that has not begun to return (`execve`: before its reply), other than for paging, for a file system to answer, or for a `PiLock` that an owner has yet to take.

## Matching

A system may **list** further assumptions, which clients must then make too. Its **duties** are these:

- Until the claim ends, each grant, place and error that it chooses is an answer of `A`, and what its own code does on the world's side, such as a reply or kill, is a step of the world.
- It keeps L9, L11 and L12, and what L3 and L6 say of Linux.
- Unasked, its own code ends the claim or breaks a premise only where Linux 6.18 would by design, or by what it lists. Unless it is Linux 6.18, case 3 holds even if steps are held up, other than by what others owe or what it lists.
- It keeps other processes out of private memory, but for readers that it permits, keeps the order of futex wakes and of pending signals, and hides scheduling and paging. So, as far as threads can tell, promised pages keep their latest bytes, and a thread's stores reach memory before it moves or ends, before its processor runs another thread, and where `Linux/` asks `drain` or `flushCode`.

## Linux itself

The model, in every scope, was read from the stable releases 6.18.63 to 6.18.66, the later where they differ. It promises more than the manual pages do. Linux 6.18 lists nothing, so it fails to match on a chip that lacks what Linux needs. It matches no `demandPaged` allocator.

A bug in a release is a failure to match. Where 6.18.66, built and booted as L9, L11 and L12 ask, makes the claim false for `Allocator.any` by design, even by breaking a duty, the model has a bug, unless a chip lacks what 6.18.66 needs. A few such bugs are known or suspected, in rare cases such as races of a call with a disturbance or with older stores, or of changes to the size of a mapped file. The claim is also false, for a few programs and in rare runs, where a thing that counts as harmless, as not showing or as within its row can be followed only in another order, state or outcome than the real one, so that later no `Run`, or none that case 3 asks for, follows. For example, `munlockall` fails unseen for want of memory, another thread's discard then fails, and a wait that the `Run` must end sleeps for good. For other systems, gaps are known where a `demandPaged` allocator refuses a page, and where a signal stays due for a thread that stalls or leaves it to others. For allocators that forbid a refusal or grant which Linux makes, more are likely. Other releases differ, as in loading (before 6.15), timers, commands, calls on memory, signals and how threads end. gVisor does not match.

We tested loading, single calls, mapped files, threads and processes against builds of 6.18.63 and 6.18.66, often on an emulated processor. A round compares at least 50,000 calls and 90 to 350 cases of each other kind. It skips what is not `Defined` or too large to search, which is about half of the programs with threads. In larger runs the model refused some traces. We mended the model for a few, and put most of the rest down to an assumption or a cause outside the model, such as the emulator or the test, many by class. A few have no known cause.
