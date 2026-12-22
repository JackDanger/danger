# What is not covered

The main cases: a program that meets none of them may still be left out. `loadable` and `Modelled` decide. See also U1–U13 in `CLAIM.md`. No C library's start-up is claimed to be `Defined`.

An access is *promised* if `State.space` grants it, and *sure to fault* if `mustFault` holds. A *free* page is unmapped in the model. To *pass on* memory is to give it to a call. To *discard*, *wipe* or *guard* pages is `madvise`, as is *freeing* where listed with these, and to *protect* them is `mprotect`. *Unreached* stack is free pages to which the main stack may grow (`mayGrowTo`). Lines that ask for promised memory spare touching it, and copies by Linux where room is sure (The main stack). *Beside* means at the same time as.

## Files that are not `loadable`

- 32-bit programs.
- Files that do not fit in every layout (`fitsWith`): fixed ones past about 106 TiB, movable ones that pass about 5 TiB with their alignment and interpreter. Fixed files in page zero. Files whose first segment has no bytes of the file. An empty segment above the rest, in a fixed file or a program with an interpreter. Movable files, other than programs with an interpreter, whose first segment is not the lowest or, in a program with no alignment past a page, starts inside a page. An entry point past the last segment.
- Files whose interpreter is itself on this list, or is fixed and may meet them, gaps included, or the stack (`sparedBy`). Fixed files that reach from the addresses of a movable interpreter to about 5 TiB, unless it starts at zero (`leavesRoom`).
- A stack limit that, in whole pages, does not exceed what may lie above the first stack pointer (`Launch.aboveRsp`).

The claim also needs `Host.Valid`: valid settings (such as a gap below the stack), a `UserConfig.Valid` setup (such as processors with the same `featureLeaves`), no AMD family 15h, a vDSO whose symbols name its entries (`Vdso.valid`), and RDTSC on if `Vdso.entries` has clocks.

## Programs that are not `Defined`

### Code

- What is stuck in user code (`../../x86/docs/COVERAGE.md`), such as a transaction that starts.
- INT3 or INT 3 with a prefix, or written by another thread as it traps.
- Reading, writing or passing on a segment that is only executable, giving it `PROT_EXEC` again, and INT3, IRET or a protection fault there.
- Any other INT n, INT1, CLI, STI, ports, MWAIT, a SYSENTER that does not fault, entering an enclave, withdrawing rights to key 0 in PKRU, and a misaligned locked access where Linux watches for it.
- Reading segment descriptors, even by loading a selector, but for the IRET of `iret` in `Linux/Kernel` under `UserConfig.linuxGdt` (.NET after exceptions).
- A call while single-stepping.
- SMSW, SGDT, XGETBV, XEND and their kin, where they raise a protection fault.
- Running code that changed while it was executable, with no `membarrier` (SYNC_CORE), `mprotect` that leaves no mapping of it executable (or removes write from its private page), serializing instruction of the same thread, or start of that thread or program in between. A return from a handler does not count. Lighter rules, as for a thread's own stores, are in `../../x86/docs/CLAIM.md` (A21) and `CLAIM.md` (L20).

### Calls

Calls, commands and arguments that `Linux/` neither carries out nor fails, unless a seccomp filter turns them down. Of the 366 calls that Linux 6.18 implements, 46 have no entry at all. Examples, missing in whole or part:

- `ptrace`, `io_setup`, `io_uring`, `perf_event_open`, `bpf`, `userfaultfd`, `vmsplice`, `futex_wait`, `futex_wake`, `futex_requeue`, and `process_vm_writev` to a thread or another process in the model,
- most of `ioctl`, commands of `fcntl` from 1039 up, some of `prctl` and `arch_prctl`, most personalities, names from `PROCMAP_QUERY`, binary options of `mount`,
- getting a socket outside `socketFamilies`, options outside `socketOptions` (but for `SO_PEERPIDFD` and setting `SO_ATTACH_FILTER`), `recvmmsg` with `MSG_OOB`, receiving with `MSG_SOCK_DEVMEM`, sending with `MSG_ZEROCOPY` or `MSG_PROBE`,
- shadow stacks, a `pkey_alloc` that succeeds, `pkey_mprotect`, merging of pages, using the expedited global `membarrier` or listing its registrations,
- `PROT_EXEC` alone, other `PROT` bits in `mmap`, `MAP_GROWSDOWN`, `MAP_DROPPABLE` with `MAP_LOCKED`, `MFD_HUGETLB`, `SHM_HUGETLB`, a `MAP_HUGETLB` that succeeds or, with `MAP_FIXED`, is not in whole pages of 2 MiB, `mremap` flags without `MREMAP_MAYMOVE`,
- most of `PR_SET_MM`, `AT_EXECVE_CHECK`, and `clone3` with chosen numbers, a time namespace or a control group for a thread,
- numbers from 470 up that are below `Settings.calls`, and the 548 from `X32_SYSCALL_BIT` up (or `Settings.calls`, if more), which may name x32 calls. `Launch.seccomp` can give ENOSYS for those that the kernel lacks (L14). Other numbers of no call give ENOSYS (`unassigned`).

### Arguments

- A bad pointer, unless each page of the buffer is promised or sure to fault, and stays so meanwhile. Covered all the same: a probe by `rt_sigprocmask` with a bad `how`, a private futex wake, and what Futexes below exempts.
  - If the bad buffer goes to the world, it must be a `Param.buffer` whose first byte faults, even for reading if it is `inout`. Only its first 2 GiB count. The path of `execve` must fault at once too.
  - Even so, most bad pointers are not `Defined` for words that `clone` and `clone3` fill, `rseq`, `mincore`, locks that inherit priorities, what `futex_waitv` waits on, `mbind`, the vectors of `execve`, details for `pidfd_send_signal`, `PROCMAP_QUERY`, options of `mount`, filters, what pairs (`iovec`) name, received addresses, options and their lengths, signal masks for waits on descriptors, and headers or sizes that the model unpacks.
- A read-only `inout` argument, such as the time limit of `recvmmsg`. Covered: that of `select`, `pselect6` or `ppoll`, if all of it is promised for reading and a store to each of its pages is sure to fault until the call returns (`withTimeLeft`).
- A count, read as unsigned, that runs past promised memory. Covered: `select` over 1024, which is cut to the table of descriptors.
- Pairs, a header, an address length or a time limit that overlap what is read or received. Receiving with the header, length or limit in a shared mapping.
- An address past the end of user memory (47 bits, or 56 with five-level paging), or a range that reaches it, in many calls, such as `arch_prctl`.
- Entering a restartable sequence (setting `rseq_cs`), or leaving `rseq_cs` set after one. An `rseq` area that serves two threads, has flags set or cannot be written, or one of over 32 bytes that the program changes.

### Pinned buffers

- Unmapping, moving, replacing or, unless it follows a file or is `alwaysReadOnly`, discarding memory that Linux has pinned, as for a call, or withdrawing the right it needs.
- Writing it, but for the data of `write`, `send` and most of their kin, the list of `poll` and most of what a world call outside the vDSO only fills, if it could never be run (`pinData`). These need a world that describes `changed`. The time of a futex wait (but see Signals) or `sigtimedwait` and aligned pointers for `execve` that still name strings may change too. A locked instruction that changes nothing in an input is not a write.
- Running memory that a call may be filling, updating it by a locked instruction that may change a value (`lock or` of zero cannot), or passing it on. Covered: passing it on as data to send or, if it is filled under `pinData`, a list to poll, and two calls that both fill it under `pinData`.
- Passing a call bytes, other than the word of a futex, that the world or another process can cut off or, unless they are such data, write meanwhile.

This holds even where Linux copes. Among threads it is met by `unsetenv`, or a `setenv` that frees, beside `posix_spawn`, one variable for all callers of `time`, and unmapping what was sent, or reusing its `iovec` or `msghdr`, before the call has returned or gone on to a later message.

### Pages

- An access that is neither promised nor sure to fault, as while another thread changes the page, maps over it or, unless it follows a file, discards it (but for a load from anonymous memory). Where zeros are mapped over a range that `staysData`, that leaves only a store to the old page, or passing it on.
- Touching or passing on a free page while another thread may map or unmap it.
- Mapping or discarding a file or shared memory, or `shmdt`, while another thread changes the same pages.
- Touching a page on which guarding stopped midway, until it is guarded, unmapped or mapped anew.
- Some uses of pages that a failed call may have left half changed, until they are mapped anew.
- Uses of a page given up by `MADV_FREE` that `Linux/Mm/Freed` does not serve, such as running it, any use while it is executable, and most ways of passing it on. A call that fills part of it pins all of it.
- A fixed mapping (not `MAP_FIXED_NOREPLACE`) where the vDSO or the stack may be, on pages that the program has not mapped, as PHP and some sanitizers make. With a vast stack limit or none, the vDSO may lie as low as 5 TiB (`ProcessImage.foundAt`), less what the files take.
- Mapping, locking or `mbind` in page zero. `mseal` of a System V segment.
- Unless the first page of the source is `surelyUnmapped` or sealed, `mremap` to an address that is not aligned, or of a range with a hole (but for growing with no flags or shrinking a mapped file).

### Advice

Removing guards counts as guarding, `set_mempolicy_home_node` as `mbind`.

- `mbind` over a hole, or discarding, freeing or guarding over one that is not `surelyFree`.
- Guarding or `mbind` on mapped files and shared memory.
- Using a page loaded from a file once it was discarded, unless it was `alwaysReadOnly`.
- `MADV_REMOVE` from a hole or past one shared mapping. `MADV_MERGEABLE`, `MADV_HWPOISON` and `MADV_SOFT_OFFLINE`, unless of no bytes.
- On pages that were loaded, are main stack or droppable, or are sealed and show no file:
  - `mremap` (but for growing with no flags, or from a sealed page), and using what such growth gains,
  - discarding, `MADV_REMOVE`, freeing, guarding, wiping and `mbind`, except on pages of `Vm.bss` that are not sealed. Covered: discarding what was loaded from a file, and discarding, freeing or guarding a range of unsealed stack.

### The main stack

It starts at `MainStack.low`, 128 KiB below the lowest page of the arguments and up to `Settings.extraStack` pages more, or at the first stack pointer if that is lower (less if the limit is small). Touching unreached stack grows it, and passing it on may. Room to grow is sure (`mustGrowTo`) unless the page is past the limit counted from the top, as it may be after a call that may split the stack, below `lowestPage`, below a `maybeMapped` range, or within `Settings.guard` pages above one or above a mapping whose rights are not known. A mapping that lands or grows below it, as after a large `realloc` with no vDSO between, takes room away.

- Touching, passing on or remapping a hole in it.
- Touching unreached stack once the lowest page was unmapped, replaced or not inherited, unless the next page left is one that the stack gained and kept, with no hole on the way (`liftStack`). No room is sure then.
- Using pages gained while the rights of the lowest page were in doubt, as when another thread protects it or maps over it, until they are protected.
- Passing on unreached stack, other than to a probe by `rt_sigprocmask`, or placing a frame or the stack of the vDSO there, unless that is sure to fault, or the room stays sure, and the lowest page is not removed, while Linux holds it. A frame or buffer that Linux fails for lack of memory, or for another limit, ends the claim (L18).
- Giving it a different soft limit, other than from the only thread in its address space. Setting stack limits by the number of another thread or process.

### Mapped files

A mapping is what one call made, or a run of its pages that were discarded and read again. A shared one is writable once any of its pages is, and keeps all its pages until the last is unmapped. A private one counts as ever writable once a writable shared one covers any of its pages. Shared ones, and private ones that were never writable, *follow* the file.

- Storing to, running or passing on a page wholly past the end of the file, or loading while a call protects it. Other loads fault or get any value.
- Using a page of a private mapping, even a written copy, until it is discarded with no writer mapped:
  - once a process in the model has had that page in a writable shared mapping beside it,
  - if the mapping was ever writable, once anyone has written to that page of the file or grown the file over it.
- Growing other than whole mappings, or moving one to a fixed place or with `MREMAP_DONTUNMAP`. Some forms of `mremap` from size zero.
- `shmdt` at the start of a mapped file, but for a segment that is still whole and that only `shmat` maps.

### Signals

- Editing the selectors in the frame of a handler, the pointer to its XSAVE area, or more of that area than the x87 and SSE registers. Making a frame by hand.
- Saving tile data for a handler (`hasTiles`).
- `sigqueue` with a code outside `queueCodes` and `isOwnCode`, and `pidfd_send_signal` with one outside `queueCodes` or a negative descriptor, as `PIDFD_SELF`.
- Calls of `restart_syscall` by the program. Freeing or changing the time of a wait that may restart, as after a stop or a signal that it does not handle.

### Threads and processes

- Starting a thread with no stack or outside `isThreadClone`. Giving it its own descriptors, even after the others were joined.
- Ending a thread, even by `execve`, whose word to clear is misaligned, or neither promised nor sure to fault, if its address space has another thread or a shared mapping.
- Children that share handlers. `CLONE_VM` or `CLONE_VFORK` without the other. A child in the model, which every child of `vfork` is, with `CLONE_NEWPID` or once any thread, even before `execve`, has unshared or joined a PID namespace, even its own.
- A thread or `vfork` in a child of `vfork`. Flags of `clone` that store the number of such a child.
- Storing for the parent the number or descriptor of a child process in unreached stack.
- An `execve` that starts a program in the scope that is not `loadable`.

### Futexes

- `FUTEX_WAIT_REQUEUE_PI` and `FUTEX_CMP_REQUEUE_PI`. For a lock that inherits priorities, but for a world call or an unlock that gives EPERM:
  - a call with a private key in a shared mapping, in private memory that is freed or not writable, in unreached stack, or beside plain waits or moves,
  - a wait or try that closes a circle in private memory, and an unlock while the word changes or another thread is the owner,
  - unless the process is ending, a wait or try that `joinLock` refuses.
- Using a shared one, as libstdc++ does for latches, semaphores and futures, in freed, unreadable or read-only private memory, or in unreached stack. A wake with no waiter is covered, as is a wait by `futex` on a word that is sure to fault, or read-only and `anonymousAt`.
- `FUTEX_WAKE_OP` on a word in such memory, with a private key in a shared mapping, or across shared and private mappings, but for a private one that keeps every value and finds no waiter. Any other call on two words, with shared keys, across shared and private mappings.
- Unmapping, protecting, discarding or cutting off a futex word before its waiters are woken or, in a shared mapping, before a call on it other than `FUTEX_WAKE` or `FUTEX_WAKE_BITSET` has returned.
- `futex_waitv` with `FUTEX2_NUMA` or `FUTEX2_MPOL`, or with shared keys in shared mappings mixed with other keys.
- Ending a thread, even by `execve`, whose list of robust locks is misaligned or names mapped memory that is pinned or neither promised nor sure to fault.
- Mapping shared memory where a joined thread had its stack, unless the world describes `futex`, for the late wake.

### Seccomp filters

- Adding one with a listener. Adding one with `SECCOMP_FILTER_FLAG_TSYNC` while a child in the model is being forked, or beside another addition.
- A call for which a filter reads the instruction pointer, divides by zero, or gives TRACE, USER_NOTIF or an unknown action. A call that `Launch.seccomp` answers with `other`.
- A function of the vDSO, other than `time` and `getcpu`, whose call a filter refuses, even only for other arguments. For `clock_gettime` and `clock_getres` with RDI below 24, only calls on that clock count.

### The vDSO

- Using the `vsyscall` page. Changing the mapping of the vDSO (but for locking, hints other than for `fork` and growing it with no flags), writing it, reading its data pages, or entering it outside `Vdso.entries`. It may adjoin a block that `mmap` places.
- Calling it with a bad pointer, a return address past the end of user memory, with AC, DF or TF set, without `Settings.vdsoStack` bytes of stack (but for a lower page that is sure to fault), or with a stack or `rseq` area that is shared or overlaps the other or a buffer.
- Calling it with freed pages under both that stack and a buffer, under a buffer longer than `MAX_RW_COUNT` or of `describeSeed`, or under the stack of a call for time and zone.
- Resuming a function that a signal stopped: twice, after changing its registers (but for RF), stack or buffers, in another time namespace, or in a child forked once one was unshared or joined.
- Giving `getrandom` state that is not within one writable `MAP_DROPPABLE` page, overlaps other state or serves two threads at once. Touching a droppable page, or passing it on to a call.

## Covered, with weak promises

The list is not complete: where it is silent, `Linux/` decides. No choice left to Linux or the allocator (`KernelChoice`, most "may" below) is fair: but for `boundedChance`, each may fall the same way every time. So a program that retries or waits until Linux gives its usual answer need not end. A process that a signal kills can be `Defined`.

### Calls

- What a call stores to its buffers may reach memory after it returns, in any pieces and order, with junk first. A call with a bad buffer may leave junk in its outputs.
- Loads of a byte that a call may be filling get any value, even after a store, as when the buffer is in the frame of a function that has returned. A byte that others write meanwhile may keep their value, even if they write before they send the data, and the caller may first find the value from before both. So GCC's `omp_get_num_procs` may give any number among threads. `changed` may also show when only output was written, and for any request of the call, such as `abandon`.
- After `forgetFds`, or without `Launch.lowestFds`, a new descriptor need only be unused, also in later children and programs. Else it may pass over numbers used during its call, and as many free ones as overlapping calls may hold. A world without that act covers no source of numbers that the rows miss, nor `prlimit64` by another thread's or process's number.
- Numbers not closed since are in doubt, to be passed over or given, after `unshare` or control data that `receivedFds` does not read, and in a child forked beside `pipe`, `dup2` or `recvmsg`. So is a number whose `close_range` failed, or that came, went or was replaced during a close, fork or such a call.
- Flags, offsets of `memfd_create`, `eventfd` counts and `epoll` lists are followed only with `lowestFds`, for files that the process made, until it forks, calls `execve`, sends them or hands them on, sends an `epoll` list or adds one to a list that is not followed, gets numbers unseen, calls `pidfd_getfd` or races on a number. Overlapping calls lose the value. Flags of a file opened by name are learnt from `fcntl`, and a count written among threads is unknown. An `epoll` entry goes with its file only if a lone thread calls `close` on a number that was never copied nor put on a list that is not followed, and not for files opened by name.
- After `clone` of a process with `CLONE_FILES`, any number may come until `unshare` or `execve`. Among threads, that of `CLONE_PIDFD` may be any.
- `fdLimit` is lost for good at `forgetFds`, or once a call tries to set it beside other threads or without `lowestFds`. It does not bound `dup2`.
- Kind and access are unknown for descriptors that are inherited, received or in doubt, and a call knows nothing of a number that another thread closes, replaces or marks meanwhile. Only the rows that say so test them. A file opened by name may give any error, also `EBADF` from `close`. Closed descriptors are up to the world where a row has no `descriptor`, as in `mmap`, `select` and batches of messages, and in `poll` beside other threads. So is what `execve` closes, beyond what a lone thread has marked, and its reply must name what is open once the other threads have ended.
- Users and groups (`Linux/Attr`) are followed only with `Launch.keepsIds`, once a call or `Launch.auxv` has set or shown them. Of supplementary groups only the number counts. Capabilities, `umask`, process groups, sessions, settings of `prctl`, the working and root directories, keys and namespaces are up to the world.
- Whether a call that fails leaves alone an argument that it both reads and writes is up to the world, unless `External/Replies` says. `FS_IOC_GETVERSION` needs and may write 8 bytes, though most file systems write 4, and `capget` 24.
- What `mincore` finds, the masks of `ARCH_GET_XCOMP_*` without XSAVE and, up to its limits, the count of `FUTEX_CMP_REQUEUE` may be anything.
- `FUTEX_WAKE_OP` is not one step: it may wake at one word and miss an older waiter at the other. Waiters moved to another word may stand anywhere among those there. Under real-time policies the order of wakes is up to the world, which hears no private wait.
- A shared futex wake at a word whose writing is not promised may fail or, in some pages, report another count.
- A waiter for a lock that inherits priorities may lose its place and, after a `wakeOrder`, start its call again. `FUTEX_TRYLOCK_PI` counts as a short wait.
- `sendmmsg` may stop after any message. A time limit may end any time later, as under an inherited timer slack.
- Clocks are up to the world: even `CLOCK_MONOTONIC` may go back, and a wait may end before its time.
- `epoll_wait` and `semop` may fail with EINTR though no handler ran. Calls whose row does not say how a signal ends them, other than reads and writes of pipes and event descriptors that the model saw made, may give EINTR or ask to start again at any time.
- The numbers of POSIX timers are up to the world. Others can send what looks like the signal of a timer. The time that a timer has left is free.
- A barrier made by a process outside the model orders no thread in it.
- A function of the vDSO overwrites up to `vdsoStack` bytes below the stack pointer. A handler that interrupts it cannot unwind the stack.

### Memory

- Linux may map more than the model's space has.
- Under `Allocator.any` every call that asks it may be refused, even `clone` or an `munmap` that removes pages. A refused `mprotect` or `mseal` may have changed the first pages.
- Unless it `takesHint`, a mapping may skip free room of up to twice its size plus 4 MiB, any below 4 GiB, or any with `MAP_32BIT` or past 47 bits. One that is asked for past 47 bits may also go below. A loaded file of 2 MiB may pass over 2 MiB. That holds even under `Launch.fixedLayout`. Without it the heap starts up to about 1 GiB above a fixed file.
- Locked pages may be discarded, freed or guarded, and sealed ones given advice for `fork`. `RLIMIT_AS` need refuse nothing. Populating ignores rights.
- Locking or populating does not keep a page given up by `MADV_FREE`.
- A fixed `mmap` that asks the world and fails may have removed the old pages, if the reply allows that. So may a refused fixed `mremap` or `SHM_REMAP`.
- Loads beside a discard of anonymous memory may find zeros or the old bytes, in any order.
- Discarding may stop at any page that follows a file.
- `mprotect`, `mseal`, locking, `mincore`, `msync` and advice may succeed over a hole that is not `surelyFree`. Among threads, `mincore`, populating, `MADV_WILLNEED` and `MADV_COLLAPSE` may do so over any hole after the first page, and `MS_SYNC` may give any result.
- A process that dies while it maps, discards or unmaps a file may leave that half done, with pages out of use, in a space that `vfork` shares.
- A call may grow the stack to any page down to its lowest buffer, even if it never uses that. musl's `pthread_getattr_np` may stop early if the stack was split or locked.
- At the start, the stack may hold anything but for what `Stack.LaidOut` places there. PKRU past key 0 is free. Of `Launch.auxv`, only bit 1 of `AT_HWCAP2` is tied to the host, `AT_MINSIGSTKSZ` leaves room for a frame, and any entry may be missing, but for those of `usualAuxv` after an `execve` in the model. An interpreter may miss a hint that has room (`atHint`).

### Signals

- Any thread that does not block a signal sent to the process may take it, unless `pick` reserved it for the thread that it names. The world decides which thread a POSIX timer names. A pick lapses when it is dropped, when another timer or a real-time signal brings its number to the process again, or when any thread sets its mask, looks for signals or ends. A thread that clones, is woken or never looked may still take the signal.
- After a signal that was not picked, none need be until `dropWakes` finds calm or every thread has returned from a call. After `dropWakes`, a thread woken earlier or in a handler may still take the next signal, and a wait on a futex may return 0 unwoken.
- Among the causes of `dropPick` are freezes, reads of a `signalfd`, background use of a terminal, network file systems, automounts and some files in `/proc` and `/sys`.
- The queue may be full at any time, so a signal may lose its sender and details, or, if real-time and not from `kill`, be refused. The user number in a signal is free, but for `kill`, `tkill` and `tgkill` that name the caller's process or a live thread of it, with a known user.
- Signals of POSIX timers may come late or be dropped, and a count of overruns may be lost or given twice. `pagingError` may come at any time. `tgkill` may succeed or fail for a thread that has ended.
- Only SIGSTOP is sure to stop a process (number 1 excepted), and the other signals that stop may stop even an orphaned group.
- A stop that is cancelled at once need not end a wait, nor need `spuriousWake`. `halted` may come after the SIGCONT that ends the stop. A thread may at times run, take a signal or die of one before it obeys a stop.
- In a handler's frame RF and all that `sigframeImage` and `xsaveImage` leave out, such as `uc_flags`, may be anything.

### Processes

- `fork` gives the child half-changed, perhaps unusable copies of pages that another call is changing, and junk where a call may be filling a buffer.
- `rseq` may refuse an area of over 32 bytes that is aligned to under 64, and may store -1 in a new one before the processor's number.
- A word to clear in a shared mapping may be left alone once the process is ending or has no other thread.
- A wait may report a stop unasked, as for a tracer, and a child that the process did not make. `waitid` may change the padding between its fields.
- A child may seem gone beside a wait in another thread, after a wait with a null buffer, to a wait by group, by descriptor or with `__WNOTHREAD`, if its end sends no SIGCHLD, or once SIGCHLD was ignored or had `SA_NOCLDWAIT`.
- A child in the model may fail to start after its number has been stored. A `clone` of a thread that starts again for a signal may use up a grant and a number. The allocator counts pages that `madvise` kept from a child. The run may end before a child outside the model is visible.

### The world

- It may give any error where neither the row nor its rules bar it, as security modules, file systems and drivers may, and one of `Launch.refusals` for any row that is not `infallible`. It may accept arguments that Linux refuses, but for a buffer that a call other than `ioctl` `needs`. `read` and `write` may succeed with a buffer that faults.
- It decides which pending signals a read takes, unless the file is known to be no `signalfd`, what it reports of them if the kind is unknown, when one is reported ready, and what a process reads about its own addresses, as in `/proc/self/maps`, or at them by `process_vm_readv` or `/proc/self/mem`, and what it writes there by `process_vm_writev`. It can look at rights, but is not told when part of a file is unmapped. Yet holes fix most results of `msync`, so a world that owes one must offer them all.
- It is not told the memory, registers or pending signals of a child or program outside the model. It cannot tell RDRAND from RDSEED. The processor that `rseq` reports is not tied to the thread's affinity, and only `Settings.maxCpu` keeps its number from reading as negative.
- It is not told which pages are locked, which signal stopped a process, or that a stop is complete, as it may be before `threadExited` of a thread that ends meanwhile. Among threads, `mappingsWritable` may show twice in one call or after another thread or a child has stored through the mapping, and it or `forked` may name a mapping before `mapped` does.
- The rules of `External/Replies` lapse if a buffer faults, needs more stack, overlaps another or lies in a shared mapping. What `stat` and directories say of a file is not checked, nor how far `sendfile` and `splice` move an offset. A read may write more than it counts. A call whose buffer starts in unreached stack may give EFAULT though the room is sure.
- It sees bytes and bits of a buffer that Linux ignores, such as padding.
- It hears of a new action for SIGCHLD a step late, so it cannot owe ECHILD or ESRCH for a child that another thread makes meanwhile.
- It does not hear whether threads run or wait, so it cannot owe what processor time triggers.
- After one store to the data of a call, `changed` may show without end, so a world that looks again at each one need never reply.
- It may hear late of any end (`endHeard`), so among threads a call may give way before `cut`. After `ending`, another end or `execve` may still win, and threads may still store.
- A call may end early with no `cut` for a signal or stop that is already gone, as when another thread took the signal. A `close_range` that closes is never `cut`.
- Where `abandon` does not show, other threads and the next program may see a thread end before the acts of its last call. Where `abandon` may show, the world must describe it and owe its reply.
- A reply for a shared lock that inherits priorities may come before it hears of the end of a thread.
- It is not told when `SEM_UNDO` acts, so such a semaphore does not serve as a lock. A thread may stop waiting in `semop` before the world hears that its process ends.
- It can leave the errors of `mmap` to `Allocator.any`, but for huge pages and in a program that is ending (picks in `CLAIM.md`).
- If it fixes what a file holds, the claim may end as early as a mapping of it, if a page that the claim leaves free there, such as one never used, is missing, unreadable, changed or not the same through every mapping at any time in the run, even after the mapping is gone.

### Progress

- `Fair` drains non-temporal stores only when something waits for them, such as SFENCE or a lock, and lets a thread lose every race for a lock or word.
- Endless stops may keep any thread from running, and endless signals, however slow, may keep it in its handlers. Endless handlers may keep a string instruction, a masked store or a fault that `orRetry` repeats from advancing. Endless changes to its bytes may keep an instruction from running.
- Endless wakes or signals may keep `fork` or `clone` from starting anything and a timed wait from timing out, even ignored signals that another thread blocks, such as the SIGCHLD that `system` in another thread brings.
- Under `legacyFormRestarts` an SSE string comparison need not end while a byte that it loads keeps changing or is pinned for a call to fill, even one that the program ignores, as in glibc's `strncmp` without AVX2.
