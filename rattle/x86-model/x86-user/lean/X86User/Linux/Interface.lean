-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Errno
public import X86User.Abi.Signal
public import X86User.Abi.Sysno
public import X86User.Machine.Interface

/-! The interface of Linux. A request and its reply show in one of four orders.
1. The request, then the reply.
2. The request marked `cut`, after the plain one or alone, then the reply: the call was interrupted.
3. A reply alone: the call ended without waiting for the earlier stores of the thread, or the
   request is a `threadId` or `timeout`.
4. A request, plain or `cut`, and no reply: the process is dying, a timed wait ended early, or the
   request is `changed`. -/

@[expose] public section
namespace X86.User.Linux

/-! ## Shared with the world -/

inductive Arg
  | value (v : U64)
  /-- A buffer, by its contents. -/
  | input (contents : List Byte)
  /-- A buffer to be filled. -/
  | output (size : Nat)
  /-- A buffer whose first byte faults. -/
  | fault
  /-- An address in a shared mapping, by its place in the file. -/
  | fileOffset (file offset : U64)
  deriving DecidableEq

/-- What is asked of the world for a thread. -/
inductive Request
  /-- A system call, `cut` if it is interrupted. Some calls get other arguments than the program
  gave, and a few requests are questions of the model (`External/Special`). -/
  | syscall (call : Sysno) (args : List Arg) (cut : Bool)
  /-- Find the program to run. `more` has the folder and flags of `execveat`. -/
  | execve (path : List Byte) (args env : List (List Byte)) (more : List U64) (cut : Bool)
  /-- Open the file behind `fd` for a mapping. The reply names the file, and says whether the call
  may fail once the old pages are gone. -/
  | openMapping (size prot flags fd offset : U64)
  /-- As `openMapping`, for a System V segment. The reply also has its size. -/
  | openSegment (id flags : U64)
  /-- Read up to `size` bytes of `file` from `offset`, for a new mapping. The reply is empty only
  at the end of the file. -/
  | readMapping (file offset : U64) (size : Nat)
  /-- These mappings have ended. -/
  | releaseMappings (numbers : List Nat)
  /-- The process is ending, and may have stored to files. -/
  | syncAtExit
  /-- The thread is ending in a call. The reply comes after the last effect of that call. -/
  | abandon
  /-- The limit of a wait. The reply says that the time is up. -/
  | timeout (realtime absolute : Bool) (time : List Byte)
  /-- The number for a new thread. -/
  | threadId
  /-- Others may have written buffers of the call. `input` is what it sends or polls, as it is
  now. -/
  | changed (call : Request) (input : List Byte)
  deriving DecidableEq

/-- The reply to a system call. `result` is a value or an error. -/
structure SyscallReply where
  result : U64
  /-- The bytes for each buffer that the request lets the world write. -/
  outputs : List (List Byte)
  /-- The signal that the call brings on its caller. -/
  signal : Option Signo

/-- The auxiliary vector: keys and values, without the final zeros. -/
abbrev Auxv := List (U64 × U64)

/-- The file to load, its interpreter, the entries for `Launch.auxv` and the arguments, which for
a script are those of the program that runs it. -/
structure Executable where
  (file interpreter : List Byte)
  auxv : Auxv
  args : List (List Byte)
  /-- Loading will fail once the old program is gone. -/
  fails : Bool
  /-- This and the next are as in `Launch`. -/
  fixedLayout : Bool
  descriptors : List Nat

/-- What the world may reply. -/
abbrev Request.Reply : Request → Type
  | .syscall _ _ _ => SyscallReply
  | .execve _ _ _ _ _ => OrError Executable
  | .openMapping _ _ _ _ _ => OrError U64 × Bool
  | .threadId => OrError U64
  | .openSegment _ _ => OrError (U64 × U64)
  | .readMapping _ _ _ => List Byte
  | .releaseMappings _ | .syncAtExit | .abandon | .timeout _ _ _ | .changed _ _ => Unit

structure SigInfo where
  /-- The kernel's number for a thread. The first thread has that of the process. -/
  target : U64
  /-- Any thread may take it. -/
  processDirected : Bool
  signo : Signo
  /-- The cause (`si_code`), or none if the details found no room. -/
  code : Option (Bits 32)
  /-- Details such as the sender or an address. -/
  fields : Bits 256
  /-- The error number and padding, if a process (`sigqueue`) or seccomp filter gave them. -/
  queued : Option (Bits 32 × Bits 32)
  deriving DecidableEq

/-- What memory was wanted for. -/
inductive AllocPurpose
  | call (call : Sysno)
  | stack
  | faultIn

/-- What `execve` found, and the signals that its caller blocks. -/
structure NextProgram where
  (path file interpreter : List Byte)
  auxv : Auxv
  (args env : List (List Byte))
  blocked : U64
  fixedLayout : Bool
  descriptors : List Nat

inductive ExitStatus
  | exited (code : Byte)
  | killed (signal : Signo)
  /-- It goes on as another program. -/
  | replaced (g : NextProgram)

def ExitStatus.nextProgram : ExitStatus → Option NextProgram
  | .replaced g => some g
  | _ => none

/-- What the kernel tells the world about its own calls. -/
inductive Notice
  /-- A call that starts a thread or process failed, or will start again. -/
  | refused (call : Sysno)
  /-- A signal that the thread sent found the queue full. -/
  | queueFull
  /-- `MADV_GUARD_INSTALL` starts again by itself. -/
  | guardsRestart
  /-- The thread will not return. It starts to end the process with this status or, with none, the
  process is dying while its call is `cut`. -/
  | ending (status : Option ExitStatus)
  /-- The allocator refused with `error`. The two totals are those wanted, in pages. -/
  | allocRefused (purpose : AllocPurpose) (mapped resident : Nat) (error : Errno)
  /-- The thread has started `thread` in its process. The kernel numbers it `id`. -/
  | started (thread : Nat) (id : U64)
  | threadExited
  /-- The thread has made a process with this number, which runs as `thread` if it is in the
  model. It has copies of these mappings, or with none it shares the address space. -/
  | forked (id : U64) (thread : Option Nat) (mappings : Option (List Nat))
  /-- Others can find the new process. -/
  | childVisible (id : U64)
  /-- The process of the thread has let go of its memory, but not yet of its descriptors, and
  leaves the model. -/
  | finished (status : ExitStatus)
  /-- As `finished`, but the process starts a new program in the model. -/
  | execDone
  /-- The `size` bytes at `a` end in mapping `number` and are to gain `gained` more of its file.
  With no bytes, the file is mapped anew from the page at `a`. -/
  | growing (number : Nat) (a size gained : U64)
  /-- The file it asked about is now mapped, with this number and address, or will not be. -/
  | mapped (place : Option (Nat × U64))
  /-- Stores through these mappings may now change their files. -/
  | mappingsWritable (numbers : List Nat)
  /-- Calls by which a program can notice a signal. -/
  | sigaction (signal : Signo) (action : List Byte)
  | sigprocmask (how : Nat) (set : U64)
  | sigpending
  | sigtimedwait (set : U64)
  /-- A signal stopped a function of the vDSO. -/
  | vdsoInterrupted (call : Sysno)
  /-- A `membarrier` command that concerns other processes has done its work. -/
  | barrier (kind : Nat)
  /-- The thread stops with its process. -/
  | halted
  /-- `getpid`, `gettid` or `sched_yield` has this result. -/
  | answered (call : Sysno) (result : U64)

/-- What a call finds of the signals of its thread. -/
structure TaskView where
  blocked : U64
  /-- A set, and those in it that are pending for the thread and for the process. -/
  (asked own shared : U64)
  /-- The details of the signal that it takes, as queued. -/
  taken : Option (List Byte)
  deriving DecidableEq

/-- What becomes of the signal of a POSIX timer once a thread has taken it. -/
inductive TimerState
  /-- It is dropped. -/
  | stale
  /-- It is delivered as queued. -/
  | once
  /-- It is delivered with this count. -/
  | repeats (overrun : Bits 32)
  deriving DecidableEq

/-- What the world does to a process unasked. It has a name for each file. -/
inductive WorldAction
  | signal (process : U64) (g : SigInfo)
  /-- A timer of the process has changed or expired. -/
  | setTimer (process : U64) (timer : Bits 32) (state : TimerState)
  /-- `setTimer` and `signal` in one step, or nothing if the number is no signal. -/
  | expire (process : U64) (timer : Bits 32) (state : TimerState) (g : SigInfo)
  /-- Any thread may now take the signal that was picked for one. -/
  | dropPick (process : U64)
  /-- It finds whether no thread has a signal to take. If so, none was woken for nothing. -/
  | dropWakes (process : U64) (calm : Bool)
  /-- It takes a pending signal for a thread that reads it from a descriptor, and may look first.
  With signal zero it only looks. -/
  | take (thread : Nat) (found : Option TaskView) (signo : Signo)
  /-- The thread acts as if it had a signal to take, as when it is frozen. -/
  | spuriousWake (thread : Nat)
  /-- Futex calls of the process serve these waiters first, as under real-time policies. -/
  | wakeOrder (process : U64) (threads : List Nat)
  /-- Until `execve`, a thread that stops late as the process dies may find the word at the
  `clearChildTid` of another cleared. -/
  | lateEnd (process : U64)
  /-- Where no row says so, Linux takes a number for a descriptor or changes the limit, or others
  hold a file. -/
  | forgetFds (process : U64)
  /-- BUS or SEGV for a page that cannot be brought in or written. -/
  | pagingError (thread : Nat) (signo : Signo) (code : Bits 32) (detail : Bits 256)
  /-- Linux grows the stack in the space of the thread, where no step of the model does. -/
  | growStack (thread : Nat) (a : U64)
  /-- In the space of the thread it finds one mapping with these rights or, with none, a gap. -/
  | findPages (thread : Nat) (a size : U64) (prot : Option U64)
  /-- In one step it finds `old` and leaves `new`, both given by offsets in the file. -/
  | fileAccess (file : U64) (old new : Bytes)
  | truncate (file : U64) (size : Nat)
  /-- Nothing is claimed about what happens next. -/
  | unmodelled

def WorldAction.modelled : WorldAction → Bool
  | .unmodelled => false
  | _ => true

/-! ## Choices -/

/-- An answer to a request for memory. -/
inductive AllocVerdict
  /-- With the first page, if there is a choice. -/
  | allow (first : Nat)
  | refuse (error : Errno)

/-- What may happen or not. -/
inductive Chance
  /-- A call that could succeed fails, a call or fault starts again, or the signal queue is full. -/
  | fails
  /-- A call fails after its first effects. -/
  | failsLate
  /-- `mremap` lets go of the files at its target before it moves pages there. -/
  | targetFirst
  /-- The kernel lacks a feature. -/
  | featureMissing
  /-- A wait ends with nothing to show for it. -/
  | spuriousWake
  /-- A call that was killed or met a fault has written to its buffers, or the vDSO to its stack. -/
  | partialWrite
  /-- The world hears that the process starts to end. -/
  | endHeard
  /-- `sendmmsg` stops after a whole message, or goes on after a short one. -/
  | batchIrregular
  /-- A page that is not promised counts as mapped. -/
  | countsAsMapped
  /-- A page is not in memory. -/
  | notResident
  /-- A freed page has lost its bytes. -/
  | lazyFreeReclaimed
  /-- A waiter leaves its queue and joins again. -/
  | futexRetry
  /-- A wake finds a file behind a word that is not promised. -/
  | wakeFindsFile
  /-- Nothing else holds the address space of a thread that ends. -/
  | lastUser
  /-- The thread has stayed on its processor. -/
  | notMigrated
  /-- A thread that has ended is still found. -/
  | zombieFound
  /-- A signal that is due is not noticed yet. -/
  | signalUnnoticed
  /-- The signal for which a thread was woken is gone. -/
  | signalStolen
  /-- A signal takes effect as it is sent. -/
  | immediate (g : SigInfo)
  /-- A signal is taken inside a function of the vDSO. -/
  | insideVdso
  /-- The process group is orphaned. -/
  | orphaned
  /-- `execve` drops the signals of timers only as the program starts. -/
  | timersLinger
  /-- RF is set in the frame of a handler. -/
  | resumeFlag
  deriving DecidableEq

/-- What the specification leaves to Linux. Only `allows` limits an answer: the names and hints say
what it is for. -/
inductive KernelChoice
  | chance (c : Chance)
  | errno (usual : Errno) (others : List Errno)
  | anyErrno
  /-- An input to the allocator, for `count` pages at `hint`, or below `limit` if there is one. -/
  | verdict (hint count : Nat) (limit : Option Nat)
  | upTo (most : Nat)
  | cpu (last : Nat)
  /-- A place in a list of threads, locks or pages to visit. -/
  | index (last : Nat)
  | uid
  /-- How often something may happen again. -/
  | retries
  /-- The pages to which the stack tries to grow, in turn. -/
  | growth (lowest : Nat)
  /-- The error code of a page fault. -/
  | faultCode (address : U64)
  | bits (width : Nat)
  | bytes (size : Nat)
  deriving DecidableEq

abbrev KernelChoice.Ans : KernelChoice → Type
  | .chance _ => Bool
  | .errno _ _ | .anyErrno => Errno
  | .upTo _ | .cpu _ | .index _ | .retries => Nat
  | .verdict _ _ _ => AllocVerdict
  | .growth _ => List Nat
  | .uid => Bits 32
  | .faultCode _ => U64
  | .bits width => Bits width
  | .bytes _ => List Byte

def KernelChoice.allows : (c : KernelChoice) → c.Ans → Bool
  | .errno usual others, number => (usual :: others).contains number
  | .anyErrno, number => validErrno number
  | .upTo most, v | .cpu most, v | .index most, v => v ≤ᵇ most
  | .growth lowest, pages => pages.all (lowest ≤ᵇ ·)
  | .bytes size, contents => contents.length == size
  | _, _ => true

abbrev interface : Interface where
  Request := Request
  Reply := Request.Reply
  changed := .changed
  Notice := Notice
  Act := WorldAction
  modelled := WorldAction.modelled
  Status := ExitStatus
  Program := NextProgram
  Choice := KernelChoice
  Answer := KernelChoice.Ans
  allows := KernelChoice.allows

end X86.User.Linux
