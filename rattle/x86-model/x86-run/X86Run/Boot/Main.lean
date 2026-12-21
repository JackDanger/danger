-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Image
import X86Run.Boot.Turn
import X86Run.Run.Names

/-! Booting a kernel: options, the console and the loop. -/
namespace X86.Boot

def usage : String := "usage: x86-run --boot KERNEL [OPTIONS]
  KERNEL         a 64-bit Linux vmlinux or bzImage
  --initrd FILE  an initial RAM disk (a cpio archive)
  --append TEXT  text added to the kernel's command line
  --cores N      the number of processors (default: 1, at most 32)
  --memory N     the size of memory in MiB (default: 64, at most 3072)
  --steps N      stop after about N instructions
  --amd          AMD Zen 4 processors in place of Intel Sapphire Rapids
  --interpreter  use the model's interpreter, not the fast engine (over 10 times slower)"

structure Options where
  board : Board := ⟨.intel, 0, 64⟩
  initrd : Option String := none
  command : String := "console=ttyS0 noapic reboot=t panic=-1"
  fast : Bool := true
  steps : Option Nat := none

/-- Skips a read of AMD's chipset in device memory, which the model does not have. -/
def withoutChipset : String := "initcall_blacklist=print_s5_reset_status_mmio"

def Options.parse (o : Options) : List String → Option Options
  | "--initrd" :: file :: rest => parse { o with initrd := file } rest
  | "--append" :: text :: rest => parse { o with command := s!"{o.command} {text}" } rest
  | "--cores" :: k :: rest => do parse { o with board.others := (← upTo 32 k) - 1 } rest
  | "--memory" :: k :: rest => do parse { o with board.megabytes := ← upTo 3072 k } rest
  | "--steps" :: k :: rest => do parse { o with steps := some (← k.toNat?) } rest
  | "--amd" :: rest =>
    parse { o with board.vendor := .amd, command := s!"{o.command} {withoutChipset}" } rest
  | "--interpreter" :: rest => parse { o with fast := false } rest
  | [] => o
  | _ => none

variable {n : Nat} {cfg : Config n} {Start : X86Machine n → Prop}

/-- Waits for input until time `limit`, or for ever. Gives the input and the time reached, or
nothing to end the run. `quiet` is the time of the last input or output. -/
abbrev Console := (now quiet : Nat) → (limit : Option Nat) → IO (Option (List UInt8 × Nat))

/-- Waiting takes real time. Ctrl-] ends the run. -/
partial def terminal : Console := fun now quiet limit => do
  let typed := (← (← IO.getStdin).read 64).toList
  unless typed.isEmpty do return guardThen (!typed.contains 0x1D) (typed, now)
  let later := now + hertz / 1000
  if let some time := limit.filter (· < later) then return some ([], time)
  IO.sleep 1
  terminal later quiet limit

/-- Reads bytes, which need not be UTF-8, up to and including a newline, or to the end of the
input. Returns `[]` only at the end of the input. -/
partial def readLine (line : List UInt8 := []) : IO (List UInt8) := do
  let some byte := (← (← IO.getStdin).read 1).toList.head? | return line.reverse
  if byte == 10 then return (byte :: line).reverse else readLine (byte :: line)

/-- A line is typed once the machine waits and has been quiet for a second of its time. The end of
the input is typed as Ctrl-D. -/
def script : Console := fun now quiet limit => do
  let ready := max now (quiet + hertz)
  if let some time := limit.filter (· ≤ ready) then return some ([], time)
  let line ← readLine
  return some (if line.isEmpty then [4] else line, ready)

/-- A VMX guest that is shut down does not count while other processors run. -/
def Reached.faulted (x : Reached cfg Start) : Bool :=
  x.state.machine.outcome == .shutdown || (List.finRange n).any fun i =>
    (x.core i).outcome == .shutdown && !(x.core i).regs.virt.mode matches .vmxGuest _

/-- A processor is stuck or shut down, or all have stopped and no device can wake one. -/
def Reached.over (x : Reached cfg Start) : Bool :=
  match x.state.machine.outcome with
  | .running => x.faulted
  | .halted =>
    !x.devices.mayInterrupt ||
      !(List.finRange n).any fun i => x.wired i && !(x.core i).ignores (.fixed 0xFF .edge)
  | _ => true

partial def loop (console : Console) (steps : Option Nat) (x : Reached cfg Start)
    (quiet shown : Nat) : IO (Reached cfg Start) := do
  let (x, idle) := x.round
  let serial := x.devices.serial
  let new := (serial.output.take (serial.written - shown)).reverse.toByteArray
  unless new.isEmpty do (← IO.getStdout).write new *> (← IO.getStdout).flush
  if x.over || steps.any (· ≤ x.count) then return x
  let halted := x.state.machine.outcome == .halted && x.devices.acknowledge.isNone
  -- A busy kernel may mask the serial port for a moment.
  let quiet := if new.isEmpty && (serial.listens || !(halted || idle)) then quiet else x.time
  let limit := if halted then x.soonest
    else if idle then x.soonest.getD (x.time + if serial.listens then hertz / 100 else 0)
    else x.time
  let limit := if serial.listens then limit else limit.map (min (x.time + hertz))
  let some (typed, time) ← console x.time quiet limit | return x
  loop console steps { x.type typed with time := max time x.time }
    (if typed.isEmpty then quiet else time) serial.written

/-- The run of a board, from its reset. -/
def run (b : Board) (_ : b.Exact) (files : Files) (fast : Bool) (steps : Option Nat)
    (console : Console) : IO (Reached b.config (· = b.start files)) :=
  loop console steps (quiet := 0) (shown := 0)
    { state := .of (b.reset (.const 0)) (b.memory files), reachable := ⟨_, rfl, .start⟩
      memo := .replicate (if fast then 2 ^ 21 else 0) none }

def stty (args : Array String) : IO String := do
  (← IO.Process.spawn { cmd := "stty", args, stdout := .piped }).stdout.readToEnd

def withConsole {α : Type} (f : Console → IO α) : IO α := do
  unless ← (← IO.getStdin).isTty do return ← f script
  let saved ← stty #["-g"] <* stty #["raw", "-echo", "min", "0"]
  try f terminal finally stty #[saved.trimAscii.copy]

/-- Prints `text` to standard error, and ignores a failed write, so that it cannot change the exit
status. -/
def report (text : String) : BaseIO Unit := discard (IO.eprintln text).toBaseIO

open User.Runner (hex) in
def boot (kernel : String) (o : Options) : IO UInt8 := do
  let b := o.board
  let .isTrue ok := (inferInstance : Decidable b.Check)
    | throw (.userError "internal error: the board isn't a valid configuration")
  let initrd ← o.initrd.mapM (IO.FS.readBinFile ·)
  let some kernel := Kernel.parse (← IO.FS.readBinFile kernel)
    | throw (.userError s!"{kernel} is cut short or isn't a 64-bit vmlinux or bzImage")
  if 2048 ≤ o.command.utf8ByteSize then
    throw (.userError "shorten --append, so that the command line is under 2048 bytes")
  let files := ⟨kernel, initrd.getD .empty, o.command⟩
  unless b.holds files do throw (.userError "the kernel and initrd don't fit, so raise --memory")
  let x ← withConsole (run b (b.exact ok) files o.fast o.steps)
  let (text, status) : String × UInt8 := match x.state.machine.outcome with
    | .stuck _ => ("stuck", 125)
    | _ =>
      if x.faulted then ("ended by a triple fault (a reboot or panic)", 1)
      else (if x.over then "halted" else "stopped as asked", 0)
  report s!"x86-run: {text} after {x.count} instructions"
  if status != 0 || !x.over then
    for i in List.finRange b.cores do
      let r := (x.core i).regs
      report s!"processor {i}{if r.virt.inGuest then ", in a guest" else ""}: \
        rip {hex r.rip.toNat}, rsp {hex (r.gpr.get .rsp).toNat}, cr2 {hex r.cr2.toNat}"
      if let .stuck reason := (x.core i).outcome then
        report s!"  the model does not cover {reason.words}"
  return status

def main (args : List String) : IO Unit := do
  IO.Process.exit <| ← try
    let (kernel :: _, some options) := (args, Options.parse {} args.tail) | throw (.userError usage)
    if kernel.startsWith "-" then throw (.userError usage)
    for file in kernel :: options.initrd.toList do
      unless ← System.FilePath.pathExists file do throw (.userError s!"{file} does not exist")
    boot kernel options
  catch e => report s!"x86-run: {e}" *> pure 125

end X86.Boot
