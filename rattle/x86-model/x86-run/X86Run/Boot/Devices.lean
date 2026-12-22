-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Board

/-! The devices, all behind ports: as much of an 8259 interrupt controller, an 8254 timer and a
16550 serial port as Linux uses. They are not part of the model. -/
namespace X86.Boot

structure Controller where
  (serving base : Nat := 0)
  mask : Nat := 0xFF
  /-- How many bytes of the setup are still to come. -/
  setup : Nat := 0

/-- A channel counts down from `count`, which was written at time `start`. -/
structure Channel where
  (count start latch : Nat := 0)
  (periodic high : Bool := false)
  due : Option Nat := none

structure Serial where
  regs : Array Nat := .replicate 10 0
  /-- The interrupt for an empty transmitter is due. -/
  sent : Bool := false
  input : List UInt8 := []
  /-- All that was sent, newest first. `written` is its length. -/
  output : List UInt8 := []
  written : Nat := 0

structure Devices where
  controller : Controller := {}
  (timer speaker : Channel := {})
  ticked : Bool := false
  serial : Serial := {}

namespace Controller
variable (c : Controller)

def command (v : Nat) : Controller :=
  if v.testBit 4 then { mask := 0, setup := 3 }
  else if v / 32 == 3 then { c with serving := c.serving &&& (0xFF ^^^ 1 <<< (v % 8)) }
  else if v == 0x20 then { c with serving := c.serving &&& (c.serving - 1) }
  else c

def data (v : Nat) : Controller :=
  if c.setup == 0 then { c with mask := v }
  else { c with base := if c.setup == 3 then v else c.base, setup := c.setup - 1 }

/-- The line is unmasked, and neither it nor a lower one is in service. -/
def admits (line : Nat) : Bool :=
  c.setup == 0 && !c.mask.testBit line && c.serving % 2 ^ (line + 1) == 0

end Controller

namespace Channel
variable (c : Channel) (now : Nat)

/-- Clock ticks in one count. -/
def period : Nat := hertz / 1193182

def value : Nat :=
  let counted := (now - c.start) / period
  if c.periodic then c.count - counted % c.count else (c.count + 0xFFFF * counted) % 0x10000

def command (v : Nat) : Channel :=
  if v / 16 % 4 == 0 then c else { c with periodic := v.testBit 2, high := false, due := none }

def read : Nat × Channel :=
  if c.high then (c.latch / 256, { c with high := false })
  else (c.value now % 256, { c with high := true, latch := c.value now })

def write (v : Nat) : Channel :=
  if !c.high then { c with high := true, latch := v } else
  let count := c.latch + 256 * v
  let count := if count == 0 then 0x10000 else count
  { c with high := false, count, start := now, due := now + count * period }

def expired : Bool := c.due.any (· ≤ now)

def reload : Channel :=
  let length := c.count * period
  { c with due := if c.periodic then now + length - (now - c.start) % length else none }

end Channel

namespace Serial
variable (s : Serial)

def listens : Bool := s.regs[1]!.testBit 0

/-- 4 for input, 2 for room to send, 1 for no interrupt. -/
def cause : Nat :=
  if s.listens && !s.input.isEmpty then 4 else if s.regs[1]!.testBit 1 && s.sent then 2 else 1

/-- With bit 7 of register 3 set, registers 0 and 1 are the baud divisor, kept as 8 and 9. -/
def select (reg : Nat) : Nat := if reg < 2 && s.regs[3]!.testBit 7 then reg + 8 else reg

def read (reg : Nat) : Nat × Serial :=
  match s.select reg with
  | 0 => ((s.input.headD 0).toNat, { s with input := s.input.tail })
  | 2 => (s.cause + s.regs[2]! % 2 * 0xC0, { s with sent := s.sent && s.cause != 2 })
  | 5 => (if s.input.isEmpty then 0x60 else 0x61, s)
  | 6 => (0xB0, s)
  | reg => (s.regs[reg]!, s)

def write (reg v : Nat) : Serial :=
  match s.select reg with
  | 0 => { s with output := v.toUInt8 :: s.output, written := s.written + 1, sent := true }
  | 1 => { s with regs := s.regs.set! 1 (v % 16), sent := true }
  | reg => { s with regs := s.regs.set! reg v }

end Serial

namespace Devices
variable (d : Devices) (now : Nat)

/-- Port 20H always shows the lines in service, and 71H is a calendar clock that has stopped.
Ports without a device read as ones. -/
def readByte : (port : Nat) → Nat × Devices
  | 0x20 => (d.controller.serving, d)
  | 0x21 => (d.controller.mask, d)
  | 0x40 => let (v, timer) := d.timer.read now; (v, { d with timer })
  | 0x42 => let (v, speaker) := d.speaker.read now; (v, { d with speaker })
  | 0x61 => (if d.speaker.expired now then 0x20 else 0, d)
  | 0x71 => (1, d)
  | port =>
    if port / 8 != 0x3F8 / 8 then (0xFF, d) else
    let (v, serial) := d.serial.read (port % 8); (v, { d with serial })

def writeByte (v : Nat) : (port : Nat) → Devices
  | 0x20 => { d with controller := d.controller.command v }
  | 0x21 => { d with controller := d.controller.data v }
  | 0x40 => { d with timer := d.timer.write now v }
  | 0x42 => { d with speaker := d.speaker.write now v }
  | 0x43 =>
    match v / 64 with
    | 0 => { d with timer := d.timer.command v }
    | 2 => { d with speaker := d.speaker.command v }
    | _ => d
  | port => if port / 8 == 0x3F8 / 8 then { d with serial := d.serial.write (port % 8) v } else d

/-- A wide access reaches neighbouring ports, a byte each. -/
def read (port : Port) : Nat × Devices :=
  port.width.size.bytes.fold (init := (0, d)) fun k _ (v, d) =>
    let (byte, d) := d.readByte now (port.number.toNat + k)
    (v + (byte % 256) <<< (8 * k), d)

def write (port : Port) (v : port.Value) : Devices :=
  v.toBytes.zipIdx.foldl (fun d (byte, k) => d.writeByte now byte.toNat (port.number.toNat + k)) d

def tick : Devices :=
  if d.timer.expired now then { d with ticked := true, timer := d.timer.reload now } else d

/-- The vector of the next interrupt. The timer has line 0 and the serial port line 4. -/
def acknowledge : Option (Nat × Devices) := do
  let c := d.controller
  let (line, _) ← [(0, d.ticked), (4, d.serial.cause != 1)].find? fun x => x.2 && c.admits x.1
  let ticked := d.ticked && line != 0
  pure (c.base + line, { d with controller.serving := c.serving ||| 1 <<< line, ticked })

/-- An interrupt is due, or the timer or typed input may bring one while no processor runs. -/
def mayInterrupt : Bool :=
  d.acknowledge.isSome || (d.timer.due.isSome && d.controller.admits 0) ||
    (d.serial.listens && d.controller.admits 4)

end Devices
end X86.Boot
