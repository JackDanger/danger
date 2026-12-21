-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86.Machine.Prog
import X86User.Abi.Sysno

/-! Words for messages and options. -/
namespace X86

def User.Runner.hex (v : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 v)

/-- A number from 1 to `limit`. -/
def upTo (limit : Nat) (text : String) : Option Nat :=
  text.toNat?.filter fun k => 0 < k && k ≤ limit

def Unmodelled.words : Unmodelled → String
  | .staleCode => "code that changed after it was fetched"
  | .instruction => "this instruction"
  | .memory => "the kind of memory that this instruction uses"
  | .system | .controlBlock => "the system state that this instruction uses"

namespace User

deriving instance Repr for Sysno

def Sysno.name (call : Sysno) : String :=
  if call = .open_ then "open" else ((reprStr call).splitOn ".").getLast!

end User
end X86
