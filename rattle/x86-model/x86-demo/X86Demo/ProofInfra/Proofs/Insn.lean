-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Proofs.Tactic
public import X86Demo.ProofInfra.Proofs.Cycle

/-! Rules for some register and jump instructions. -/

@[expose] public section
namespace X86.User
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}

def movReg (g src : Gpr) : Instr := .move (.mov .b64 (.reg (.low g) (.reg (.low src))))
def testSelf (g : Gpr) : Instr := .arithmetic (.test .b64 (.reg (.low g)) (.reg (.low g)))

def alu (op : AluOp) (size : Size) (g src : Gpr) : Instr :=
  .arithmetic (.alu op size (.inPlace (.reg (.low g) (.reg (.low src)))) .set)

namespace WpEnv

theorem Computes.movReg {g src} (k : Q (a.set g (a.gpr.get src)) x.mem) :
    s.Computes (User.movReg g src) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem Computes.testSelf {g}
    (k : ∀ f, f.zf = (a.gpr.get g == 0#64) → f.sf = (a.gpr.get g).msb → f.of = false →
      Q { a with flags := f } x.mem) :
    s.Computes (User.testSelf g) a x Q := by
  rintro r _ rfl
  rw [← BitVec.and_self (x := Table.get _ g)] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _ rfl rfl rfl⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _ rfl rfl rfl⟩⟩

theorem Runs.jump {r target Q} (o : Ordinary s.config r) (low : target.toNat < 2 ^ 47)
    (k : Q () { r with rip := target } x) : s.Runs (X86.Sem.jump target) r x Q :=
  .bind (.bind (.done (o.linearCode (canonical_low low)) ⟨trivial, k⟩))

theorem Computes.jcc {cond offset} (low : (a.rip + offset).toNat < 2 ^ 47)
    (taken : cond.holds a.flags = true → Q { a with rip := a.rip + offset } x.mem)
    (skipped : cond.holds a.flags = false → Q a x.mem) :
    s.Computes (.branch (.jcc cond .b64 offset)) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  refine .bind (.done rfl (.bind (.done rfl (.when (fun yes => ?_) fun no => ?_))))
  · rw [o.long]
    refine .bind (.done rfl (.bind (.done rfl ?_)))
    exact .jump (target := r.rip + offset) o low ⟨rfl, _, rfl, taken yes⟩
  · exact ⟨rfl, _, rfl, skipped no⟩

end WpEnv
end X86.User
