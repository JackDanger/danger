-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86Demo.ProofInfra.Sem

/-! Structural rules. -/

@[expose] public section
namespace X86.User
variable {α β : Type} {h : UserConfig} {space : AddressSpace} {f : Footprint}
    {x : InstrState}

theorem PlatformWp.mono {q : PlatformReq} {P Q : q.Ans → Prop} (w : PlatformWp h q P)
    (k : ∀ a, P a → Q a) : PlatformWp h q Q := by
  cases q
  case readMsr => exact fun v known => k _ (w v known)
  case clock | random => exact w
  all_goals exact fun a => k _ (w a)

theorem ReqWp.mono {q : Req} {P Q : q.Ans → InstrState → Prop} (w : ReqWp h space f x q P)
    (k : ∀ a y, P a y → Q a y) : ReqWp h space f x q Q := by
  cases q
  case any => exact fun a b => k _ _ (w a b)
  case choice => exact fun b ok => k _ _ (w b ok)
  case translate => exact ⟨k _ _ w.1, fun a => k _ _ (w.2.1 a), fun a b => k _ _ (w.2.2 a b)⟩
  case load => exact w.imp (.imp_right fun w a b => k _ _ (w a b)) fun w a => k _ _ (w a)
  case fetch | store => exact ⟨w.1, k _ _ w.2⟩
  case rmw => exact ⟨w.1, fun a b => k _ _ (w.2 a b)⟩
  case fence | persist => exact k _ _ w
  case platform => exact PlatformWp.mono w fun _ => k _ _
  all_goals exact fun a => k _ _ (w a)

namespace WpEnv
variable {s : WpEnv} {r : Regs}

theorem Wp.mono {t : Prog α} {P Q} (w : s.Wp t x P) (k : ∀ a y, P a y → Q a y) : s.Wp t x Q := by
  induction t generalizing x with
  | ret => exact k _ _ w
  | exit e => cases e <;> exact w
  | ask _ _ ih => exact ⟨w.1, w.2.mono fun a _ => ih a⟩

theorem Wp.bind {t : Prog α} {g : α → Prog β} {Q} (w : s.Wp t x fun a y => s.Wp (g a) y Q) :
    s.Wp (t.bind g) x Q := by
  induction t generalizing x with
  | ret => exact w
  | exit e => cases e <;> exact w
  | ask _ _ ih => exact ⟨w.1, w.2.mono fun a _ => ih a⟩

theorem Runs.mono {m : Sem α} {P Q} (w : s.Runs m r x P) (k : ∀ a r y, P a r y → Q a r y) :
    s.Runs m r x Q :=
  Wp.mono w fun _ => k _ _

theorem Runs.bind {m : Sem α} {g : α → Sem β} {Q}
    (w : s.Runs m r x fun a r y => s.Runs (g a) r y Q) : s.Runs (m >>= g) r x Q :=
  Wp.bind w

theorem Runs.lift {t : Prog α} {Q} (w : s.Wp t x fun a => Q a r) : s.Runs (X86.Sem.lift t) r x Q :=
  Wp.bind w

/-- A computation that asks nothing. -/
theorem Runs.done {m : Sem α} {a r' Q} (e : m s.env r = .ret (a, r')) (k : Q a r' x) :
    s.Runs m r x Q := by
  rw [Runs, e]
  exact k

theorem Runs.when {b m Q} (yes : b = true → s.Runs m r x Q) (no : b = false → Q () r x) :
    s.Runs (X86.Sem.when b m) r x Q := by
  cases b
  · exact no rfl
  · exact yes rfl

end WpEnv
end X86.User
