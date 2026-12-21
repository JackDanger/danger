-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Interp
public import X86User.Exec.SystemRegs
public import X86User.Proofs.Lent
public import X86User.Theorems

/-! The interpreter takes exactly the steps of a process. -/

@[expose] public section
namespace X86.User
open User.Interp
variable {I : Interface} {κ : Type} {isa : Isa} {h : UserConfig} {K : Kernel I κ}
    {s t : UserMachine I κ}
variable {i : Nat}

theorem UserConfig.userMode (h : UserConfig) (root : Nat) : UserMode h (h.systemRegs root) := by
  constructor <;> dsimp only [systemRegs] <;>
    first | trivial | exact id | exact fun _ => rfl | exact ⟨_, rfl⟩ | nofun

theorem UserConfig.threadMode (h : UserConfig) (root : Nat) (x : Option Bool) :
    ThreadMode h x { h.systemRegs root with xfd := h.xfdValue (x.getD false) } :=
  have set {r} (mode : UserMode h r) on : UserMode h { r with xfd := h.xfdValue on } :=
    { mode with xfd := ⟨on, rfl⟩ }
  ⟨set (h.userMode root) _, by cases x <;> simp⟩

theorem serve_sound {e m} (b : serve h s i e = some m) : s.Serves h i e m :=
  serveMemory_iff.1 ⟨_, b⟩

theorem serve_complete {e m} (b : s.Serves h i e m) (data : ∀ loc v, e ≠ .fetch loc v) :
    serve h s i e = some m := by
  obtain ⟨_, a⟩ := serveMemory_iff.2 b
  cases b <;> first | exact (data _ _ rfl).elim | exact a

theorem answer_sound {r x q a r' m} (e : answer h K s i r x q = some (a, r', m)) :
    UserAnswer h K s i r q a r' m := by
  cases q <;> simp only [answer, bind, pure, Option.bind_eq_some_iff, provided_some,
    Option.some.injEq, leb_iff] at e
  case any => obtain ⟨b, ⟨⟩⟩ := e; exact .any b
  case choice => obtain ⟨b, ⟨⟩⟩ := e; exact .choice b
  case load => obtain ⟨_, b, ⟨⟩⟩ := e; exact .exact (serve_sound b)
  case fetch => obtain ⟨_, b, ⟨⟩⟩ := e; exact .fetch (serveFetch_sound b)
  case rmw =>
    obtain ⟨_, b, known, ⟨⟩⟩ := e
    exact (Bool.or_eq_true_iff.1 known).elim (eq_of_beq · ▸ .update (serve_sound b))
      (.rmw _ (serve_sound b))
  case translate | persist | changeTlb => cases e; constructor
  case readApic | writeApic | translatePhysical | virt => cases e
  case platform q =>
    obtain ⟨_, b, ⟨⟩⟩ := e
    cases q
    case readMsr => obtain ⟨known, ⟨⟩⟩ := provided_some.1 b; exact .readMsr known
    all_goals cases b <;> constructor
  all_goals obtain ⟨_, b, ⟨⟩⟩ := e; constructor; exact serve_sound b

theorem answer_complete {r d q k a r' m} (now : s.threads.get i = .running r d (.ask q k))
    (e : UserAnswer h K (s.seenBy K i) i r q a r' m) : ∃ x, x.Valid h K s ∧
      next isa h K s x =
          some ((.progress i, none), { s.setThread i (.running r' d (k a)) with mem := m }) := by
  have go (x) (b : answer h K (s.seenBy K i) i r x q = some (a, r', m)) : ∃ x, x.Valid h K s ∧
      next isa h K s x =
          some ((.progress i, none), { s.setThread i (.running r' d (k a)) with mem := m }) :=
    ⟨.execute i x, trivial, by
      rw [next, now]
      cases e <;> simp [execute, b]⟩
  cases e with
  | @any _ a => exact go ⟨a, false, none, none⟩ (by simp [answer, guardThen, *])
  | @choice _ a => exact go ⟨0, a, none, none⟩ (by simp [answer, guardThen, *])
  | unpromised b =>
    exact ⟨.unpromised i _, fun _ _ _ _ _ e => by cases now.symm.trans e; exact b,
      by rw [next, now]; rfl⟩
  | @fetch _ a _ b =>
    obtain ⟨k, b⟩ := serveMemory_iff.2 b
    exact go ⟨k, false, a, none⟩ (congrArg (Option.bind · _) b)
  | @load _ a _ free any b =>
    exact ⟨.loadUnknown i free a.toNat, any, by simp [next, now, serve_complete (s := s) b nofun]⟩
  | @rmw _ _ _ a _ _ b known =>
    cases (Contents.holds_place rfl).1 b.found
    exact go ⟨a.toNat, false, none, none⟩
      (by simp [answer, serve_complete b nofun, guardThen, known])
  | store b | fence b =>
    exact go ⟨0, false, none, none⟩ (by simp [answer, serve_complete b nofun])
  | @readMsr _ a => exact go ⟨0, false, none, a⟩ (by simp [answer, answerPlatform, guardThen, *])
  | _ => exact go ⟨0, false, none, none⟩ rfl

theorem Thread.isAbsent_iff {x : Thread I κ} : x.isAbsent = true ↔ x = .absent := by
  cases x <;> simp [isAbsent]

theorem answerKernel_sound {x q a e t} (b : answerKernel h K s i x q = some (a, e, t)) :
    KernelAnswer h K s i q a e t := by
  cases q <;> simp only [answerKernel, bind, pure, Option.bind_eq_some_iff, provided_some,
    Option.some.injEq, Prod.mk.injEq] at b
  case choose => obtain ⟨_, _, ok, rfl, rfl, rfl⟩ := b; exact .choose ok
  case load =>
    obtain ⟨_, b, rfl, rfl, rfl⟩ := b
    obtain ⟨_, ready, current⟩ := serve_sound b
    exact .load (.load _ ready current)
  case store => obtain ⟨_, b, _, rfl, rfl⟩ := b; exact .store (serve_sound b)
  case rmw => obtain ⟨_, b, rfl, rfl, rfl⟩ := b; exact .rmw (serve_sound b)
  case drain => obtain ⟨b, _, rfl, rfl⟩ := b; exact .drain b
  case drainOther => obtain ⟨b, _, rfl, rfl⟩ := b; exact .drainOther b
  case flushCode => obtain ⟨b, _, rfl, rfl⟩ := b; exact .flushCode b
  case block => obtain ⟨b, _, rfl, rfl⟩ := b; exact .wake b
  case spawn admit _ _ =>
    cases admitted : admit s.threads.length s.kernel <;> rw [admitted] at b <;> cases b
    · exact .noSpawn admitted
    · exact .spawn ⟨rfl, admitted⟩
  case exec => cases b
  case fork child =>
    split at b
    next inModel =>
      cases admitted : child.join s.threads.length s.kernel <;> rw [admitted] at b
      · cases b; exact .noFork inModel admitted
      · obtain ⟨pinned, ⟨⟩⟩ := provided_some.1 b
        exact .fork _ inModel ⟨rfl, admitted⟩ pinned
    next outside => cases b; exact .forkOutside (Bool.eq_false_iff.2 outside)
  case receive q _ _ =>
    cases reply : x.reply q <;> simp only [reply] at b
    · obtain ⟨ready, ⟨⟩⟩ := provided_some.1 b; exact .noReply ready
    · obtain ⟨_, admitted, ⟨⟩⟩ := Option.map_eq_some_iff.1 b; exact .receive admitted
  case getModify | pinRead | pinLoose | peek =>
    obtain ⟨rfl, rfl, rfl⟩ := b; constructor
  all_goals obtain ⟨_, rfl, rfl⟩ := b; constructor

theorem fill_sound {pins pieces q k} (b : copyOut K s i pins pieces q k = some t) :
    KernelStep h K s i pins (.ask q k) none t := by
  cases q with
  | store =>
    obtain ⟨ok, rfl⟩ := provided_some.1 b
    exact .copyOut _ rfl (Bool.and_eq_true_iff.1 ok).1 (Bool.and_eq_true_iff.1 ok).2
  | _ => cases b

theorem work_sound {pins x rest e} (b : kernelStep h K s i pins x rest = some (e, t)) :
    KernelStep h K s i pins rest e t := by
  cases rest with
  | ret => cases b; exact .resume
  | exit x =>
    cases x with
    | thread last =>
      obtain ⟨ok, ⟨⟩⟩ := provided_some.1 b
      cases over : (last s.kernel).status
      · exact .endThread over (by simpa [over] using ok)
      · exact .endAll over
    | fail | unmodelled => cases b
  | ask =>
    rw [kernelStep] at b
    split at b <;> obtain ⟨_, ok, ⟨⟩⟩ := Option.bind_eq_some_iff.1 b
    · exact fill_sound ok
    · exact .answer (answerKernel_sound ok)

theorem answerKernel_complete {q a e t'} (b : KernelAnswer h K s i q a e t')
    (stays : ∀ g x, q ≠ .exec g x) :
    ∃ x, x.pieces = none ∧ answerKernel h K s i x q = some (a, e, t') := by
  cases b with
  | @choose y a ok =>
    classical
    exact ⟨⟨fun z => if e : y = z then some (e ▸ a) else none, 0, fun _ => none, none, []⟩,
      rfl, by simp [answerKernel, guardThen, ok]⟩
  | @load _ _ v b | @rmw _ _ v _ b =>
    exact ⟨⟨fun _ => none, v.toNat, fun _ => none, none, []⟩, rfl,
      by simp [answerKernel, serve_complete b nofun]⟩
  | store b =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl,
      by simp [answerKernel, serve_complete b nofun]⟩
  | drain b | drainOther b | flushCode b | wake b | noReply b =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, provided_some.2 ⟨b, rfl⟩⟩
  | noSpawn b =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, by simp only [answerKernel, b, spawn]⟩
  | noFork inModel b =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl,
      by simp only [answerKernel, b, fork, inModel, if_true]⟩
  | fork junk inModel can pinned =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, junk⟩, rfl, by
      simp only [answerKernel, fork, guardThen, ← can.1, can.2, inModel, pinned]
      rfl⟩
  | pinLoose junk => exact ⟨⟨fun _ => none, 0, fun _ => none, none, junk⟩, rfl, rfl⟩
  | exec => exact (stays _ _ rfl).elim
  | forkOutside b =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, by simp [answerKernel, b]⟩
  | spawn can =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl,
      by simp only [answerKernel, spawn, ← can.1, can.2]⟩
  | @receive q _ _ a _ admitted =>
    classical
    exact ⟨⟨fun _ => none, 0, fun y => if e : q = y then some (e ▸ a) else none, none, []⟩,
      rfl,
      by simp [answerKernel, admitted]⟩
  | _ => exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl, rfl⟩

theorem work_complete {pins rest e} (b : KernelStep h K s i pins rest e t)
    (stays : ∀ g x k, rest ≠ .ask (.exec g x) k) :
    ∃ x, kernelStep h K s i pins x rest = some (e, t) := by
  cases b with
  | resume => exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, rfl⟩
  | endThread | endAll =>
    exact ⟨⟨fun _ => none, 0, fun _ => none, none, []⟩, by simp [kernelStep, guardThen, *]⟩
  | answer b =>
    obtain ⟨x, whole, b⟩ := answerKernel_complete b fun g _ e => by subst e; exact stays _ _ _ rfl
    exact ⟨x, by simp [kernelStep, whole, b]⟩
  | copyOut pieces target copy same =>
    subst target
    exact ⟨⟨fun _ => none, 0, fun _ => none, pieces, []⟩, by simp
      [kernelStep, copyOut, guardThen, copy, same]⟩

theorem exec_step {pins g x k e} (b : KernelStep h K s i pins (.ask (.exec g x) k) e t) :
    ∃ y, K.Loads s.kernel i g y ∧ s.mem.drained (.processor i) ∧ e = some (.notice i x) ∧
      t = (s.afterExec i y).setThread i (.inKernel pins (k y.regs)) := by
  generalize all : KernelProg.ask (.exec g x) k = rest at b
  cases b with
  | answer b =>
    cases b <;> cases all
    exact ⟨_, ‹_›, ‹_›, rfl, rfl⟩
  | _ => cases all

theorem execute_sound {r d x rest l} (running : s.threads.get i = .running r d rest)
    (e : execute h K s i r d x rest = some (l, t)) : Step isa h K s l t := by
  unfold execute at e
  split at e
  next r =>
    cases e
    cases mode : r.inUserMode
    · exact .user running (.syscall mode)
    · exact .user running (.commit mode)
  next => cases e; cases d <;> exact .user running (by constructor)
  next => cases e
  next => cases e; exact .user running (.sample (x := .tsc) _)
  next => cases e; exact .user running (.sample (x := .random) _)
  next =>
    obtain ⟨_, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    exact .user running (.answer (answer_sound b))

theorem next_sound {a l} (offered : a.Valid h K s) (e : next isa h K s a = some (l, t)) :
    Step isa h K s l t := by
  cases a <;> simp only [next, bind, pure, Option.bind_eq_some_iff, provided_some] at e
  case propagate k => obtain ⟨_, b, ⟨⟩⟩ := e; exact .memory (internal_iff.2 ⟨k, .inl b⟩)
  case repeatStore k => obtain ⟨_, b, ⟨⟩⟩ := e; exact .memory (internal_iff.2 ⟨k, .inr b⟩)
  case prefetch => obtain ⟨_, code, allowed, ⟨⟩⟩ := e; exact .prefetch _ _ allowed code
  case forget => cases e; exact .forget _
  case act =>
    obtain ⟨_, found, ok, ⟨⟩⟩ := e
    exact .act (List.mem_of_getElem? found) (by simp_all) (Bool.and_eq_true_iff.1 ok).2 _
  case contest =>
    obtain ⟨ok, ⟨⟩⟩ := e
    exact .contest _ (bne_iff_ne.1 (Bool.and_eq_true_iff.1 ok).1) (Bool.and_eq_true_iff.1 ok).2
  case reread => obtain ⟨_, ok, ⟨⟩⟩ := e; exact .reread _ _ ok
  case stutter => cases e; exact .stutter
  all_goals split at e <;> try contradiction
  next now => cases e; exact .user now (.start (r := ⟨_, _, _⟩) _ offered.1 offered.2)
  next now => exact execute_sound now e
  next now => cases e; exact .user now (.pageFault _)
  next now => cases e; exact .user now (.answer (.unpromised (offered _ _ _ _ _ now)))
  next now =>
    obtain ⟨_, b, ⟨⟩⟩ := Option.bind_eq_some_iff.1 e
    exact .user now (.answer (.load _ offered (serve_sound b)))
  next now => cases e; exact .user now .interrupt
  next now => obtain ⟨due, ⟨⟩⟩ := provided_some.1 e; exact .user now (.signal due)
  next now =>
    obtain ⟨_, b, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨unfenced, ⟨⟩⟩ := provided_some.1 e
    exact .kernel now (work_sound b) (Bool.not_eq_true' _ ▸ unfenced)
  next now =>
    obtain ⟨drained, ⟨⟩⟩ := provided_some.1 e
    exact .kernel now (.answer (.exec _ (offered _ _ _ _ now) drained))
      (by simp [Memory.fenced, List.isEmpty_iff.1 drained])

theorem next_complete {l} (step : Step isa h K s l t) :
    ∃ a, a.Valid h K s ∧ next isa h K s a = some (l, t) := by
  cases step with
  | @user i _ _ _ _ now step =>
    cases step with
    | start j mode settled => exact ⟨.start i j _ _, ⟨mode, settled⟩, by rw [next, now]; rfl⟩
    | answer b => exact answer_complete now b
    | @sample _ _ x _ a =>
      cases x
      · exact ⟨.execute i ⟨a, false, none, none⟩, trivial, by rw [next, now]; rfl⟩
      · exact ⟨.execute i ⟨0, false, none, a⟩, trivial, by rw [next, now]; rfl⟩
    | pageFault cause => exact ⟨.pageFault i cause, trivial, by rw [next, now]; rfl⟩
    | commit | syscall | fault | delayedFault =>
      exact ⟨.execute i ⟨0, false, none, none⟩, trivial,
        by simp [next, execute, UserMachine.setThread, UserMachine.seenBy, *]⟩
    | interrupt => exact ⟨.interrupt i, trivial, by rw [next, now]; rfl⟩
    | signal due => exact ⟨.signal i, trivial, by rw [next, now, due]; rfl⟩
  | @act a _ found _ _ hit =>
    have ⟨k, _⟩ := List.getElem?_of_mem found
    exact ⟨.act a k hit, trivial, by simp [next, guardThen, *]⟩
  | @contest i j a other race =>
    exact ⟨.contest i j a, trivial, by rw [next, race, bne_iff_ne.2 other]; rfl⟩
  | reread i junk disturbed => exact ⟨.reread i junk, trivial, by rw [next, disturbed]; rfl⟩
  | @kernel i _ rest _ _ now b unfenced =>
    by_cases leaves : ∃ g x k, rest = .ask (.exec g x) k
    · obtain ⟨g, x, k, rfl⟩ := leaves
      obtain ⟨y, loads, drained, rfl, rfl⟩ := exec_step b
      exact ⟨.exec i y, fun _ _ _ _ e => by cases now.symm.trans e; exact loads,
        by rw [next, now, show s.mem.drained _ = true from drained]; rfl⟩
    · obtain ⟨x, b⟩ := work_complete b fun g x k e => leaves ⟨g, x, k, e⟩
      exact ⟨.kernel i x, trivial, by simp [next, guardThen, *]⟩
  | @memory a _ b =>
    obtain ⟨k, b | b⟩ := internal_iff.1 b
    · exact ⟨.propagate a k, trivial, by simp [next, b]⟩
    · exact ⟨.repeatStore a k, trivial, by simp [next, b]⟩
  | @prefetch i la => exact ⟨.prefetch i la, trivial, by simp [next, guardThen, *]⟩
  | forget i => exact ⟨.forget i, trivial, rfl⟩
  | stutter => exact ⟨.stutter, trivial, rfl⟩

theorem userInterpreterExact : Theorems.UserInterpreterExact :=
  fun _ _ _ _ _ _ _ _ _ _ => ⟨next_complete, fun ⟨_, offered, e⟩ => next_sound offered e⟩

end X86.User
