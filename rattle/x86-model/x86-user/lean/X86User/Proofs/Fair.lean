-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Schedule
public import X86User.Proofs.Lent
public import X86User.Proofs.Interp
public import X86User.Theorems

/-! The fair run goes to the given state. It then serves threads, queues and the world in turn. -/

@[expose] public section
namespace X86.User
open Schedule
variable {I : Interface} {κ ω : Type} (isa : Isa) (h : UserConfig) (K : Kernel I κ)
    (W : World I ω) (start : Closed I κ ω)

abbrev Duty (I : Interface) (κ ω : Type) :=
  Closed I κ ω → Closed.Label → Closed I κ ω → Prop

def Runs (i : Nat) : Duty I κ ω := fun s l _ => l.1 = .commit i ∨ s.blocked K W i = true

def Drains (a : Agent Nat) : Duty I κ ω :=
  fun s _ t => t.mem.ordered a = (s.mem.ordered a).drop 1

def Alerts (i : Nat) : Duty I κ ω := fun s l _ =>
  l.1 = .signal i ∨ K.signalPending (s.seenBy K i).kernel i = false ∨ s.blocked K W i = true

def Pays (task : Nat) : Duty I κ ω := fun s l _ =>
  l.2 = some task ∨ W.willMove s.world task = false ∨ s.status.isSome = true

def Obligation (k : Nat) : Duty I κ ω := fun s l t =>
  match k % 4 with
  | 0 => Runs K W (k / 4) s l t
  | 1 => Drains (.processor (k / 4)) s l t
  | 2 => Alerts K W (k / 4) s l t
  | _ => Pays W (k / 4) s l t

/-- If `s` is reached, steps lead from it to a step that meets `O`. -/
def Leads (O : Duty I κ ω) (s : Closed I κ ω) : Prop :=
  ∀ reached, Reach (σ := Subtype (Reachable isa h K W start))
    (fun s l t => s.1.Step isa h K W l t.1) (fun s l t => O s.1 l t.1) ⟨s, reached⟩

def Visits (goal s : Closed I κ ω) : Prop := ∃ r : Run isa h K W s, r.Fair ∧ ∃ k, r.state k = goal

variable {isa h K W start} {O : Duty I κ ω} {s t : Closed I κ ω} {l : Closed.Label}
    {i : Nat}

theorem Leads.now (step : Closed.Step isa h K W s l t) (o : O s l t) : Leads isa h K W start O s :=
  fun reached => .now (t := ⟨t, .step reached step⟩) step o

theorem Leads.idle (o : O s ⟨.background, none⟩ s) : Leads isa h K W start O s :=
  .now (.ofMachine .stutter) o

theorem Leads.later (step : Closed.Step isa h K W s l t) (go : Leads isa h K W start O t) :
    Leads isa h K W start O s :=
  fun reached => Reach.later step (go (.step reached step))

theorem Leads.covered {x} (safe : Defined isa h K W start) (e : s.threads.get i = x)
    (go : x.Modelled K (s.seenBy K i).kernel i → Leads isa h K W start O s) :
    Leads isa h K W start O s :=
  fun reached => go (e ▸ (safe s reached).machine.threads i) reached

theorem Leads.drained (a : Nat)
    (go : ∀ m : Memory Nat, m.buffer.get (.processor a) = [] →
      Leads isa h K W start O { s with mem := m }) :
    Leads isa h K W start O s := by
  generalize e : s.mem.buffer.get (.processor a) = q
  induction q generalizing s with
  | nil => exact go _ e
  | cons x q ih =>
    exact .later (.ofMachine (.memory (.propagate [] x q e rfl)))
      (ih go (by simp [Memory.setBuffer, Table.get_set']))

theorem drains {a} : Leads isa h K W start (Drains (.processor a)) s :=
  .drained a fun _ empty => .idle (by simp [Drains, Memory.ordered, empty])

theorem serves_load {s : UserMachine I κ} {loc : Loc} {w}
    (empty : s.mem.buffer.get (.processor i) = [])
    (size : w = 8 * loc.length) :
    s.Serves h i (.load (loc.place ((s.mem.view (.processor i)).read w loc))) s.mem :=
  .load _ (by simp [Memory.canLoad, Memory.fenced, Memory.pending, forwardsWhole, empty])
    ((Contents.holds_place size).2 rfl)

theorem unfenced {m : Memory Nat} {a} (empty : m.buffer.get a = []) : m.fenced a = false := by
  simp [Memory.fenced, empty]

theorem faults {r d x} (e : s.threads.get i = .running r d (.exit (.raise x))) :
    ∃ l, s.Step isa h K W l { s with
      machine := s.setThread i (.inKernel .empty (K.enter i r.user (.fault x))) } := by
  cases d <;> exact ⟨_, .ofMachine (.user e (by constructor))⟩

variable (isa h K W start O i) in
def LeadsFrom (x : Thread I κ) : Prop := ∀ s, s.threads.get i = x → Leads isa h K W start O s

theorem alerts_ready {u} : LeadsFrom isa h K W start (Alerts K W i) i (.ready u) := by
  intro s e
  cases due : K.signalPending (s.seenBy K i).kernel i
  · exact .idle (.inr (.inl due))
  · exact .now (.ofMachine (.user e (.signal due))) (.inl rfl)

theorem Linux.answerExists : Theorems.AnswerExists
  | .chance _ => ⟨false, rfl⟩
  | .errno usual _ => ⟨usual, by simp [KernelChoice.allows]⟩
  | .anyErrno => ⟨1, rfl⟩
  | .verdict .. => ⟨.allow 0, rfl⟩
  | .upTo _ | .cpu _ | .index _ => ⟨0, by simp [KernelChoice.allows]⟩
  | .uid => ⟨0#32, rfl⟩
  | .retries => ⟨0, rfl⟩
  | .growth _ => ⟨[], rfl⟩
  | .faultCode _ => ⟨0#64, rfl⟩
  | .bits w => ⟨Bits.ofNat w 0, rfl⟩
  | .bytes size => ⟨List.replicate size 0#8, by simp [KernelChoice.allows]⟩

variable (isa h K W start O i) in
def Stays (pins : Pins) (rest : KernelProg I κ UserRegs) : Prop :=
  ∀ {s t : Closed I κ ω} {e}, KernelStep h K (s.seenBy K i) i pins rest e t.machine →
    s.Step isa h K W ⟨.progress i, none⟩ t → Leads isa h K W start O s

theorem Stays.silent {pins rest p} (go : Stays isa h K W start O i pins rest)
    (e : s.threads.get i = .inKernel pins rest) (empty : s.mem.buffer.get (.processor i) = [])
    (x : KernelStep h K (s.seenBy K i) i pins rest none p) : Leads isa h K W start O s :=
  go (t := { s with machine := p }) x (.ofMachine (.kernel e x (unfenced empty)))

theorem awaits {pins} {k : Unit → KernelProg I κ UserRegs} (j : Nat)
    (empty : s.mem.buffer.get (.processor i) = [])
    (e : s.threads.get i = .inKernel pins (.ask (.drainOther j) k))
    (still : (s.threads.get j).isRunning = false)
    (go : Stays isa h K W start O i pins (.ask (.drainOther j) k)) :
    Leads isa h K W start O s := by
  generalize held : s.mem.buffer.get (.processor j) = q
  induction q generalizing s with
  | nil =>
    refine go.silent e empty (.answer (.drainOther ?_))
    simp [UserMachine.drained, Memory.drained, UserMachine.seenBy, *]
  | cons x q ih =>
    have other : i ≠ j := fun same => nomatch (same ▸ empty).symm.trans held
    refine .later (.ofMachine (.memory (.propagate [] x q held rfl))) (ih ?_ e still ?_) <;>
      simp [Memory.setBuffer, Memory.land, Memory.overwrite, Table.get_set', *]

variable (safe : Defined isa h K W start)
include safe

theorem samples {r d} (x : SampleSource) {k}
    (e : s.threads.get i = .running r d (.ask (.platform x.req) k))
    (next : ∀ {a r' t}, s.Step isa h K W ⟨.progress i, none⟩ t →
      t.threads = s.threads.set i (.running r' d (k a)) → Leads isa h K W start O s) :
    Leads isa h K W start O s := fun reached =>
  have ⟨_, _, replies⟩ := (safe s reached).promises.samples _ _ _ _ _ e
  next (.sync (.user e (.sample _)) (.sample replies)) rfl reached

theorem answers {r d q k} (empty : s.mem.buffer.get (.processor i) = [])
    (e : s.threads.get i = .running r d (.ask q k))
    (next : ∀ {a r' t}, s.Step isa h K W ⟨.progress i, none⟩ t →
      t.threads = s.threads.set i (.running r' d (k a)) → Leads isa h K W start O s) :
    Leads isa h K W start O s := by
  have go {a r' m} (x : UserAnswer h K (s.seenBy K i) i r q a r' m) :=
    next (.ofMachine (.user e (.answer x))) rfl
  have drained := Memory.drained_iff.2 empty
  cases q with
  | any => exact go (.any (Nat.zero_le _))
  | choice => exact go (.choice (Policy.admits_pick _ false))
  | translate => exact go .translate
  | fetch a => exact go (.fetch (.fetch a))
  | load => exact go (.exact (serves_load empty rfl))
  | store => exact go (.store (.store ..))
  | rmw who =>
    exact go (.update (.rmw _ _ (by cases who <;> simp [Memory.canRmw, UserMachine.seenBy, drained])
      (Loc.oldBytes_change .. ▸ (Contents.holds_place rfl).2 rfl)))
  | fence f =>
    cases f <;> exact go (.fence (by constructor <;> simp [Memory.fenced, UserMachine.seenBy, *]))
  | persist => exact go .persist
  | changeTlb => exact go .changeTlb
  | readApic | writeApic | translatePhysical | virt => exact .covered safe e nofun
  | platform q =>
    cases q with
    | readMsr x =>
      refine go (.readMsr (v := (h.fixedMsr x).map (·.value)) ?_)
      unfold UserConfig.admitsMsr
      cases h.fixedMsr x <;> simp
    | random => exact samples safe .random e next
    | clock => exact samples safe .tsc e next
    | _ => exact .covered safe e nofun

/-- Thread `j` ends its instruction while thread `i` waits in the kernel. -/
theorem settles {j pins call} (go : ∀ t, t.threads.get i = .inKernel pins call →
      (t.threads.get j).isRunning = false → Leads isa h K W start O t)
    (e : s.threads.get i = .inKernel pins call) : Leads isa h K W start O s := by
  rcases held : s.threads.get j with _ | _ | ⟨r, _, rest⟩ | _ <;>
    try exact go s e (congrArg _ held)
  have other : i ≠ j := fun same => nomatch (same ▸ e).symm.trans held
  have kept {s : Closed I κ ω} {x} (e : s.threads.get i = .inKernel pins call) :
      (s.threads.set j x).get i = .inKernel pins call :=
    ((Threads.get_set' ..).trans (if_neg other)).trans e
  induction rest generalizing s r with
  | ret u =>
    cases user : u.inUserMode
    · exact .later (.ofMachine (.user held (.syscall user)))
        (go _ (kept e) (congrArg _ (s.get_set ..)))
    · exact .later (.ofMachine (.user held (.commit user)))
        (go _ (kept e) (congrArg _ (s.get_set ..)))
  | exit x =>
    cases x with
    | raise =>
      exact (faults held).elim fun _ x => .later x (go _ (kept e) (congrArg _ (s.get_set ..)))
    | _ => exact .covered safe held nofun
  | ask _ _ ih =>
    exact .drained j fun m empty => answers safe empty held fun x y =>
      .later x (ih _ (y ▸ kept e) _ (y ▸ Threads.get_set_self ..))

theorem stays {pins rest} (empty : s.mem.buffer.get (.processor i) = [])
    (e : s.threads.get i = .inKernel pins rest)
    (waits : s.blocked K W i = true → O s ⟨.background, none⟩ s)
    (next : Stays isa h K W start O i pins rest) : Leads isa h K W start O s := by
  have go {p} := next.silent (p := p) e empty
  have size {x : Buffer} {space b} (granted : (x.accessible space && true && b) = true) :=
    Buffer.size_loc (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 granted).1).1
  have meet {y p w} (x : KernelStep h K (s.seenBy K i) i pins rest (some y) p) heard :=
    next (t := ⟨p, w, _⟩) x (.sync (.kernel e x (unfenced empty)) heard)
  cases rest with
  | ret => exact go .resume
  | exit x =>
    cases x with
    | thread last =>
      have ⟨_, x⟩ : ∃ p, KernelStep h K (s.seenBy K i) i pins (.exit (.thread last))
          ((last (s.seenBy K i).kernel).notice.map (.notice i)) p := by
        cases over : (last (s.seenBy K i).kernel).status
        · exact ⟨_, .endThread over (Memory.drained_iff.2 empty)⟩
        · exact ⟨_, .endAll over⟩
      cases notice : (last (s.seenBy K i).kernel).notice <;> rw [notice] at x
      · exact go x
      · exact meet x .notice
    | fail | unmodelled => exact .covered safe e nofun
  | ask q k =>
    cases q with
    | choose => exact .covered safe e fun ⟨⟨_, allowed⟩, _⟩ => go (.answer (.choose allowed))
    | scanNonzero => exact go (.answer .scanNonzero)
    | getModify => exact go (.answer .getModify)
    | pinRead => exact go (.answer .pinRead)
    | peek => exact go (.answer .peek)
    | pin => exact go (.answer .pin)
    | pinLoose => exact go (.answer (.pinLoose []))
    | unpin => exact go (.answer .unpin)
    | load =>
      exact .covered safe e fun granted => go (.answer (.load (serves_load empty
        (size granted ▸ rfl))))
    | store => exact go (.answer (.store (.store ..)))
    | rmw =>
      exact .covered safe e fun granted => go (.answer (.rmw (.rmw _ _
        (Memory.drained_iff.2 empty) (Loc.oldBytes_change .. ▸ (Contents.holds_place
          (congrArg (8 * ·) (size granted).symm)).2 rfl))))
    | drain => exact go (.answer (.drain (Memory.drained_iff.2 empty)))
    | flushCode => exact go (.answer (.flushCode (Memory.drained_iff.2 empty)))
    | drainOther j =>
      exact settles safe (j := j) (fun _ e still => .drained i
        fun _ empty => awaits j empty e still next) e
    | block ready =>
      cases released : ready (s.seenBy K i).kernel
      · exact .idle (waits (by simp [Closed.blocked, e, released]))
      · exact go (.answer (.wake released))
    | spawn _ admit =>
      cases admitted : admit s.threads.length (s.seenBy K i).kernel
      · exact go (.answer (.noSpawn admitted))
      · exact meet (.answer (.spawn ⟨rfl, admitted⟩)) .notice
    | fork child =>
      cases inModel : child.inModel
      · exact meet (.answer (.forkOutside inModel)) .notice
      · cases admitted : child.join s.threads.length (s.seenBy K i).kernel
        · exact go (.answer (.noFork inModel admitted))
        · exact meet (.answer (.fork [] inModel ⟨rfl, admitted⟩ rfl)) .notice
    | exec =>
      exact .covered safe e fun ⟨⟨y, loads⟩, _⟩ =>
        meet (.answer (.exec y loads (List.isEmpty_iff.2 empty))) .notice
    | notify => exact meet (.answer .notify) .notice
    | send => exact meet (.answer .send) .request
    | receive q _ ready =>
      cases released : ready (s.seenBy K i).kernel
      case true => exact go (.answer (.noReply released))
      cases due : W.willReply s.world i q
      · exact .idle (waits (by simp [Closed.blocked, e, released, due]))
      · intro reached
        obtain ⟨_, _, _, admitted, allowed⟩ :=
          (safe s reached).promises.replies _ _ _ _ _ _ e released due
        exact meet (.answer (.receive admitted)) (.reply allowed) reached

theorem runs_running (rest : Prog Regs) :
    ∀ r, LeadsFrom isa h K W start (Runs K W i) i (.running r false rest) := by
  induction rest with
  | ret r =>
    intro _ s e
    cases user : r.inUserMode
    · exact .now (.ofMachine (.user e (.syscall user))) (.inl rfl)
    · exact .now (.ofMachine (.user e (.commit user))) (.inl rfl)
  | exit x =>
    cases x with
    | raise => exact fun _ s e => .now (.ofMachine (.user e .fault)) (.inl rfl)
    | _ => exact fun _ _ e => .covered safe e nofun
  | ask _ _ ih =>
    exact fun _ s e => .drained i fun m empty => answers safe empty e fun x y =>
      .later x (ih _ _ _ (y ▸ Threads.get_set_self ..))

theorem runs_ready {u} : LeadsFrom isa h K W start (Runs K W i) i (.ready u) := fun s e =>
  .later (.ofMachine (.user e (.start (r := ⟨u, _, .initial⟩) 0 (h.threadMode 0 _) rfl)))
    (runs_running safe _ _ _ (s.get_set ..))

/-- The thread gets blocked or ready. -/
theorem rests (waits : ∀ s, s.blocked K W i = true → O s ⟨.background, none⟩ s)
    (ready : ∀ u, LeadsFrom isa h K W start O i (.ready u)) : Leads isa h K W start O s := by
  have absent : LeadsFrom isa h K W start O i .absent :=
    fun _ e => .idle (waits _ (by simp [Closed.blocked, e]))
  have kernel (rest : KernelProg I κ UserRegs) :
      ∀ pins, LeadsFrom isa h K W start O i (.inKernel pins rest) := by
    induction rest
    all_goals
      refine fun _ s e => .drained i fun m empty => ?_
      refine stays safe empty e (waits _) fun {_ t _} x step =>
        .later step ((?_ : LeadsFrom _ _ _ _ _ _ i _) t rfl)
      generalize t.machine = p at x
      cases x <;> simp only [UserMachine.get_set, Threads.get_nil, *]
  rcases e : s.threads.get i with _ | _ | ⟨r, _, rest⟩ | _
  · exact absent _ e
  · exact ready _ _ e
  · induction rest generalizing s r with
    | ret u =>
      cases user : u.inUserMode
      · exact .later (.ofMachine (.user e (.syscall user))) (kernel _ _ _ (s.get_set ..))
      · exact .later (.ofMachine (.user e (.commit user))) (ready _ _ (s.get_set ..))
    | exit x =>
      cases x with
      | raise => exact (faults e).elim fun _ x => .later x (kernel _ _ _ (s.get_set ..))
      | _ => exact .covered safe e nofun
    | ask _ _ ih =>
      exact .drained i fun m empty => answers safe empty e fun x y =>
        .later x (ih _ _ (y ▸ Threads.get_set_self ..))
  · exact kernel _ _ _ e

theorem pays {task} : Leads isa h K W start (Pays W task) s := by
  cases owes : W.willMove s.world task
  · exact .idle (.inr (.inl owes))
  cases alive : s.status
  · intro reached
    obtain ⟨_ | _, _, moves, admits⟩ := (safe s reached).promises.acts _ alive owes
    · exact Leads.now (.ofWorld alive (.internal moves)) (.inl rfl) reached
    · have ⟨_, found⟩ := UserMachine.next_of_accepts admits
      exact Leads.now (.sync (.act found alive admits []) (.act moves)) (.inl rfl) reached
  · exact .idle (.inr (.inr (congrArg Option.isSome alive)))

theorem obliges {k} : Leads isa h K W start (Obligation K W k) s := by
  unfold Obligation
  rcases k % 4 with _ | _ | _ | _
  · exact rests safe (fun _ => .inr) fun _ => runs_ready safe
  · exact drains
  · exact rests safe (fun _ => .inr ∘ .inr) fun _ => alerts_ready
  · exact pays safe

theorem visits_self (reached : Reachable isa h K W start s) : Visits isa h K W s s := by
  obtain ⟨state, move, first, step, meets⟩ :=
    exists_run _ (fun k t => obliges safe (k := k) t.2) ⟨s, reached⟩
  have index : ∀ j d, d < 4 → (4 * j + d) / 4 = j ∧ (4 * j + d) % 4 = d := by omega
  refine ⟨⟨⟨(state · |>.1), move, step⟩, congrArg (·.1) first⟩,
    ⟨fun i t => ?_, fun a t => ?_, fun k t => ?_, fun i t => ?_⟩, 0, congrArg (·.1) first⟩
  · simpa [Obligation, Runs, index] using meets (4 * i + 0) t
  · simpa [Obligation, Drains, index] using meets (4 * a + 1) t
  · simpa [Obligation, Pays, index] using meets (4 * k + 3) t
  · simpa [Obligation, Alerts, index] using meets (4 * i + 2) t

omit safe

def Run.cons (step : Closed.Step isa h K W s l t) (r : Run isa h K W t) : Run isa h K W s where
  state
    | 0 => s
    | u + 1 => r.state u
  label
    | 0 => l
    | u + 1 => r.label u
  first := rfl
  step
    | 0 => by simpa [r.first] using step
    | u + 1 => r.step u

theorem Run.fair_cons (step : Closed.Step isa h K W s l t) {r : Run isa h K W t} (fair : r.Fair) :
    (r.cons step).Fair where
  runs i t :=
    have ⟨u, later, turn⟩ := fair.runs i t
    ⟨u + 1, .step later, turn⟩
  drains a t :=
    have ⟨u, later, turn⟩ := fair.drains a t
    ⟨u + 1, .step later, turn⟩
  moves k t :=
    have ⟨u, later, turn⟩ := fair.moves k t
    ⟨u + 1, .step later, turn⟩
  delivers i t :=
    have ⟨u, later, turn⟩ := fair.delivers i t
    ⟨u + 1, .step later, turn⟩

theorem Visits.from_start {goal} (reached : Reachable isa h K W start s)
    (visits : Visits isa h K W goal s) :
    Visits isa h K W goal start := by
  induction reached with
  | start => exact visits
  | step _ step ih =>
    have ⟨r, fair, k, there⟩ := visits
    exact ih ⟨r.cons step, Run.fair_cons step fair, k + 1, there⟩

theorem fair_extends {ls} (steps : Lts.Steps (Closed.Step isa h K W) s ls t)
    (safe : Defined isa h K W start) (reached : Reachable isa h K W start s) :
    ∃ r : Run isa h K W s,
      r.state ls.length = t ∧ (List.range ls.length).map r.label = ls ∧ r.Fair := by
  induction steps with
  | nil => exact have ⟨r, fair, _⟩ := visits_self safe reached; ⟨r, r.first, rfl, fair⟩
  | cons step _ ih =>
    have ⟨r, last, labels, fair⟩ := ih (reached.step step)
    refine ⟨r.cons step, last, ?_, Run.fair_cons step fair⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg _ labels

theorem fairRunExists : Theorems.FairRunExists :=
  fun _ _ _ _ _ _ _ _ _ safe reached => (visits_self safe reached).from_start reached

end X86.User
