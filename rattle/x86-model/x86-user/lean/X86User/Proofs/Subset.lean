-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Subset
public import X86User.Proofs.Lent
public import X86User.Theorems

/-! `SubsetSuffices`. A `Defined` process with fewer instructions follows one with more. -/

@[expose] public section
namespace X86.User
namespace Subset

variable {I : Interface} {κ ω : Type} {small large : Isa} {h : UserConfig}
    {K : Kernel I κ} {W : World I ω}

section
variable {B : Closed I κ ω → Closed I κ ω → Prop} {s : Closed I κ ω}

variable (small large h K W B) in
/-- While it is modelled, `small` follows each step of `large`. -/
structure Mimics : Prop where
  refl : ∀ s, B s s
  step : ∀ {l s s' t}, Closed.Step large h K W s l s' → B t s → t.Modelled K W →
    ∃ t', t.Step small h K W l t' ∧ B t' s'
  covered : ∀ {s t}, B t s → t.Modelled K W → s.Modelled K W
  fair : ∀ {f g label}, (∀ k, B (f k) (g k)) → Closed.Fair K W g label → Closed.Fair K W f label

theorem Mimics.reaches {u} (m : Mimics small large h K W B) (safe : Defined small h K W s)
    (y : Reachable large h K W s u) : ∃ t, Reachable small h K W s t ∧ B t u := by
  induction y with
  | start => exact ⟨s, .start, m.refl s⟩
  | step _ y ih =>
    have ⟨t, r, b⟩ := ih
    have ⟨_, y, b⟩ := m.step y b (safe t r)
    exact ⟨_, .step r y, b⟩

theorem Mimics.follows {R} (m : Mimics small large h K W B) (alike : ∀ {s t}, B t s → R t s)
    (safe : Defined small h K W s) :
    Defined large h K W s ∧ Closed.Simulates small h K W s large R := by
  refine ⟨fun u r => ?_, fun u r => (m.reaches safe r).imp fun _ => .imp_right alike, fun r => ?_⟩
  · have ⟨t, r, b⟩ := m.reaches safe r
    exact m.covered b (safe t r)
  · let At k := { t // Reachable small h K W s t ∧ B t (r.state k) }
    have next k (t : At k) := m.step (r.step k) t.2.2 (safe _ t.2.1)
    let state : ∀ k, At k := Nat.rec ⟨s, .start, r.first.symm ▸ m.refl s⟩
      fun k t => ⟨_, .step t.2.1 (next k t).choose_spec.1, (next k t).choose_spec.2⟩
    exact ⟨⟨⟨fun k => (state k).1, r.label, fun k => (next k (state k)).choose_spec.1⟩, rfl⟩,
      rfl, fun k => alike (state k).2.2, m.fair fun k => (state k).2.2⟩

end

inductive Under : Thread I κ → Thread I κ → Prop
  | refl (t) : Under t t
  | running {r d} {t u : Prog Regs} (rest : t.Below u) : Under (.running r d t) (.running r d u)

structure AllUnder (x y : Threads I κ) : Prop where
  length : x.length = y.length
  each : ∀ i, Under (x.get i) (y.get i)

def Below (t s : UserMachine I κ) : Prop := ∃ x, t = { s with threads := x } ∧ AllUnder x s.threads

def busy : Thread I κ → Bool
  | .running .. => true
  | _ => false

theorem Under.pins {t u : Thread I κ} (b : Under t u) : t.pinned = u.pinned := by cases b <;> rfl

theorem Under.absent {t u : Thread I κ} (b : Under t u) : t.isAbsent = u.isAbsent := by
  cases b <;> rfl

theorem Under.runs {t u : Thread I κ} (b : Under t u) : t.isRunning = u.isRunning := by
  cases b <;> rfl

theorem Under.lent {t u : Thread I κ} (b : Under t u) : t.pinnedForWrite =
    u.pinnedForWrite := by cases b <;> rfl

theorem Under.contested {t u : Thread I κ} (b : Under t u) : t.contested = u.contested := by
  cases b <;> rfl

theorem Under.contest {t u : Thread I κ} {loc} (b : Under t u) :
    Under (t.contest loc) (u.contest loc) := by
  cases b with
  | refl => exact .refl _
  | running b => exact .running b

theorem Under.same {t u v : Thread I κ} (b : Under t v) (e : v = u) (no : busy u = false) :
    t = u := by
  subst e
  cases b
  · rfl
  · cases no

/-- A modelled thread is not stuck, so its tree starts as the larger one does. -/
def Starts (t : Thread I κ) (r : Regs) (d : Bool) : Prog Regs → Prop
  | .ask q k => ∃ j, t = .running r d (.ask q j) ∧ ∀ a, (j a).Below (k a)
  | u => t = .running r d u

theorem Under.starts {t v : Thread I κ} {r d u x i} (b : Under t v) (e : v = .running r d u)
    (live : t.Modelled K x i) : Starts t r d u := by
  subst e
  cases b with
  | refl => cases u <;> first | rfl | exact ⟨_, rfl, fun _ => .refl _⟩
  | running b =>
    cases b with
    | stuck => exact live.elim
    | ask _ rest => exact ⟨_, rfl, rest⟩
    | _ => rfl

theorem set {x y : Threads I κ} (b : AllUnder x y) {t u} (z : Under t u) (i) :
    AllUnder (x.set i t) (y.set i u) := by
  refine ⟨by simp only [Threads.length_set, b.length], fun j => ?_⟩
  rw [Threads.get_set, Threads.get_set]
  split
  · exact z
  · exact b.each j

variable {s s' : UserMachine I κ} {x : Threads I κ}

theorem lent (b : AllUnder x s.threads) :
    UserMachine.pinnedForWrite { s with threads := x } = s.pinnedForWrite :=
  Threads.flatMap_congr b.length fun i => (b.each i).lent

theorem yields (b : AllUnder x s.threads) :
    UserMachine.yields { s with threads := x } = s.yields :=
  funext fun _ => by simp only [UserMachine.yields, b.length, fun i => (b.each i).absent]

theorem input (b : AllUnder x s.threads) {i} :
    UserMachine.input { s with threads := x } i = s.input i := by
  have := lent (s := s.setThread i .absent) (set b (.refl _) i)
  funext junk pins
  simp only [UserMachine.input, ← this]
  rfl

theorem disturbed (b : AllUnder x s.threads) {i} :
    UserMachine.disturbed { s with threads := x } i = s.disturbed i := by
  have := b.each i
  unfold UserMachine.disturbed
  dsimp only
  generalize x.get i = p, s.threads.get i = q at this
  cases this <;> rfl

theorem answer (b : AllUnder x s.threads) {i r q a r' m}
    (y : UserAnswer h K s i r q a r' m) : UserAnswer h K { s with threads := x } i r q a r' m := by
  cases y with
  | load free any served =>
    exact .load free (by simpa only [UserMachine.Unknown, lent b, UserMachine.space] using any)
      served
  | rmw _ served known =>
    exact .rmw _ served (by simpa only [UserMachine.holdsUnpinned, lent b] using known)
  | translate => exact .translate
  | _ => constructor <;> assumption

theorem kernelAnswer (b : AllUnder x s.threads) {i q a e}
    (y : KernelAnswer h K s i q a e s') :
    ∃ t', KernelAnswer h K { s with threads := x } i q a e t' ∧ Below t' s' := by
  cases y with
  | spawn can => exact ⟨_, .spawn ⟨can.1.trans b.length.symm, can.2⟩, _, rfl, set b (.refl _) _⟩
  | noSpawn cannot =>
    exact ⟨_, .noSpawn (b.length.symm ▸ cannot :), x, rfl, b⟩
  | fork junk inModel can pinned =>
    exact ⟨_, .fork junk inModel ⟨can.1.trans b.length.symm, can.2⟩ (lent b ▸ pinned), _, rfl,
      set b (.refl _) _⟩
  | noFork inModel cannot =>
    exact ⟨_, .noFork inModel (b.length.symm ▸ cannot :), x, rfl, b⟩
  | drainOther done =>
    exact ⟨_, .drainOther
      (by simpa only [UserMachine.drained, fun j => (b.each j).runs] using done),
      x, rfl, b⟩
  | scanNonzero =>
    have same : s.nonzero i = UserMachine.nonzero { s with threads := x } i :=
      funext fun _ => by simp only [UserMachine.nonzero, lent b]
    exact same ▸ ⟨_, .scanNonzero, x, rfl, b⟩
  | @peek buffer =>
    have same : s.peek K i buffer = UserMachine.peek K { s with threads := x } i buffer := by
      simp only [UserMachine.peek, lent b]
      rfl
    exact same ▸ ⟨_, .peek, x, rfl, b⟩
  | pinLoose junk => exact input b ▸ ⟨_, .pinLoose junk, x, rfl, b⟩
  | _ => exact ⟨_, by constructor <;> assumption, x, rfl, b⟩

theorem Under.covered {t u : Thread I κ} {x i} (b : Under t u) (live : t.Modelled K x i) :
    u.Modelled K x i ∧ ∀ space, t.accesses space = u.accesses space ∧
      ∀ seen, t.updates space seen = u.updates space seen := by
  cases b with
  | refl => exact ⟨live, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | running b =>
    cases b with
    | stuck => exact live.elim
    | ask q =>
      exact ⟨live, fun _ => ⟨funext fun kind => by cases q <;> cases kind <;> rfl,
        fun _ => by cases q <;> rfl⟩⟩
    | _ => exact ⟨live, fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem step {l t} (isas : small.Below large) (y : Step large h K s l s') (b : Below t s)
    (live : ∀ i, (t.threads.get i).Modelled K (t.seenBy K i).kernel i) :
    ∃ t', Step small h K t l t' ∧ Below t' s' := by
  obtain ⟨x, rfl, b⟩ := b
  have same {i u} (e : s.threads.get i = u) (no : busy u = false) : x.get i = u :=
    (b.each i).same e no
  have starts {i r d u} (e : s.threads.get i = .running r d u) := (b.each i).starts e (live i)
  cases y with
  | user now y =>
    cases y with
    | start j mode settled =>
      exact ⟨_, .user (same now rfl) (.start j mode settled), _, rfl, set b (.running (isas ..)) _⟩
    | answer a =>
      have ⟨_, e, rest⟩ := starts now
      exact ⟨_, .user e (.answer (answer (s := s.seenBy K _) b a)), _, rfl,
        set b (.running (rest _)) _⟩
    | sample a =>
      have ⟨_, e, rest⟩ := starts now
      exact ⟨_, .user e (.sample a), _, rfl, set b (.running (rest _)) _⟩
    | pageFault cause =>
      have ⟨_, e, rest⟩ := starts now
      exact ⟨_, .user e (.pageFault cause), _, rfl, set b (.running (rest _)) _⟩
    | commit user => exact ⟨_, .user (starts now) (.commit user), _, rfl, set b (.refl _) _⟩
    | syscall user => exact ⟨_, .user (starts now) (.syscall user), _, rfl, set b (.refl _) _⟩
    | fault | delayedFault =>
      exact ⟨_, .user (starts now) (by constructor), _, rfl, set b (.refl _) _⟩
    | interrupt => exact ⟨_, .user (same now rfl) .interrupt, _, rfl, set b (.refl _) _⟩
    | signal due => exact ⟨_, .user (same now rfl) (.signal due), _, rfl, set b (.refl _) _⟩
  | act once running ok hit =>
    refine ⟨_, .act (s := { s with threads := x }) once running ?_ hit, _, rfl,
      by simp [b.length], fun i => ?_⟩
    · simpa only [UserMachine.accepts, UserMachine.holdsUnpinned, lent b] using ok
    · simpa only [Threads.get_contest] using (b.each i).contest
  | @contest i j _ other race =>
    refine ⟨_, .contest _ other ?_, _, rfl, set b (b.each i).contest _⟩
    unfold UserMachine.contests at race ⊢
    simpa only [(b.each i).pins, (b.each j).lent, ((b.each j).covered (live j)).2,
      UserMachine.reach, UserMachine.seenBy] using race
  | reread i junk y =>
    exact ⟨_, input b ▸ (b.each i).pins ▸ .reread i junk (disturbed b ▸ y), _, rfl, b⟩
  | @kernel i _ _ _ _ inside w free =>
    have inside := same inside rfl
    cases w with
    | resume => exact ⟨_, .kernel inside .resume free, _, rfl, set b (.refl _) _⟩
    | endThread y z => exact ⟨_, .kernel inside (.endThread y z) free, _, rfl, set b (.refl _) _⟩
    | endAll y => exact ⟨_, .kernel inside (.endAll y) free, _, rfl, rfl, fun _ => .refl _⟩
    | answer a =>
      obtain ⟨_, a, _, rfl, b⟩ := kernelAnswer (s := s.seenBy K i) b a
      exact ⟨_, .kernel inside (.answer a) free, _, rfl, set b (.refl _) _⟩
    | copyOut pieces target copy ok =>
      refine ⟨_, .kernel inside (.copyOut pieces target copy ?_) free, _, rfl, set b (.refl _) _⟩
      simpa only [UserMachine.copyingTo, (b.each i).lent, (b.each i).contested,
        UserMachine.seenBy] using ok
  | memory a => exact ⟨_, .memory a, _, rfl, b⟩
  | prefetch i la a code => exact ⟨_, .prefetch i la a code, _, rfl, b⟩
  | forget i => exact ⟨_, .forget i, _, rfl, b⟩
  | stutter => exact ⟨_, .stutter, _, rfl, b⟩

def Behind (t s : Closed I κ ω) : Prop :=
  Below t.machine s.machine ∧ t.world = s.world ∧ t.trace = s.trace

theorem closedStep {l} {s s' t : Closed I κ ω} (isas : small.Below large)
    (y : Closed.Step large h K W s l s') (b : Behind t s) (live : t.Modelled K W) :
    ∃ t', Closed.Step small h K W t l t' ∧ Behind t' s' := by
  cases y with
  | ofMachine y =>
    have ⟨_, y, z⟩ := step isas y b.1 live.machine.threads
    exact ⟨_, .ofMachine y, z, b.2⟩
  | ofWorld running y =>
    have ⟨_, e, _⟩ := b.1
    have running := (congrArg UserMachine.status e).trans running
    exact ⟨_, .ofWorld running (b.2.1.symm ▸ y :), b.1, rfl, b.2.2⟩
  | sync y w =>
    have ⟨_, y, z⟩ := step isas y b.1 live.machine.threads
    exact ⟨_, .sync y (b.2.1 ▸ w), z, rfl, b.2.2 ▸ rfl⟩

theorem Behind.covered {s t : Closed I κ ω} (b : Behind t s) (live : t.Modelled K W) :
    s.Modelled K W := by
  obtain ⟨t, _, _⟩ := t
  obtain ⟨⟨x, rfl, b⟩, rfl, rfl⟩ := b
  have each i := (b.each i).covered (live.machine.threads i)
  have same {i u} (e : s.threads.get i = u) (no : busy u = false) : x.get i = u :=
    (b.each i).same e no
  have admits : UserMachine.accepts K { s.machine with threads := x } = s.accepts K :=
    funext fun _ => by simp only [UserMachine.accepts, UserMachine.holdsUnpinned, lent b]
  refine ⟨⟨fun i => (each i).1, fun i j y ne => ?_⟩, fun i task a w m ok => ?_, live.defined,
    fun i _ _ _ _ _ e => live.describes i _ _ _ _ _ (same e rfl),
    fun i _ _ y => live.describesChange i _ _ (disturbed b ▸ y),
    fun i _ _ _ _ _ e => live.promises.replies i _ _ _ _ _ (same e rfl), fun i _ _ _ _ e => ?_,
    admits ▸ live.promises.acts⟩
  · have := live.machine.raceFree i j y ne
    unfold UserMachine.racesWith at this ⊢
    simpa only [(b.each i).pins, (each j).2, yields b, UserMachine.reach, UserMachine.seenBy]
      using this
  · exact yields b ▸ (b.each i).pins ▸ live.worldRaceFree i task a w m (admits ▸ ok)
  · have ⟨_, e, _⟩ := (b.each i).starts e (live.machine.threads i)
    exact live.promises.samples i _ _ _ _ e

theorem Behind.refl (s : Closed I κ ω) : Behind s s := ⟨⟨_, rfl, rfl, fun _ => .refl _⟩, rfl, rfl⟩

theorem Behind.parts {s t : Closed I κ ω} (b : Behind t s) :
    t.blocked K W = s.blocked K W ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.kernel = s.kernel ∧
      t.world = s.world := by
  obtain ⟨t, _, _⟩ := t
  obtain ⟨⟨x, rfl, b⟩, rfl, rfl⟩ := b
  refine ⟨funext fun i => ?_, rfl, rfl, rfl, rfl⟩
  have := b.each i
  simp only [Closed.blocked, UserMachine.seenBy]
  generalize x.get i = p, s.threads.get i = q at this
  cases this <;> simp

theorem mimics (isas : small.Below large) :
    Mimics small large h K W Behind where
  refl := Behind.refl
  step := closedStep isas
  covered := Behind.covered
  fair b fair := by
    have parts k := (b k).parts (K := K) (W := W)
    cases fair
    constructor <;> simpa only [Often, parts, UserMachine.seenBy]

theorem Below.alike {t s : UserMachine I κ} (b : Below t s) : t.EqUpToRest s := by
  obtain ⟨x, rfl, b⟩ := b
  refine ⟨rfl, b.length, fun i => ?_⟩
  have := b.each i
  generalize x.get i = p, s.threads.get i = q at this ⊢
  cases this <;> constructor

theorem Behind.alike {t s : Closed I κ ω} (b : Behind t s) : t.EqUpToRest s :=
  ⟨b.2.1 ▸ b.2.2 ▸ rfl, b.1.alike⟩

end Subset

theorem subsetSuffices : Theorems.SubsetSuffices := fun _ _ _ _ _ _ _ _ _ sub =>
  (Subset.mimics (isaWithin_below sub)).follows Subset.Behind.alike

end X86.User
