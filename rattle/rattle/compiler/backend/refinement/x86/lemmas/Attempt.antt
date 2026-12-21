-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- An attempt at an instruction, in the terms of the lemmas on the x86 model.

from Prim.Native.Nat use ℕ, ◌-◌, ◌<◌, ◌^◌, ◌≤◌
from Rattle.x86_processor.specs.Instruction use
    Answers, Attempt, GetsTo, Host, IsAllowed, IsOrdinary, KeepsControl, Progress, Registers,
    Translates, beginning, begins, chooses, continues, control_state, fences, fetches, flushes,
    grants, grants_read, grants_write, is_code, loads, modifies, physical, picks, saves, stores,
    translates
pub from Rattle.x86_processor.specs.Internal.Permissions use permission_for, permissions
from RattleFunction.Processor use Cpu, Image, Rights
from RattleLanguage.Bytes use in_range
from RattleLanguage.Options use is_some
from RattleLemmas.Memory use can_fetch, can_read, can_write
from RattleX86Execution.Environment use Environment, IsRightTranslation, permits, to_physical
from RattleX86Execution.Proofs.Places use can_read_of_permits
from RattleX86Execution.Trees use AfterRequest, Space, saving_wp
from RattleX86Execution.User use IsUserState, fixed_part, user_access
from RattleX86Words.Proofs.Equality use beq_of_eq
from X86.Base.Address use Contents, PAddr
use X86.Base.Bits
from X86.Base.Bits use Bits
from X86.Machine.Memory use RmwKind, StoreKind
from X86.Machine.Prog use Exit, Prog
from X86.Machine.Request use Req, Req-Ans
from X86.Sem.Segmentation use canonical
from X86.State.Cet use CetControl, CetControl-ofBits
from X86.State.Control use Cr0, Cr0-ofBits
use X86.State.Debug
from X86.State.Debug use BreakpointKind, Debug, Dr7-kind
from X86.State.Interrupt use Exception
from X86.State.Mode use
    CodeSize-mode, Mode, Regs-cetControl, Regs-inUserMode, Regs-mode, Regs-shadowActive,
    Regs-shadowEnabled, Regs-tracking, Regs-trapPending
from X86.State.Regs use HiddenRegs, HiddenRegs-initial, Regs
from X86.State.Translation use AccessKind, Translation
use X86.Std.BitVec
from X86.Std.BitVec use eqBits
from X86User.Machine.Entry use NothingPending
from X86User.Machine.UserConfig use UserConfig, UserMode
from std.Bool use Bool, and-false, cond, false, true, ◌&&◌, ◌||◌
from std.List use []
from std.Logic use inl
from std.Option use Option, none, some
from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌

-- ## Registers

bit_operations : Unit {0}
unfolding Bits.bit BitVec.getLsbD BitVec.◌>>>◌ BitVec.toNat BitVec.ofNat Bits.lane Bits.slice
    Bits.zext BitVec.setWidth
bit_operations = tt

cr0_bits : (x : Cr0)
    → x ≡ Cr0-ofBits (Bits.ofNat 64 0x80050033)
    → (x.pe ≡ true) × (x.em ≡ false) × (x.ts ≡ false)
unfolding bit_operations Cr0-ofBits
cr0_bits x e = (ap (λ (y : Cr0). y.pe) e, ap (λ (y : Cr0). y.em) e, ap (λ (y : Cr0). y.ts) e)

cet_bits : (x : CetControl)
    → x ≡ CetControl-ofBits (Bits.ofNat 64 0)
    → (x.shStkEn ≡ false) × (x.endbrEn ≡ false)
unfolding bit_operations CetControl-ofBits
cet_bits x e = (ap (λ (y : CetControl). y.shStkEn) e, ap (λ (y : CetControl). y.endbrEn) e)

mod _ {config : UserConfig} (r : Regs) (in_user : UserMode config r.system) where
  pub is_in_user_mode : Regs-inUserMode r ≡ true
  unfolding Regs-inUserMode
  is_in_user_mode = beq_of_eq ⦃i = eqBits⦄ _ _ in_user.ring3

  is_long_mode : IsOrdinary r.user → Regs-mode r ≡ Mode.long64
  unfolding Regs-mode CodeSize-mode
  is_long_mode ordinary =
      let lma : r.system.efer.lma ≡ true = grind_qf in_user.longMode in
      rw ((cr0_bits _ in_user.cr0).0, ordinary.is_64_bit.1, ordinary.is_64_bit.0, lma)

  no_cet : (Regs-shadowActive r ≡ false) × (Regs-tracking r ≡ false)
  unfolding Regs-shadowActive Regs-shadowEnabled Regs-tracking Regs-cetControl
  no_cet =
      let off = cet_bits _ in_user.noCet in
      (rw (is_in_user_mode, off.0, and-false), rw (is_in_user_mode, off.1, and-false))

  pub is_usual : IsOrdinary r.user → NothingPending r.hidden → IsUserState r
  unfolding Regs-trapPending HiddenRegs-initial
  is_usual ordinary settled =
      let cr0 = cr0_bits _ in_user.cr0 in
      record {
        is_long_mode = is_long_mode ordinary;
        in_user_mode = is_in_user_mode;
        no_single_step = ordinary.has_no_traps.0;
        no_alignment_check = ordinary.has_no_traps.1;
        copies_forward = ordinary.copies_forward;
        no_breakpoints = in_user.noBreakpoints;
        no_pending_trap = ap (λ y. Regs-trapPending (record r { hidden = y })) settled;
        no_interrupt_shadow = ap (λ (y : HiddenRegs). y.interruptShadow) settled;
        no_pointer_masking = grind_qf in_user.noPointerMasking;
        no_virtual_interrupts = grind_qf in_user.noExtensions;
        no_shadow_stack = no_cet.0;
        no_branch_tracking = no_cet.1;
        has_default_floats = ordinary.has_default_floats;
        no_emulation = cr0.1;
        no_task_switch = cr0.2;
        has_sse = grind_qf in_user.sse;
      }

pub control_is_kernel : (r : Regs) → control_state r ≡ fixed_part r
unfolding control_state fixed_part
control_is_kernel r = refl

-- ## Memory

pub permission_allows : (w x r : Bool)
    → (can_read (permission_for w x r) ≡ w || x || r)
      × (can_write (permission_for w x r) ≡ w)
      × (can_fetch (permission_for w x r) ≡ cond w false x)
permission_allows true _ _ = (refl, refl, refl)
permission_allows false true _ = (refl, refl, refl)
permission_allows false false true = (refl, refl, refl)
permission_allows false false false = (refl, refl, refl)

pub place_is_physical :
    (frame_of : ℕ → ℕ) (address : ℕ) → to_physical frame_of address ≡ physical frame_of address
unfolding to_physical
place_is_physical _ _ = refl

unless_written : (w : Bool) (byte : Option ℕ) (in_code : Bool)
    → ((n : ℕ) → byte ≡ some n → in_code ≡ true → w ≡ false)
    → cond w false (is_some byte && in_code) ≡ is_some byte && in_code
unless_written false _ _ _ = refl
unless_written true none _ _ = refl
unless_written true (some _) false _ = refl
unless_written true (some n) true apart = sym (apart n refl refl)

mod _ {host : Host} {image : Image} {rights : Rights} {cpu : Cpu Registers}
    (attempt : Attempt host image rights cpu) where
  pub can_is_granted : (kind : AccessKind) (address : ℕ)
      → permits kind (permissions image rights address) ≡ grants image rights kind address
  can_is_granted AccessKind.read address =
      (permission_allows (grants_write rights address) (is_code image address)
        (grants_read rights address)).0
  can_is_granted AccessKind.write address =
      (permission_allows (grants_write rights address) (is_code image address)
        (grants_read rights address)).1
  can_is_granted AccessKind.execute address =
      (permission_allows (grants_write rights address) (is_code image address)
        (grants_read rights address)).2
      ∙ unless_written (grants_write rights address) (image.bytes address)
          (in_range image.code address)
          λ n found in_code. (attempt.has_image address n found in_code).1
  can_is_granted _ _ = refl

  pub granted : (kind : AccessKind) (address : ℕ)
      → permits kind (permissions image rights address) ≡ true
      → grants image rights kind address ≡ true
  granted kind address may = sym (can_is_granted kind address) ∙ may

  abbrev pub IsPlaceFor : AccessKind → PAddr → Type 0
  IsPlaceFor kind it =
      (address : ℕ) × (physical attempt.frame_of address ≡ it)
      × (grants image rights kind address ≡ true)

  abbrev pub space_of : (Spoils : (Regs → Regs) → Type 0) → Space
  space_of Spoils = record {
    profile = host.config.cfg.profile;
    Translates = Translates attempt;
    MayTranslate = λ address kind.
        (canonical attempt.start address ≡ true)
        × (grants image rights kind (Bits.toNat address) ≡ true);
    IsReadable = IsPlaceFor AccessKind.read;
    IsWritable = IsPlaceFor AccessKind.write;
    IsExecutable = IsPlaceFor AccessKind.execute;
    MayBeSaved = KeepsControl attempt;
    IsHarmless = Spoils;
  }

  pub is_placed : (kind : AccessKind) (address : ℕ)
      → permits kind (permissions image rights address) ≡ true
      → IsPlaceFor kind (to_physical attempt.frame_of address)
  is_placed kind address may = (address, sym (place_is_physical _ _), granted kind address may)

  pub translation_fits : (address : Bits 64) (kind : AccessKind) (found : Translation)
      → Translates attempt address (user_access kind) found
      → IsRightTranslation
          (to_physical attempt.frame_of (Bits.toNat address))
          (permits kind (permissions image rights (Bits.toNat address)) ≡ true)
          (attempt.may_page ≡ true)
          found
  translation_fits address kind (Translation.ok _) says =
      λ may. says.0 (granted kind _ may) ∙ sym (place_is_physical _ _)
  translation_fits _ kind (Translation.pageFault _) says = λ may. says (granted kind _ may)
  translation_fits _ _ Translation.unmodelled never = never

  pub in_user_space : (address : ℕ)
      → can_read (permissions image rights address) ≡ true
      → 64 ≤ address × address < 2 ^ 47 - 64
  in_user_space address may =
      let facts = attempt.has_bytes address (granted AccessKind.read address may) in
      (facts.1, omega facts.2)

  pub no_aliases : (a b : ℕ)
      → can_write (permissions image rights a) ≡ true
      → can_read (permissions image rights b) ≡ true
      → to_physical attempt.frame_of a ≡ to_physical attempt.frame_of b
      → a ≡ b
  unfolding to_physical
  no_aliases a b may_write may_read =
      attempt.has_no_aliases a b
        (granted AccessKind.read a (can_read_of_permits AccessKind.write _ may_write))
        (granted AccessKind.read b may_read)

  -- `Again` holds of memory at a page fault, and `Spoils` of each change to the saved registers.
  abbrev pub environment :
      (Again : Contents → Type 0) (Spoils : (Regs → Regs) → Type 0) → Environment
  environment Again Spoils = record {
    cpu = host.config.cfg.cpu attempt.core;
    space = space_of Spoils;
    permissions = permissions image rights;
    frame_of = attempt.frame_of;
    is_user =
        is_usual attempt.start attempt.is_ordinary.1 attempt.is_ordinary.0 attempt.is_ordinary.2;
    start = attempt.start;
    MayPage = attempt.may_page ≡ true;
    AtFault = Again;
    in_user_space = in_user_space;
    no_aliases = no_aliases;
    translates = translation_fits;
    translatable = λ _ kind holds may. (holds, granted kind _ may);
    readable = is_placed AccessKind.read;
    writable = is_placed AccessKind.write;
    executable = is_placed AccessKind.execute;
  }

  -- ## The logic is sound for an attempt

  mod _ (Spoils : (Regs → Regs) → Type 0) where
    answered :
        {saved new_saved : Regs} {contents new_contents : Contents} {request : Req}
        {answer : Req-Ans request} (Then : Req-Ans request → Regs → Contents → Type 0)
        → Answers attempt saved contents request answer new_saved new_contents
        → KeepsControl attempt saved
        → AfterRequest (space_of Spoils) request saved contents Then
        → KeepsControl attempt new_saved × Then answer new_saved new_contents
    answered _ (picks small) kept holds = (kept, holds.1 _ small)
    answered _ (chooses allowed) kept holds = (kept, holds.1 _ allowed)
    answered _ (translates says) kept holds = (kept, holds.1 _ says)
    answered _ fetches kept holds = (kept, holds.1 _ refl)
    answered _ loads kept holds = (kept, holds.1 _ refl)
    answered _ modifies kept holds = (kept, holds.1 _ refl)
    answered _ saves _ holds = (holds.0, holds.1 _ tt)
    answered _ _ kept holds = (kept, holds.1 _ tt)

    mod _ (Faults : Exception → Regs → Contents → Type 0)
        (Retires : Regs → Regs → Contents → Type 0) where
      abbrev pub IsOnTrack : Progress → Type 0
      IsOnTrack now =
          KeepsControl attempt now.saved
          × saving_wp (space_of Spoils) Faults Retires now.rest now.saved now.contents

      pub stays_on_track :
          IsOnTrack (beginning attempt) → (now : Progress) → GetsTo attempt now → IsOnTrack now
      stays_on_track first _ begins = first
      stays_on_track first _ (continues {next} before answers) =
          let holds = stays_on_track first _ before in
          answered (λ answer. saving_wp (space_of Spoils) Faults Retires (next answer)) answers
            holds.0 holds.1

      pub on_track_is_allowed :
          ((fault : Exception) (saved : Regs) (contents : Contents)
            → Faults fault saved contents
            → IsAllowed attempt (Prog.exit (Exit.raise fault)))
          → ((r saved : Regs) (contents : Contents)
              → Retires r saved contents
              → KeepsControl attempt r)
          → (rest : Prog Regs) (saved : Regs) (contents : Contents)
          → saving_wp (space_of Spoils) Faults Retires rest saved contents
          → IsAllowed attempt rest
      on_track_is_allowed _ keeps (Prog.ret r) saved contents holds = keeps r saved contents holds
      on_track_is_allowed paging _ (Prog.exit (Exit.raise fault)) saved contents holds =
          paging fault saved contents holds
      on_track_is_allowed _ _ (Prog.ask (Req.translate _ _) _) _ _ holds = inl holds.0
      on_track_is_allowed _ _ (Prog.ask (Req.fetch _) _) _ _ holds = holds.0
      on_track_is_allowed _ _ (Prog.ask (Req.load _) _) _ _ holds = holds.0
      on_track_is_allowed _ _ (Prog.ask (Req.store StoreKind.nonTemporal _) _) _ _ holds = holds.0.0
      on_track_is_allowed _ _ (Prog.ask (Req.store _ _) _) _ _ holds = holds.0.1
      on_track_is_allowed _ _ (Prog.ask (Req.rmw RmwKind.lock _ _) _) _ _ holds =
          λ it listed. (holds.0.1 it listed).1
      on_track_is_allowed _ _ (Prog.ask (Req.rmw RmwKind.implicit _ _) _) _ _ holds = cc holds.0.0
      on_track_is_allowed _ _ (Prog.ask (Req.any _) _) _ _ _ = tt
      on_track_is_allowed _ _ (Prog.ask (Req.choice _) _) _ _ _ = tt
      on_track_is_allowed _ _ (Prog.ask (Req.fence _) _) _ _ _ = tt
      on_track_is_allowed _ _ (Prog.ask (Req.persist _) _) _ _ _ = tt
      on_track_is_allowed _ _ (Prog.ask (Req.changeTlb _) _) _ _ holds = holds.0
      on_track_is_allowed _ _ (Prog.ask _ _) _ _ never = never.0
      on_track_is_allowed _ _ _ _ _ never = never
