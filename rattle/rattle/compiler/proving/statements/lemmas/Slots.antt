-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A slot is backed when it is added, and stays so as its scope grows or is copied.

from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌
from Rattle.statements.specs.Slots use IsBacked, least_outer, least_subjects
from Rattle.statements.types use scope-Slot as Slot, scope-Sort as Sort
from RattleLemmas.Proofs.Quantifiers use
    All-push, AllZip-get_or, AllZip-length, All_of_eq, All_weaken
from RattleLemmas.Quantifiers use All, AllZip
from native.List use get_or
from std.List use List, [], ◌++◌, ◌∷◌
from std.Path use ◌≡◌

abbrev pub IsBackedSlot : (subjects outer : ℕ) → Slot → Type 0
IsBackedSlot subjects outer slot = IsBacked subjects outer slot.sort slot.path

abbrev pub IsCopy : (slot copy : Slot) → Type 0
IsCopy slot copy = (copy.sort ≡ slot.sort) × (copy.path ≡ slot.path)

pub backed_with : (subjects more_subjects outer : ℕ) (old new : List Slot) (slot : Slot)
    → new ≡ old ++ slot ∷ []
    → subjects ≤ more_subjects
    → All (IsBackedSlot subjects outer) old
    → IsBackedSlot more_subjects outer slot
    → All (IsBackedSlot more_subjects outer) new
backed_with subjects more_subjects outer old new slot is_pushed is_more earlier last =
    All_of_eq (IsBackedSlot more_subjects outer) new (old ++ slot ∷ []) is_pushed (
      All-push (IsBackedSlot more_subjects outer) old slot
        (All_weaken (IsBackedSlot subjects outer) (IsBackedSlot more_subjects outer)
          (λ it (subject, function). (omega, function)) old earlier)
        last)

pub backed_alone : (subjects outer : ℕ) (sort : Sort) (path : List ℕ) (slot : Slot)
    → slot.sort ≡ sort
    → IsBacked 0 0 sort path
    → IsBackedSlot subjects outer slot
backed_alone subjects outer sort path slot is_sort needs_nothing = grind_qf

pub needs_its_subject : (sort : Sort) (path : List ℕ) (index : ℕ)
    → path ≡ index ∷ []
    → least_subjects sort path ≤ index + 1
needs_its_subject sort path index is_index = grind_qf

pub backed_copy : (subjects outer : ℕ) (slot copy : Slot)
    → IsCopy slot copy
    → IsBackedSlot subjects outer slot
    → IsBackedSlot subjects outer copy
backed_copy subjects outer slot copy (same_sort, same_path) is_backed =
    rw same_sort (rw same_path is_backed)

pub backed_copies : (subjects outer : ℕ) (slots copies : List Slot)
    → AllZip IsCopy slots copies
    → All (IsBackedSlot subjects outer) slots
    → All (IsBackedSlot subjects outer) copies
backed_copies subjects outer slots copies are_copies are_backed index other is_in =
    let same_length = AllZip-length IsCopy slots copies are_copies in
    backed_copy subjects outer (get_or slots index other) (get_or copies index other)
      (AllZip-get_or IsCopy slots copies index other other are_copies omega)
      (are_backed index other omega)
