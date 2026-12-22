-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A list's chunks are those of its front, and then those of the rest.
from Prim.Native.Nat use ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌/◌, ◌<◌, ◌≤◌
from Rattle.chunks.specs use AllDone, AllReady, HasChunks, MayStart, chunk
from RattleOwnership.References use MutValue
from native.List use
    drop, drop-drop, drop-take, drop_left, get_or, get_or-drop, get_or-take, length, length-drop,
    length-take_of_le, take, take-take, take_left, take_of_length-le
from native.Nat use add-mul, div-add-mod', min-eq_left, mod-lt, mul-le-mul_right, zero-mul
from std.List use List, ◌++◌
from std.Logic use inl, inr, ◌⊎◌
from std.Path use ap, subst, sym, ◌∙◌, ◌≡◌

room : (place half size : ℕ) → place < half → place * size + size ≤ half * size
room place half size below =
    let more : (place + 1) * size ≤ half * size = mul-le-mul_right size (omega only below) in
    let sum = add-mul place 1 size in
    omega only (more, sum)

mod _ {A : Type 0} where
  in_front : (size half place : ℕ) (items : List A)
      → place < half → chunk size place (take (half * size) items) ≡ chunk size place items
  in_front size half place items below =
      let fits = room place half size below in
      ap (take size) (drop-take (place * size) (half * size) items)
      ∙ take-take size (half * size - place * size) (drop (place * size) items)
      ∙ ap (λ n. take n (drop (place * size) items)) (min-eq_left (omega only fits))

  in_rest : (size half place : ℕ) (items : List A)
      → chunk size place (drop (half * size) items) ≡ chunk size (half + place) items
  in_rest size half place items =
      ap (take size)
        (drop-drop (place * size) (half * size) items ∙ ap (λ n. drop n items) (sym (add-mul half place size)))

  whole : (size : ℕ) (items : List A) → length items ≤ size → chunk size 0 items ≡ items
  whole size items short = ap (λ n. take size (drop n items)) (zero-mul size) ∙ take_of_length-le items short

  pub in_chunk : (size i : ℕ) (items : List A) (otherwise : A)
      → 0 < size → get_or items i otherwise ≡ get_or (chunk size (i / size) items) (i % size) otherwise
  in_chunk size i items otherwise some =
      sym (get_or-take size (drop (i / size * size) items) (i % size) otherwise (mod-lt i some)
        ∙ get_or-drop (i / size * size) items (i % size) otherwise
        ∙ ap (λ n. get_or items n otherwise) (div-add-mod' i size))

  mod _ {𝓁} (P : ℕ × MutValue (List A) → Type 𝓁) where
    at : {n m : ℕ} {old old' new new' : List A} → n ≡ m → old ≡ old' → new ≡ new'
        → P (n, record { old = old; new = new }) → P (m, record { old = old'; new = new' })
    at number before after = subst P λ i. (number i, record { old = before i; new = after i })

    pub one_ready : (first end size : ℕ) (items new : List A)
        → MayStart P first end size items → (end - first) / 2 ≡ 0 → P (first, record { old = items; new = new })
    one_ready first end size items new (some, (least, most), ready) one =
        let count : end - first ≡ 1 = omega only (some, one) in
        let short : length items ≤ size = grind only (count, most) in
        let long : 0 * size < length items = omega only least in
        at omega (whole size items short) (λ _. new) (ready 0 long new)

    pub one_done : (first size : ℕ) (old new : List A)
        → length old ≤ size → length new ≡ length old
        → P (first, record { old = old; new = new }) → AllDone P first size (record { old = old; new = new })
    one_done first size old new short same done place inside =
        let side : (place ≡ 0) ⊎ 0 < place = omega in
        elim side [
          | inl none ↦
              at (omega only none)
                (sym (whole size old short) ∙ ap (λ n. chunk size n old) (sym none))
                (sym (whole size new (omega only (short, same))) ∙ ap (λ n. chunk size n new) (sym none))
                done
          | inr some ↦ let far = room 0 place size some in absurd (omega only (far, short, inside))
        ]

    pub front_ready : (first end size half : ℕ) (items : List A)
        → MayStart P first end size items → half ≡ (end - first) / 2 → 0 < half
        → MayStart P first (first + half) size (take (half * size) items)
    front_ready first end size half items (some, (least, most), ready) is more =
        let under : half * size ≤ (end - first - 1) * size = mul-le-mul_right size (omega only (is, more)) in
        let long = length-take_of_le (half * size) items (omega only (under, least)) in
        let count : first + half - first ≡ half = omega in
        let has_size : 0 < size = grind only (least, most) in
        let last = room (half - 1) half size (omega only more) in
        let counted : HasChunks half size (take (half * size) items) =
            (omega only (long, last, has_size), omega only long) in
        (omega only more, subst (λ n. HasChunks n size (take (half * size) items)) (sym count) counted,
          λ place inside new.
            let side : place < half ⊎ half ≤ place = omega in
            elim side [
              | inl below ↦
                  at (λ _. first + place) (sym (in_front size half place items below)) (λ _. new)
                    (ready place (omega only (inside, long, under, least)) new)
              | inr above ↦
                  let far = mul-le-mul_right size above in absurd (omega only (far, inside, long))
            ])

    pub rest_ready : (first end size half : ℕ) (items : List A)
        → MayStart P first end size items → half ≡ (end - first) / 2 → 0 < half
        → MayStart P (first + half) end size (drop (half * size) items)
    rest_ready first end size half items (some, (least, most), ready) is more =
        let left = end - (first + half) in
        let long = length-drop (half * size) items in
        let count : end - first ≡ half + left = omega only (is, more) in
        let fewer : end - first - 1 ≡ half + (left - 1) = omega only (is, more) in
        let all = ap (λ n. n * size) count ∙ add-mul half left size in
        let but_one = ap (λ n. n * size) fewer ∙ add-mul half (left - 1) size in
        (omega only (is, more), (omega only (long, but_one, least), omega only (long, all, most)),
          λ place inside new.
            let sum = add-mul half place size in
            at omega (sym (in_rest size half place items)) (λ _. new)
              (ready (half + place) (omega only (inside, long, sum)) new))

    pub both_done : (first size half : ℕ) (old front rest : List A)
        → 0 < size → length front ≡ half * size → half * size ≤ length old
        → AllDone P first size (record { old = take (half * size) old; new = front })
        → AllDone P (first + half) size (record { old = drop (half * size) old; new = rest })
        → AllDone P first size (record { old = old; new = front ++ rest })
    both_done first size half old front rest has_size long fits before after place inside =
        let side : place < half ⊎ (place ≡ half + (place - half)) = omega in
        elim side [
          | inl below ↦
              let far = room place half size below in
              let taken = length-take_of_le (half * size) old fits in
              let is_front : front ≡ take (half * size) (front ++ rest) =
                  sym (take_left front rest) ∙ ap (λ n. take n (front ++ rest)) long in
              at (λ _. first + place) (in_front size half place old below)
                (ap (chunk size place) is_front ∙ in_front size half place (front ++ rest) below)
                (before place (omega only (far, taken, has_size)))
          | inr above ↦
              let later = place - half in
              let sum : place * size ≡ half * size + later * size =
                  ap (λ n. n * size) above ∙ add-mul half later size in
              let left = length-drop (half * size) old in
              let is_rest : rest ≡ drop (half * size) (front ++ rest) =
                  sym (drop_left front rest) ∙ ap (λ n. drop n (front ++ rest)) long in
              at (omega only above)
                (in_rest size half later old ∙ ap (λ n. chunk size n old) (sym above))
                (ap (chunk size later) is_rest ∙ in_rest size half later (front ++ rest)
                  ∙ ap (λ n. chunk size n (front ++ rest)) (sym above))
                (after later (omega only (sum, left, inside)))
        ]
