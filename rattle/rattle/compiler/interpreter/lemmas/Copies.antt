-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- How the copy of an aggregate follows from those of its fields.

mod Copies {𝓁} where
from Rattle.interpreter.specs.Copying {𝓁} use IsCopyOf, IsCopying, source_of
from Rattle.interpreter.specs.Holding {𝓁} use Fits, IsSettled
from Rattle.interpreter.specs.Lemmas.Fitting {𝓁} use
    aggregate_fits, aggregate_is_settled, aggregate_parts, fields_are_settled, settled_is_laid_out
from Rattle.interpreter.specs.Rows {𝓁} use aggregate_of
from Rattle.interpreter.types use
    Aggregate, language-value-Copying as Copying, language-value-Value as Value
from RattleLemmas.Proofs.Lists.Appending use length-push
from RattleLemmas.Proofs.Quantifiers use All-Contains, All-push
from RattleLemmas.Quantifiers use Contains
from native.List use length
from std.List use List as Vec, [], ◌++◌, ◌∷◌
from std.Path use ◌≡◌

mod _ (it : Copying) where
  pub copies_next : (copies : Vec Value) (field copy : Value)
      → IsCopying it 1
      → copies ≡ it.copies ++ [ copy ]
      → Contains it.fields.now field
      → IsCopyOf field copy
      → IsCopying (record it { copies = copies }) 0
  copies_next _ field copy so_far pushed inside is_copy = record {
    within = rw pushed (omega only (so_far.within, length-push it.copies copy));
    fit = λ known fits.
        let (_, _, each) =
          aggregate_parts known it.ty it.variant it.fields.now it.repeats it.held fits in
        rw pushed (
          All-push (Fits known) it.copies copy (so_far.fit known fits)
            (is_copy.0 known (All-Contains (Fits known) it.fields.now field each inside)));
    settled = λ known fits.
        let each =
          fields_are_settled known it.ty it.variant it.fields.now it.repeats it.held fits in
        rw pushed (
          All-push (IsSettled known) it.copies copy (so_far.settled known fits)
            (is_copy.1 known (All-Contains (IsSettled known) it.fields.now field each inside)));
  }

  pub copies_all :
      IsCopying it 0
      → length it.copies ≡ length it.fields.now
      → IsCopyOf (source_of it) (aggregate_of it.ty it.variant it.copies it.repeats it.held)
  copies_all so_far all =
      (λ known fits.
          let (owned, count, _) =
            aggregate_parts known it.ty it.variant it.fields.now it.repeats it.held fits in
          aggregate_fits known it.ty it.variant it.copies it.repeats it.held owned (rw all count)
            (so_far.fit known fits) (so_far.settled known fits),
        λ known settled.
          aggregate_is_settled known it.ty it.variant it.copies it.repeats it.held
            (settled_is_laid_out known it.ty it.variant it.fields.now it.repeats it.held settled))
