-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What the handles need follows from a body's admission.

from Prim.Native.Nat use ℕ
from Rattle.body.specs.Structure use IsPlanned, Keeps as KeepsInFrame
from Rattle.body.specs.Types.FunctionCoroutine use Coroutine
from Rattle.body.types use statement-Statement as Statement
from Rattle.proof_terms.specs.Internal.Frames use IsFramed, Keeps
from Rattle.types.specs.Checks.Kinds use World
from Rattle.types.types use lang-LangItem as LangItem
from std.Option use Option, some as Some
from std.Path use refl

mod _ (world : World) (lang : LangItem → Option ℕ) where
  keeps : (it : Coroutine) (statement : Statement)
      → KeepsInFrame world lang it statement
      → Keeps it.function (Some it) statement
  keeps _ (Statement.Await _ _) each = each
  keeps _ _ _ = tt

  pub has_its_frame : (it : Coroutine) → IsPlanned world lang it → IsFramed it.function (Some it)
  has_its_frame it planned = record {
    like = (refl, refl);
    kept = λ k d below. keeps it _ (planned.kept k d below);
    homes = planned.fields;
  }
