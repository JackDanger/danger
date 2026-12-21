# wip/dialect: integration build triage

Built: wip/integration aaea20c9a plus fixes (pushed as fa42aae27, c6f773d8b), dev compiler from dev/seed.sh.

## Open

1. **Stage 3, `//bazel:checked_logic` (both library modes): a proof no longer matches the layout rules.**
   - Module `RattleLanguage.Proofs.Usable.Arrangements`.
   - Cause: 411057d57 ("MIR's Repr gains pack and form") changed how `shape_on` builds tags.
   - This error stops `checked_logic`, so no core or std proof ran in either mode.
   ```
   error: in `RattleLanguage.Proofs.Usable.Arrangements`: as printed, the two types differ only where one has `(map (chosen_plan target repr extents).tag_of (cases_from repr 0 extents))` (expected), right after `tags_differ`
     and the other has `(shape_on target).tags` (found)
     expected type `tags_differ (map (chosen_plan target repr extents).tag_of (cases_from repr 0 extents)) ≡ true`, but this has type `tags_differ (shape_on target).tags ≡ true`
     (to paste this, add: from RattleLanguage.Layout.Rules use capped)
   ```
2. **Expected, not yet reached: `compiler/mir/specs/Items.antt:64` `repr_of` drops the new fields.**
   - `repr_of` maps MIR's `Repr` to `Syntax.Repr` without the `pack` and `form` that 411057d57 added.
   - The mir crate's theorem will need them.
   - Not yet observed: the mir proofs did not run.
3. **Stage 2, `//compiler/typeck/tests:cases_test`, shared with wip/reach and wip/dispatch.**
   - `library/core/src/inline_asm.rt:13` (from 91c1d44f2) is a `#![dialect(Rust)]` module in core.
   - The typeck test's crate loader does not run the Rust-dialect erasure on it.
   - Failure: `core: unknown attribute` (5 times; the loader prints no position). See wip-reach.md.

## Fixed on wip/integration (mechanical)

- **Stage 1, `compiler/mir/src/item.rt:40`, from 411057d57:**
  `error: a supertrait, or the bound of an associated type, needs an impl of 'Parse'` on `#[derive(.., Pack)] pub enum Form`.
  - Fix 263bc03f8 gives `Form` a `Parse` impl and `Grammar.form` / `Shapes.form`.
  - The same fix adds `pack` and `form` to `repr`'s parser and shape, in field order.
- **Stage 3, `third_party/rust/logic/semantics/language/src/Layout/Rules.antt:341`, from 411057d57:**
  ``error: in `RattleLanguage.Layout.Rules`: `true` is not in scope``.
  - Fix 46b613987 imports `true` from `std.Bool`.
- **Stage 3, `logic/semantics/language/src/Layout.antt:140`, from 411057d57:**
  ``error: in `RattleLanguage.Layout`: expected type `Target`, but this has type `Concrete` ``.
  - `overlaid_layout` was called without the target.
  - Fix 29a28e13c.
