# The findings of `crates/antt-elab/src/elab/forms/several.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What the code of this file finds: `cap`'s, and what several of antt's tactics share. Whose call it was: `antt_elab::matter::ByATactic::tactic`.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `cap-of-what-has-an-unknown-type` | `CapOfWhatHasAnUnknownType` | `TypeMismatch`, `NotDeterminedYet` | The type of what `cap` was given is an open unknown. | `its_type: Box<Undetermined>` |
| `cap-of-what-is-of-no-composite-type` | `CapOfWhatIsOfNoCompositeType` | `TypeMismatch`, `CallIllFormed` | What `cap` was given is no element of a composite type, `hcom r s A [ φ ↦ z. B ]`. | `its_type: ShownTerm` |
| `first-of-no-call-with-lists-alone` | `NoCallWithListsAlone` | `TacticRefused`, `CallIllFormed` | An entry of `first_of` is no call of a tactic that has lists alone. | none |
| `tactic-leaves-no-path-to-close` | `LeavesNoPathToClose` | `NoProofFound`, `NothingFound` | A call of `simp`, `rw` or `rw⁻¹` with no last argument: what it leaves of the goal must then be a path whose two ends are equal, which the constant path proves, and it is none. `tactic`: the tactic, by the name that `Prim` exports it under. `left`: what the call leaves of the goal. | `tactic: NamedItem`; `left: ShownTerm` |
| `tactic-occurrence-cannot-be-abstracted-yet` | `OccurrenceCannotBeAbstractedYet` | `NotYetSupported`, `NotYetSupported` | The walk that the rewriting tactics share found an occurrence beneath a stuck form that it does not build anew. | `beneath: StuckForm` |
| `tactic-rewrites-into-a-pretype` | `RewritesIntoAPretype` | `RewriteIntoPretype`, `CallIllFormed` | What a call of `rw`, `rw⁻¹` or `simp` is to rewrite is a pretype. The call's result is a coercion along a line of types, and each type on that line must be in some `Type ℓ`. `tactic`: the tactic, by the name that `Prim` exports it under. `whole`: the goal, or the hypothesis's type. `only_lines`: set where functions from `𝕀` are all that makes it a pretype: the refusal then says how to write the type of lines. | `tactic: NamedItem`; `rewrites: Rewritten`; `whole: ShownTerm`; `only_lines: Option<OnlyLines>` |
| `tactic-waits-for-what-it-goes-by` | `WaitsForWhatItGoesBy` | `RewriteUndetermined`, `NotDeterminedYet` | Something that the call goes by is not determined yet, and the call can wait for it (spec §4.13, "What a call goes by"). The elaborator's own refusal says which unknown is open. `tactic`: the tactic, by the name that `Prim` exports it under. `goes_by`: what is not determined: a hypothesis, a term of the call's list, or the goal. `open_in`: whether the unknown stands in the type of what the call goes by, or in its value. | `tactic: NamedItem`; `goes_by: GoesBy`; `open_in: TypeOrValue`; `refusal: HeldMessage` |
| `tactic-waits-where-its-term-is-read` | `WaitsWhereItsTermIsRead` | `RewriteUndetermined`, `NotDeterminedYet` | The call stands in a statement, or in a body that unfolds for other declarations, and its goal or context is not determined yet (spec §4.13, "Where others read the term"). The elaborator's own refusal says which unknown is open. | `tactic: NamedItem`; `refusal: HeldMessage` |
