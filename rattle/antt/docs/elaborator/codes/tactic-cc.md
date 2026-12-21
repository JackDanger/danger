# The findings of `crates/antt-elab/src/elab/forms/cc.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What `cc`'s own code finds.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `cc-entry-is-no-equation` | `EntryIsNoEquation` | `RewriteNeedsPath`, `EntryUnusable` | An entry of the list is no equation: its type is no path whose two ends have one type. `entry`: as it is written, cut after 120 bytes. `a_function`: the type is a function type. | `entry: Quoted`; `its_type: ShownTerm`; `a_function: bool` |
| `cc-equations-do-not-join-the-sides` | `EquationsDoNotJoinTheSides` | `NoProofFound`, `NothingFound` | The equations that were taken do not join the goal's two sides, and no bound of `BoundOnComputing` was met. The look through the fields and the number of an entry's instances have bounds of their own, which `what` tells. | `what: Box<SidesApart>` |
| `cc-goal-is-no-equation` | `GoalIsNoEquation` | `RewriteNeedsPath`, `NothingFound` | The goal is no path whose two ends have one type. `from_the_unit`: of a goal that lies in a universe: the refusal of the path from `Unit` to it. | `goal: ShownTerm`; `from_the_unit: Option<HeldMessage>` |
| `cc-met-a-bound-before-the-sides-were-joined` | `MetABoundBeforeTheSidesWereJoined` | `NoProofFound`, `BoundMet` | A bound of `BoundOnComputing` was met, and the goal's two sides are still apart. That is no finding that the equations do not join them. | `what: Box<SidesApart>` |
| `cc-not-determined` | `NotDetermined` | `RewriteUndetermined`, `NotDeterminedYet` | The goal, or an entry of the list, is not determined yet. The elaborator's own refusal says which unknown is open. | `what: Needed`; `refusal: HeldMessage` |
| `cc-proof-is-ill-typed` | `ProofIsIllTyped` | `RewriteMotiveIllTyped`, `KernelRefusedWhatWasBuilt` | The equations join the goal's two sides, and the kernel refuses each proof that was read off. Its first refusal is told. The error's place is the term that the kernel blames, or else the call. `went_by`: by which steps that proof went. | `refusal: Box<KernelsRefusal>`; `tried_again: TriedAgain`; `went_by: Box<NotYet>` |
| `cc-proof-wants-several-instances-of-an-entry` | `ProofWantsSeveralInstancesOfAnEntry` | `RewriteUndetermined`, `EntryUnusable` | The proof takes several instances of an entry that leaves arguments open and cannot be copied, so it can be used at one place only. `entry`: as it is written, cut after 120 bytes. `instances`: the instances that the proof takes. | `entry: Quoted`; `instances: Vec<Taken>` |
| `cc-what-a-term-shows-does-not-fit` | `WhatATermShowsDoesNotFit` | `RewriteUndetermined`, `EntryUnusable` | An entry leaves an argument open, a term of the goal or of another equation shows what it should be, and that does not fit the argument. (No text is known to draw it.) `entry`: as it is written, cut after 120 bytes. `shown`: what the term shows for the argument. | `entry: Quoted`; `argument: LeftOpen`; `shown: ShownTerm` |
