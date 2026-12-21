# The findings of `crates/antt-elab/src/elab/forms/grw.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What `grw`'s own code finds.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `grw-entry-has-no-inferred-type` | `EntryHasNoInferredType` | `TacticRefused`, `EntryUnusable` | The kernel infers no type for an entry that is a term, and `grw` applies its entries. | `entry: Quoted` |
| `grw-entry-is-of-no-kind` | `EntryIsOfNoKind` | `TacticRefused`, `EntryUnusable` | An entry is a rule, a congruence, a transitivity or a reflexivity by the shape of its type, and this one's has none of those shapes. | `entry: Quoted`; `why: NoKind` |
| `grw-goes-by-what-is-not-determined` | `GoesByWhatIsNotDetermined` | `RewriteUndetermined`, `NotDeterminedYet` | Something that `grw` goes by is not determined yet. The elaborator's own refusal says what. | `refusal: HeldMessage`; `needs: Needs` |
| `grw-list-has-no-rule` | `ListHasNoRule` | `TacticRefused`, `CallIllFormed` | No entry of the list is a rule. | none |
| `grw-mark-on-no-rule` | `MarkOnNoRule` | `TacticRefused`, `EntryUnusable` | The mark `←` stands on an entry that is no rule. `is`: what it is instead, by the shape of its type. | `entry: Quoted`; `is: NoRule` |
| `grw-no-reflexivity-closes-what-is-left` | `NoReflexivityClosesWhatIsLeft` | `TacticRefused`, `NothingFound` | After the last rule no listed reflexivity proves what is left, and the call has no last argument. | `left: ShownTerm` |
| `grw-no-transitivity-fits` | `NoTransitivityFits` | `TacticRefused`, `NothingFound` | No listed transitivity reads the goal's two sides. `listed`: the list's first transitivity, if it has one. | `goal: ShownTerm`; `listed: Option<Box<Quoted>>` |
| `grw-rule-rewrites-nothing` | `RuleRewritesNothing` | `RewriteNoOccurrence`, `NothingFound` | A rule has no instance at any place of the goal that a listed congruence reaches. The error's place is the rule. `back`: the rule is marked `←`: an instance of its right side is looked for. `an_instance_leaves_arguments_open`: an instance stands there that does not show all of the rule's arguments. `an_instance_runs_the_other_way`: an instance stands where only a lemma that runs the other way would be sound. `stopped_at`: the first few places into which no listed congruence goes. `and_more_stopped`: there are more such places than those. | `goal: ShownTerm`; `rule: Quoted`; `back: bool`; `an_instance_leaves_arguments_open: bool`; `an_instance_runs_the_other_way: bool`; `unfinished: Option<Box<Unfinished>>`; `stopped_at: Vec<ShownTerm>`; `and_more_stopped: bool` |
