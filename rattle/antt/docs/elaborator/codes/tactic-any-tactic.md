# The findings of `crates/antt-elab/src/matter/any_tactic.rs`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

What antt itself finds of a call of any tactic, its own or a plug-in's, while the tactic runs.
What the columns are: `README.md`.

| Code | Variant | Kind, class | What was found | Fields |
|---|---|---|---|---|
| `tactic-broke-off-at-its-ceiling` | `BrokeOffAtItsCeiling` | `TacticRefused`, `BoundMet` | The call's own work met its ceiling in steps, and the call broke off. The task is gone, and the goal with it. `ceiling`: how many steps the work of one call may take. `deciding`: what it was deciding when it stopped. `about`: what is told about that question. | `called: NamedItem`; `ceiling: u64`; `deciding: Option<Box<NotYet>>`; `about: Option<Box<NotYet>>` |
| `tactic-nested-too-deep` | `NestedTooDeep` | `TacticRefused`, `BoundMet` | The call's own work nested deeper than a call's may, and the call broke off. The task is gone, and the goal with it. `recurs`: a function in which it nests, if one is known. `takes_only`: the call could begin with `only`. `deciding`: what it was deciding when it stopped. | `called: NamedItem`; `recurs: Option<Box<Recurs>>`; `takes_only: bool`; `deciding: Option<Box<NotYet>>` |
| `tactic-said-in-words-alone` | `SaidInWordsAlone` | `TacticRefused`, `NotSaid` | The tactic refused in words alone (`No::in_words`). | `called: NamedItem`; `said: WordsOfATactic` |
