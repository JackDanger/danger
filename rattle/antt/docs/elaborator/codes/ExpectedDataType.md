# The findings of the kind `ExpectedDataType`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_data_type.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `elim-with-a-motive-on-an-open-type` | `ElimWithAMotiveOnAnOpenType` | The type of what an `elim … as` matches on is not determined yet. The error's place is the whole `elim`. | `undetermined: Box<Undetermined>` |
| `elim-with-a-motive-on-no-data-type` | `ElimWithAMotiveOnNoDataType` | What an `elim … as` matches on is an element of no data type. The error's place is the whole `elim`. | `actual: ShownTerm`; `reason: Reason` |
| `fcoe-at-a-data-type-without-indices` | `FcoeAtADataTypeWithoutIndices` | The line of an `fcoe` is a data type that has no indices. | `data_type: NamedItem` |
| `line-of-a-tcoe-is-another` | `LineOfATcoeIsAnother` | The line of a `tcoe` is not written as the data type of what the `tcoe` moves, applied to its parameters alone. `data_type`: the data type of what it moves. | `data_type: NamedItem`; `line: ShownTerm`; `reason: Reason` |
| `line-of-a-tcoe-is-open` | `LineOfATcoeIsOpen` | The line of a `tcoe` is not determined yet. `data_type`: the data type of what it moves. | `data_type: NamedItem`; `undetermined: Box<Undetermined>` |
| `line-of-an-fcoe-is-no-data-type` | `LineOfAnFcoeIsNoDataType` | The line of an `fcoe` is no data type. | `line: ShownTerm`; `reason: Reason` |
| `line-of-an-fcoe-is-open` | `LineOfAnFcoeIsOpen` | The line of an `fcoe` is not determined yet. | `undetermined: Box<Undetermined>` |
| `match-on-no-data-type` | `MatchOnNoDataType` | A constructor pattern, or an `elim`, matches on something whose type is no data type, or is stuck (the matches specification, 5.1, 12.1, 13.3). `matched`: the variable; none where what is matched on is no variable of the match. `scrutinee`: what is matched on, with its type. `head`: the head form of that type. `reason`: Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty. | `of: Box<Of>`; `matched: Option<Box<Entry>>`; `scrutinee: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `tcoe-at-a-data-type-without-indices` | `TcoeAtADataTypeWithoutIndices` | What a `tcoe` moves is an element of a data type that has no indices. | `data_type: NamedItem` |
| `tcoe-of-an-open-type` | `TcoeOfAnOpenType` | The type of what a `tcoe` moves is not determined yet. | `undetermined: Box<Undetermined>` |
| `tcoe-of-no-data-type` | `TcoeOfNoDataType` | What a `tcoe` moves is an element of no data type. | `actual: ShownTerm`; `reason: Reason` |
