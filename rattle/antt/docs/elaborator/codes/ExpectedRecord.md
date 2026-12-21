# The findings of the kind `ExpectedRecord`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/expected_record.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `match-argument-of-a-call-is-at-no-record-type` | `MatchArgumentOfACallIsAtNoRecordType` | Where the pattern has a tuple or a record, a recursive call passes something whose type is no record type with the pattern's field: so antt cannot go down into it, to see whether the call passes a part of the pattern (the matches specification, 11.8). The error's place is the call. `call`: the recursive call. `value`: what the call passes at that place, and its type. `head`: the head form of that type. `reason`: Where the type is stuck on a definition that does not unfold here: which, and what to do about it. Otherwise empty. | `of: Box<Of>`; `call: Box<Call>`; `value: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `match-records-pattern-at-no-record` | `MatchRecordsPatternAtNoRecord` | A record's pattern stands at a type that is no record type (the matches specification, 8.1, 4.7, 13.3). The fields are as of a tuple pattern's refusal. | `of: Box<Of>`; `matched: Option<Box<Entry>>`; `slot: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `match-tuple-pattern-at-no-record` | `MatchTuplePatternAtNoRecord` | A tuple pattern stands at a type that is no `×` type: no record type at all, a declared record, or a record type with other labels (the matches specification, 8.1, 4.7, 13.3). `matched`: the argument or the field at which the pattern stands, where that is a variable of the match. `slot`: what stands at the pattern's place, with its type. `head`: the head form of that type. `reason`: Where the type is stuck on a definition that does not unfold here: which, and what to do about it (`Elab::waits_on`). Otherwise empty. | `of: Box<Of>`; `matched: Option<Box<Entry>>`; `slot: Box<Valued>`; `head: HeadKind`; `reason: Reason` |
| `open-at-no-record` | `OpenAtNoRecord` | An `open` line opens a value that is of no record type, or of another than a front end says. `opens`: the declared record that a front end names for the value; a text names none. | `opens: Option<NamedItem>`; `actual: ShownTerm`; `reason: Reason` |
| `opened-field-of-no-declared-record` | `OpenedFieldOfNoDeclaredRecord` | A record opens a field whose type is no declared record. | `actual: ShownTerm`; `reason: Reason` |
| `pattern-of-a-record-at-no-record` | `PatternOfARecordAtNoRecord` | A record's pattern binds at a type that is no record type. | `expected: ShownTerm`; `reason: Reason` |
| `position-at-an-open-type` | `PositionAtAnOpenType` | `.k` projects from something whose type is not determined yet. | `asked: u32`; `undetermined: Box<Undetermined>` |
| `position-at-no-product` | `PositionAtNoProduct` | `.k` projects from something that is of no `×` type and no record type. | `asked: u32`; `actual: ShownTerm`; `reason: Reason` |
| `projection-at-an-open-type` | `ProjectionAtAnOpenType` | `.f` projects from something whose type is not determined yet. | `field: NamedItem`; `undetermined: Box<Undetermined>` |
| `projection-at-no-record` | `ProjectionAtNoRecord` | `.f` projects from something that is of no record type. | `field: NamedItem`; `actual: ShownTerm`; `reason: Reason` |
| `record-value-at-an-open-type` | `RecordValueAtAnOpenType` | `record { … }` is checked against a type that is not determined yet. | `undetermined: Box<Undetermined>` |
| `record-value-at-no-record-type` | `RecordValueAtNoRecordType` | `record { … }` is checked against a type that is no record type. `at_a_universe`: the type is a universe: a record TYPE may have been meant. | `expected: ShownTerm`; `at_a_universe: bool`; `reason: Reason` |
| `tuple-at-a-declared-record` | `TupleAtADeclaredRecord` | A tuple is checked against a declared record. | `expected: ShownTerm`; `reason: Reason` |
| `tuple-at-a-labeled-record` | `TupleAtALabeledRecord` | A tuple is checked against a record type with no name whose fields have labels, `fields`. | `expected: ShownTerm`; `fields: Vec<NamedItem>`; `reason: Reason` |
| `tuple-at-an-open-type` | `TupleAtAnOpenType` | A tuple is checked against a type that is not determined yet. | `undetermined: Box<Undetermined>` |
| `tuple-at-no-product` | `TupleAtNoProduct` | A tuple is checked against a type that is no `×` type and no record type. `a_lambda_was_meant`: the first component is a λ, and the type a function or path type. | `expected: ShownTerm`; `reason: Reason`; `a_lambda_was_meant: bool` |
| `tuple-pattern-at-a-labeled-record` | `TuplePatternAtALabeledRecord` | A tuple pattern binds at a record type with no name whose fields have labels, `fields`. | `expected: ShownTerm`; `fields: Vec<NamedItem>`; `reason: Reason` |
| `tuple-pattern-at-no-product` | `TuplePatternAtNoProduct` | A tuple pattern binds at a type that is no `×` type and no record type. | `expected: ShownTerm`; `reason: Reason` |
