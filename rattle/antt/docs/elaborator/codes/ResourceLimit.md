# The findings of the kind `ResourceLimit`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/resource_limit.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `formatting-would-indent-too-far` | `FormattingWouldIndentTooFar` | The formatter would indent a line by more columns than it may (`fmt::MAX_INDENT`). It says nothing of whether the text type-checks. The error's place is the line's first token or comment. `columns`: by so many columns the line would be indented. `most`: the most that the formatter indents a line by. | `columns: usize`; `most: usize` |
| `no-number-left-for-a-block` | `NoNumberLeftForABlock` | A front end's builder has no number left for a `mod _` block. | none |
| `operators-nest-too-deep` | `OperatorsNestTooDeep` | The operators of an expression nest deeper than the stack lets the operator parser follow. The error's place is the item at which it gave out, or the whole expression. `stack_mib`: the stack that the checker runs with, in whole MiB. | `stack_mib: u64` |
| `set-stands-for-too-many-entries` | `SetStandsForTooManyEntries` | A set in a tactic's list stands for more entries than antt writes out. The error's place is the set's name. `most`: the most entries that a name may stand for. | `set: Box<NamedItem>`; `most: usize` |
| `stack-ran-out-on-a-first-reading-of-a-file` | `StackRanOutOnAFirstReadingOfAFile` | The checker's stack ran out where a file was read with nothing elaborated, to find which modules it names. The error's place is the start of the text. | none |
| `taking-in-the-work-of-a-lower-step-met-a-limit` | `TakingInTheWorkOfALowerStepMetALimit` | Taking in what a lower step of the build wrote of a module went over one of this run's limits. There is no text to check in its place. | `module: Box<NamedModule>`; `limit: Option<Limit>`; `why: Box<NotYet>` |
| `text-nests-too-deep-to-read` | `TextNestsTooDeepToRead` | The text is nested deeper than the stack lets the reader follow: the lexer where plug-ins' syntaxes nest, the parser, the formatter, or the walk that lists a term's names. `stack_mib`: the stack that the checker runs with, in whole MiB. | `stack_mib: u64` |
| `work-of-a-lower-step-made-under-higher-limits` | `WorkOfALowerStepMadeUnderHigherLimits` | What a lower step of the build wrote of a module was made under another step limit than this run's, with more memory or arena, or for one memory limit alone (which may be lower than this run's), and there is no text to check again under these. `limit`: the limit that does not fit: of steps, of memory, or of the arena. | `module: Box<NamedModule>`; `limit: Limit`; `why: Box<NotYet>` |
