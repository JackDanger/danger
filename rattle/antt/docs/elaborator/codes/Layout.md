# The findings of the kind `Layout`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/layout.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `line-between-two-blocks` | `LineBetweenTwoBlocks` | A line begins inside the block that it follows, left of that block's items and right of the enclosing block's. `items_column`: where the items of the block that it follows begin. `enclosing_column`: where the items of the enclosing block begin. | `column: u32`; `items_column: u32`; `enclosing_column: u32` |
| `line-in-a-block-opened-too-far-left` | `LineInABlockOpenedTooFarLeft` | A line would go on a block that was opened at or left of a block around it, and does not begin right of that one's items. `items_column`: where the items of the block that it would go on begin. `enclosing_column`: where the items of the block around that one begin. | `column: u32`; `items_column: u32`; `enclosing_column: u32` |
| `line-left-of-the-first-declaration` | `LineLeftOfTheFirstDeclaration` | A line begins left of the file's first declaration. | `column: u32`; `first_column: u32` |
| `line-under-a-module-header-with-no-where` | `LineUnderAModuleHeaderWithNoWhere` | A line is indented under a `mod` header that does not end in `where`. | `header_at: crate::message::Place` |
| `line-with-a-bracket-open` | `LineWithABracketOpen` | A line begins at or left of the enclosing block's column while a bracket is open. | `column: u32`; `block_column: u32`; `opener: Token`; `opened_at: crate::message::Place` |
