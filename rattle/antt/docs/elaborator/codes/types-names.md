# The types of fields that `crates/antt-elab/src/matter/names.rs` declares

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

How to read them: `README.md`.

## `FaultOfAnAnchor`

What is wrong with the anchor of a name that stands in no text.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `no-ticket-of-the-table` | `NoTicketOfTheTable` | It is a ticket, and the table has given out no such one. | none |
| `not-between-characters` | `NotBetweenCharacters` | It is a range that does not start and end between characters. | none |
| `outside-the-text` | `OutsideTheText` | It is a range that lies outside the text. `bytes`: so many bytes the text has. | `bytes: usize` |

## `GivenAsAnAnchor`

What was given as the anchor of a name that stands in no text. (In numbers, and not as a place: it is refused because it is none, so nobody is to look it up in the text.)

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `bytes` | `Bytes` | A range of the text, in bytes. | `start: u32`; `end: u32` |
| `ticket` | `Ticket` | A ticket, by its number. | `number: u32` |

## `ReadAlone`

What a word is read as where it stands by itself, if not as a name.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `hole` | `Hole` | A hole: it begins with `?`. | none |
| `malformed-numeral` | `MalformedNumeral` | A numeral that is ill made. | none |
| `numeral` | `Numeral` | A numeral. | none |
| `reserved-word` | `ReservedWord` | A reserved word. | `word: Rw` |
| `start-of-a-comment` | `StartOfAComment` | The start of a comment: it begins with `--`. | none |

## `WhyNoName`

Why a string is no name, or why a name is not minted at a place.

| Form | Variant | What it says | Fields |
|---|---|---|---|
| `anchor-is-no-place` | `AnchorIsNoPlace` | The anchor of a name that stands in no text is no place of the table's. `name`: the name, in its canonical spelling. | `name: Quoted`; `anchor: GivenAsAnAnchor`; `fault: FaultOfAnAnchor` |
| `atom-of-an-operator-is-no-name` | `AtomOfAnOperatorIsNoName` | An atom of an operator that is made of pieces is read, by itself, as something else than a name. `operator`: what the pieces spell. | `atom: Quoted`; `operator: Quoted`; `read_alone_as: ReadAlone` |
| `canonical-spelling-would-hold-no-name` | `CanonicalSpellingWouldHoldNoName` | The string is held to be a canonical spelling. As an operator's it would hold an atom that is read, by itself, as something else than a name. | `spelling: Quoted`; `atom: Quoted`; `read_alone_as: ReadAlone` |
| `empty` | `Empty` | The string is empty. | none |
| `handed-over-escaped` | `HandedOverEscaped` | The string is a name as a text writes it, escaped, where the name itself was to be handed over. | `text: Quoted` |
| `holds-a-mark-of-the-escape` | `HoldsAMarkOfTheEscape` | The characters that were handed over as one atom hold a `«`, a `»` or a `◌`. | `characters: Quoted` |
| `holes-and-parts-do-not-alternate` | `HolesAndPartsDoNotAlternate` | In a word that is to bind an operator's name, holes and parts do not alternate. | `name: Quoted` |
| `made-otherwise-before` | `MadeOtherwiseBefore` | A name was made at this place before, and it was another. | `before: Quoted`; `now: Quoted` |
| `more-than-one-word` | `MoreThanOneWord` | antt reads more than one word in the string. | `text: Quoted` |
| `no-canonical-spelling` | `NoCanonicalSpelling` | The string is held to be a canonical spelling, and what its pieces would make is no name. `why`: The refusal of what the pieces would make: a message whose matter is `name-refused` in its turn; or its words alone, where that refusal holds the lexer's (`HeldMessage` goes two levels deep and no more). (Held as a message, and not as a `WhyNoName`, so that the type does not hold itself.) | `spelling: Quoted`; `why: HeldMessage` |
| `not-lexed` | `NotLexed` | antt's lexer refuses the string. `refused`: The lexer's refusal. In words alone where it names a place: that is a place of the string that was handed over, which nobody is to look up in a module's text. | `text: Quoted`; `refused: HeldMessage` |
| `nothing-but-space-or-a-comment` | `NothingButSpaceOrAComment` | antt reads nothing in the string but space or a comment. | `text: Quoted` |
| `outside-the-use-in-hand` | `OutsideTheUseInHand` | The place lies outside the use of syntax that the plug-in was called for. `use_start`: where the use begins. `use_end`: where it ends. | `start: u32`; `end: u32`; `use_start: u32`; `use_end: u32` |
| `part-is-no-name` | `PartIsNoName` | A part of a word that is to bind an operator's name is read, by itself, as something else than a name. | `name: Quoted`; `part: Quoted`; `read_alone_as: ReadAlone` |
| `pieces-do-not-alternate` | `PiecesDoNotAlternate` | The pieces that were handed over do not alternate between holes and atoms, or have none of the one or of the other. `spelled`: what the pieces spell. | `spelled: Quoted` |
| `place-holds-other-text` | `PlaceHoldsOtherText` | The text at the place that was given for a name is not the name's characters. `name`: the name, in its canonical spelling. | `name: Quoted`; `there: Quoted` |
| `place-is-no-piece-of-the-text` | `PlaceIsNoPieceOfTheText` | The place that was given for a name is no piece of the text. `name`: the name, in its canonical spelling. | `name: Quoted`; `start: u32`; `end: u32` |
| `read-as` | `ReadAs` | antt reads the string as one token that is no name. | `text: Quoted`; `token: Token` |
| `reserved-word` | `ReservedWord` | antt reads the string as one reserved word: one that no escape makes a name of (`deriving`), or any, with space or a comment around it. | `text: Quoted`; `word: Rw` |
| `space-or-a-comment-around` | `SpaceOrACommentAround` | There is a space or a comment around the name. | `text: Quoted` |
| `underscore` | `Underscore` | The string is `_`. | none |
| `written-otherwise-in-a-text` | `WrittenOtherwiseInAText` | The string is a name only as an atom's characters: a text writes that name otherwise. `written`: how a text writes the atom of these characters. | `text: Quoted`; `written: Quoted` |
