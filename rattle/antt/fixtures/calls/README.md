# Texts at the recursive call

A corpus of attacks on the spot where a recursive call is served: 123 texts, and two nets of 68 and 41 small ones. The compiler of matches reads the calls from a clause's text, places a recursion's node by them, and serves each call from the node's hypothesis (`docs/elaborator/matches/`, section 11; 11.8 for the serving). A call's blanks, its holes, and terms whose types wait for them all meet there.

The texts were laid down against the compiler before that one, which turned a call into an induction hypothesis of a split and compared the call's arguments with what the hypothesis kept. A known fault lived there: where the call was not that hypothesis, AnTT computed with a term at a type that the term lacks. Their names and head comments speak that compiler's language ("kept", "carried", "attempt", "pass").

**What they hold now:** no text draws a fault, a panic or an internal error, and each gets the verdict that the rules give it. Many are right texts that a row of our table of what is refused that was admitted before refuses, often before the call is reached.

**They are no fixtures of the accept and reject gates.** No project file governs this folder.

- `TABLE.tsv` has a row for each text: its name, what a right antt says of it, and what antt said by a run (the heads say of which day).
  - The verdicts: `accept`; `accept-with-holes` (under `--allow-holes`); `reject KIND`, the first refusal's kind; `fault`, exit status 3; `accept panic`, admitted with a panic printed on the way.
  - "A right antt" is one that goes by `docs/elaborator/matches`. The second field is what pins. Where the two fields differ, AnTT is at fault.
- `TWINS-REFUSED.tsv` lists the twins of the accept fixtures that AnTT refuses (see below).
- `nets/` holds many small texts to a file. A line `@@@@ NAME<tab>VERDICT` begins a text, and AnTT is held to that verdict. Each file's head says where its texts come from.
- `crates/antt/tests/calls_table.rs` holds AnTT to the tables: of each text it says the one verdict or the other. So nothing gets worse unseen, and a cure needs no edit here.

**When a text's fault is cured,** set its third field to the second. When a row of 21.2 is taken back, the texts that its line in a table's head names go back to `accept`.

## Twins

`tools/call-twins/twins.py` makes twins of right texts: with an `unfold … in` at the head of each clause that has a recursive call (mode U), with an argument stuck behind a blank that later text decides, with an argument a late blank, with an argument a hole. Its head says how. `tools/call-twins/README.md` says how one program is held against another over them. They were made for the compiler before this one, in which a blank of a call had its value from a first reading of the clause, and mode U kept that reading from being carried; now a body is read once (9.7), and a twin of mode U is one more spelling of its source.

The last test of `calls_table.rs` runs mode U over every accept fixture on each gate. The other modes are many (some 9,600 twins for the accept fixtures) and not all of them are right texts, so they are run by hand, one program against another, and held together twin by twin: as before, or better.
