# A second reading

What a text means must not turn on how AnTT happens to read it.
`run.py` reads each text twice, the second time with some of those accidents turned the other way, and asks the kernel whether the two readings convert.

```
cargo build --release -p antt --config tools/cfg/second-reading.toml &&
  python3 tools/second-reading/run.py "${CARGO_TARGET_DIR:-target}/release/antt" /tmp/second-reading lib lib/native-text port/cubical port/seplogic
```

The whole gate runs the controls alone. A nightly job that is not in this tree runs the rest.

## The flips

| flip | what is turned |
|---|---|
| `nodes`, `nodes=N` | each arena of surface terms begins with some idle nodes, so the numbers of nodes move |
| `share` | no definition shares a node with another |
| `fresh` | each task begins on an evaluator that has loaded and kept nothing; `fresh.sh` holds the cache's files to those of a run without it |
| `cases` | the cases of a match are read from the last constructor to the first (not at a type with a path constructor, in an `elim` with a motive, or at the root of a `mutual` block) |
| `faces` | where a text is read once for each side of `φ ∨ ψ`, the last side comes first |
| `waits` | what solutions have woken is taken up from the other end |
| `leave` | no comparison is left to the kernel |
| `alone` | a function's signature is read once more with no body in sight (not in a `mutual` block, nor with an `unfold … in`) |
| `lists` | a tactic's list is reversed, where it is the call's first argument. This is a control: the order is part of the text, so what moves is counted and is no fault |

`--twin` turns no switch: it writes out the blanks that `antt info` can write, and keeps an edit even if it moves an item.
A function or a `mutual` block that is refused under the flips is read again without them, so that it hides nothing that rests on it.

## The lines

A line on an item has a kind, a name, the word `below` if it follows from another line, and as a rule the first place where the two terms part.

| kind | what it says | the run fails |
|---|---|---|
| `type`, `data`, `record`, `seal` | a statement, a declaration, or what a definition unfolds under has moved | yes |
| `body`, `undecided` | two bodies do not convert, or the kernel could not tell; then who reads the body: `open` (all), `unfoldable`, `unfolded` (an admitted item of this run unfolds it), `shut` | unless `shut` |
| `verdict` | another status | unless a limit made it |
| `fell` | refused only under the flips | unless a limit made it |
| `not held` | the kernel did not take the first reading's item, or the item came from the cache | yes |
| `no report` | a run died, or a project was not read whole | yes |
| `not read` | a single text ended with status 1 or 3 before it had a first reading; for a twin, the file is no module | no |
| `count` | items; how often each flip was asked for while on | no |

## For a host

A host that links such a build sets the variables itself: `ANTT_READING_OUT=FILE` for the first run; `ANTT_FLIP`, `ANTT_READING_IN=FILE` and `ANTT_READING_REPORT=FILE` for the second, which ends the process when its first check is over. Of a host that makes several checks only the first is read twice.
`ANTT_READING_OF=PREFIX` keeps to the items whose names begin so, and `ANTT_READING_SHUTS_THE_CACHE=1` writes nothing into the cache; the text itself must not be there.
`antt info FILE` under `ANTT_READING_TWIN=FILE` makes the twin and its report.

## What it does not see

A text against its instance, or against a respelling that no flip makes (names, `abbrev`s, a `where` function at the top level); what a host builds against what a text says; an edit under the cache; a readable body, or a `mutual` block's signatures, that a limit stopped under the flips.
Of a single text, `shut` is said also where a child module that the run did not read unfolds the body.
It can cry wolf at an `unfold … in` that is read once for each case or side, whose constants go by the order of reading, and at a twin that writes one case's blank for all cases.
It finds only what its texts can show: a fault that needs a rare text needs that text.
