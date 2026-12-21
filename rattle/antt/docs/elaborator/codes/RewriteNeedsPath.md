# The findings of the kind `RewriteNeedsPath`

*Made by `tools/codes-page/codes.py --write` from the declarations in the sources. `devloop.sh` fails if they differ, so do not edit it by hand.*

Declared in `crates/antt-elab/src/matter/rewrite_needs_path.rs`. What the columns are: `README.md`.

| Code | Variant | What was found | Fields |
|---|---|---|---|
| `back-on-a-set-in-a-ruleset` | `BackOnASetInARuleset` | An entry of a `ruleset` is another set under `←`. | `set: Box<NamedItem>` |
| `back-outside-a-list` | `BackOutsideAList` | `← e` stands where a term is read, outside the list of a tactic's call. | none |
| `name-of-a-set-as-a-term` | `NameOfASetAsATerm` | A set's name, brought in as its members, stands where a term is read. (Not met: a list is no argument that can be elaborated, only its entries are.) | none |
| `ruleset-as-a-term` | `RulesetAsATerm` | The name of a `ruleset` stands where a term is read. | `ruleset: NamedItem` |
| `ruleset-entry-is-no-bare-name` | `RulesetEntryIsNoBareName` | An entry of a `ruleset` is no bare name: an applied lemma, a hypothesis, a name that `open` brings in. `back`: it stands under `←`. | `back: bool` |
| `ruleset-entry-of-a-kind-that-no-ruleset-lists` | `RulesetEntryOfAKindThatNoRulesetLists` | An entry of a `ruleset` names what is no lemma, constructor, definition or set: a data type, a record, a field. `back`: it stands under `←`. | `entry: Box<NamedItem>`; `back: bool` |
| `ruleset-entry-shared-by-constructors` | `RulesetEntrySharedByConstructors` | An entry of a `ruleset` is a name that several constructors in scope share. `entry`: the name that they share. `data_types`: The data types whose constructors share it, in the order in which the scope checker found them. (By their bare names so far: two types of one spelling, of two modules, read alike.) `back`: it stands under `←`. | `entry: Box<NamedItem>`; `data_types: Vec<NamedItem>`; `back: bool` |
