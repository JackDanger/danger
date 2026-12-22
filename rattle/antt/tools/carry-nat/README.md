# carry-nat: the statements that `lib/native` carries from std's ℕ

`python3 tools/carry-nat/carry_nat.py` (from the AnTT folder, or with the AnTT folder as its one argument; no dependencies) writes two files of the library `native`, whole:

- `lib/native/src/Laws.antt`: the record `CoreNatLaws`, a field for each statement;
- `lib/native/src/Nat.antt`: the two structures and the path between them that the structure identity principle gives, std's instance of the record (each field names std's lemma), the one `subst` along the path, and each lemma exported under std's name.

To change either file, change the program: a hand edit is lost at the next run.
With `--check` the program writes nothing and exits 1 if either file has other words than it would write, however they are laid out; AnTT's gate (`devloop.sh`) runs that.

It reads only the signatures of `lib/src/Nat.antt`.
A `pub` signature is taken when it has no universe level of its own and every word of it is one of its own binders or stands in the program's `VOCABULARY`: the fields of `NatStr` (`lib/native/src/Str.antt`), what `Laws.antt` defines over them (`one`, `two`, `three`, `◌<◌`, `◌∣◌`), and the logic that both files import.
The signature's text after its marks goes into the field unchanged, and into the export unchanged but for the binders that the program's `EXPLICIT` makes explicit (below), so a statement cannot drift from std's.
An export whose statement mentions `one`, `two` or `three` gets an `unfolding` line that names the greatest of them, since `Laws.antt`'s numerals are not `abbrev`. In `Laws.antt` each numeral's own line names the one below it.
No proof is read or copied.
Beside the lemmas the record has the clauses of std's definitions (the program's `CLAUSES`: `add-zero`, `add-suc`, …), which hold at std's ℕ by computation and so have no lemma there; most do not hold by computation over the native operations.

Run it again after `lib/src/Nat.antt` gains a lemma, then check both files under `--allow-native-ext nat`. Run `antt fmt` on what it writes.
Its last line says how many statements were taken and names the ones left.

What it leaves, and where in `lib/native/src` that is instead (the 15 definitions `one two three ◌+◌ ◌*◌ pred ◌-◌ ◌^◌ min max ◌%◌ ◌/◌ ◌<◌ ◌∣◌ Fin` all have their counterparts in the extension's module, `Prim.Native.Nat`):

| what | why | where |
|---|---|---|
| `ℕ_discrete`, `dec_le`, `dec_lt`, `dec_dvd`, `Fin-discrete` | decisions are run, and a carried one would count in unary | `Decide.antt`, by the native comparison |
| `le_ind`, `Nat.rec`, `Nat.repeat` | each has a universe level of its own, which a record's field cannot have | `Decide.antt`, std's clauses |
| `Fin.zero`, `Fin.succ`, `Fin.val_path`, `Fin.succ-ne-zero`, `Fin.succ_inj`, `le_prop_refl` | they speak of definitions, not only of the structure | `Fin.antt` and `Decide.antt`, over `native.Fin`'s record |
| `le_prop` | the equivalence of the two orders needs it first | `Bridge.antt` |

The 23 names of the program's `EXPLICIT` are carried and exported, but not in std's signature to the letter: AnTT refuses that over the native operations (the comment there says why), so the export takes the arguments that the table names explicitly, each in its place.
At a use `_` finds them: `dvd_trans _ h k` (`lib/native/src/Examples.antt` uses each once).
A new lemma of `lib/src/Nat.antt` of that kind gets a line in the table, with those arguments.
