# libraries/opaque: an abstract definition seen from another module

`docs/elaborator/s4-bidirectional-rules.md` §4.14. `Routine` declares `echo`, which is abstract as every definition is that has no mark, and is not `unfoldable`;
a `contract`, which is an `abbrev`; and a proof `echo-meets` whose body unfolds `echo`. The three clients use it.
(The folder keeps its name from the word `opaque`, which AnTT no longer has.)

| module | verdict | what it shows |
|---|---|---|
| `Base` | accept | `ℕ`, `◌≡◌`, `refl` |
| `Routine` | accept | the declaring module: a name and a type for everybody, the body for the declarations that ask |
| `Client` | accept | computes with the contract and uses the proof by its statement; `echo` and `echo-meets` stay shut |
| `ClientLooksInside` | reject | `refl` at `echo zero ≡ zero`: to another module `echo zero` is stuck |
| `ClientUnfolds` | reject | `unfolding echo`: `Routine` does not mark `echo` `unfoldable`, so only `Routine` and the modules below it may unfold it |
| `Shown` | accept | `sh`, abstract and `unfoldable` |
| `ANameBeingDeclaredHidesAPathOnItsLine` | reject | under `opaque : Type 1`, `unfolding opaque.Shown.sh`: the name that is being declared hides the library of its spelling |
| `ANameBeingDeclaredHidesAPathAfterUnfold` | reject | the same after `unfold` |
| `BehindPackageANameBeingDeclaredHidesNoPath` | accept | `package.opaque.Shown.sh` is read in both places, and in a term |
