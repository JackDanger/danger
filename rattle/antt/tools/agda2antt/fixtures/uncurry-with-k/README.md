# fixtures/uncurry-with-k: clauses the uncurrying pass must leave alone

One small Agda module, `WithK.agda`, checked WITH Agda's K (Agda's default; `fixtures/slips` is `--without-K`, where Agda itself refuses these clauses).
Its two with-functions match a data constructor inside a declared record's pattern, the shape `src/uncurry.rs` takes apart, but AnTT's clause compiler would refuse the clause that uncurrying yields, because it never deletes an equation `a = a`:
`twice` has a constructor's field at two indices (`diag : (k : ℕ) → Diag k k` matched at `Diag a a`), and `redex` a declared index that reduces to a field that has taken its value (`d7 : (k : ℕ) → D7 k (id k)` at `D7 a a`).
`src/uncurry.rs`'s unit test reads `WithK.dump` and asserts that the pass leaves both as Agda has them.

`fixtures/redump.sh` makes the dump again, with `--agda-flags "--with-K"`.
Without `--agda-flags "--with-K"` the converter's own probe module, which is `--without-K`, may not import `WithK`.
The unit test names the with-functions by Agda's numbers (`.with-42`, `.with-70`): a change to `WithK.agda` moves them.
