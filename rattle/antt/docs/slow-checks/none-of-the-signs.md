# None of the signs fits

*[The index](../slow-checks.md) has the looks and the words.*

Mostly there is nothing to do: read "When to stop" in the index.
The known faults that are left:

| what happens | way round |
|---|---|
| a declaration pays for every parameter of its sections, at each mention too (entry [0](0-where.md)) | keep out of the section what `block_parameters.unused` names, or bind the parameters as one tuple |
| a long chain of `ap` or `∙` whose left-out terms grow by a link each costs its square | name a part by a lemma |
| a chain of `let`s whose left-out indices grow by a link each costs its square, and meets the step limit at some 6,000 links in a body and 3,000 in a clause | name each index by a typed `let`, `let s : S = step n r in let o : Ok s = …`, or cut the chain into lemmas |
| hundreds of `let`s in one proof, each with a tactic's call that reads the hypotheses, cost the square or the cube of their number: some 200 lines of `rw e refl` whose side condition is the `let` before meet the step limit | name the hypothesis in the list, `rw (e, h) refl`, or split the lemma |
| a chain of rules whose result type holds a λ or a record literal over implicits, as in `seq : Stmt φ → Stmt Φ → Stmt (λ Ψ. φ (Φ Ψ))`, writes the composite's normal form at each step, and can double: a `do` block takes a second at 20 branches, and meets the step limit at some 25, or at 190 mixed binds | name the composite once, `abbrev cmp φ Φ = λ Ψ. φ (Φ Ψ)` and `Stmt (cmp φ Φ)`; or state a lemma every few steps |
| two towers of definitions over large data, each naming the call below twice at an argument that it builds, such as `suc x`, or at a closed one: `refl` can double at each level, since the kernel has forgotten that it compared the calls | name the call once by a `let`, or prove a lemma a level |
| many holes cost far more than the finished proof, and their goals take time to print | state each obligation as a lemma |
| seconds on few steps, in your own declaration: work that no step counts | put the part into a top-level function; report it |
| a chain of n definitions, each unfolding the next, costs n² in time, not in steps | keep the last one abstract, and make its parts private `abbrev`s |
| the faces of an `hcom` have to agree; large terms are costly to type | none known |
