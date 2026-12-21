# A Glue the converter must refuse, not print as V

AnTT's `V r A B e` is Agda's `Glue` along `(r = i0) ∨ (r = i1)` whose `r = i1` face is the base type with the IDENTITY equivalence.
The converter writes `V` only where the `i1` face's equivalence is the cubical library's `idEquiv`, and decides that on the face's Agda term: an application of `Cubical.Foundations.Equiv.Base.idEquiv`.
The printed name cannot decide it: a definition of another module that is merely called `idEquiv` is printed `idEquiv` too wherever it is the only one imported.
`agda/Impostor/Dep.agda` postulates such a definition, some equivalence of ℕ with itself.
`Impostor/Use.agda` has `honest`, both faces the library's identity (it must come out `V i Nat Nat (…)`), and `impostor`, whose `i1` face is the other module's: a hole, with its reason.
`applied` in the same module has on its `i1` face a function applied to a pair whose second component is the library's `idEquiv` (`q .snd (ℕ , idEquiv ℕ)`): Agda hands that over as the second projection applied to `q` and to the pair, which is not the second component of a literal pair: a hole.
`ungl` is `unglue` over `impostor`'s type, which must not come out as `vproj`: a hole.
`agda/Cubical.agda` is a module of the development's own named like the library's directory; its nested modules `Foundations`, `Equiv` and `Base` give a postulated `idEquiv` the library's qualified name letter for letter, and `Impostor/Spoof.agda` puts it on the `i1` face: a hole, since the converter also asks for the module hash that Agda gives every name of the library's file.
`Impostor/Only.agda` imports the other module's `idEquiv` alone, so that it is printed bare: a hole too.
Had any of them come out as `V` or `vproj`, AnTT would admit something that means something else than the source.
They are not part of a fixture library, whose modules must all be admitted; the unit test `a_glue_face_that_is_merely_called_idequiv_is_a_hole` in `src/main.rs` emits the dumps and reads the text.

`fixtures/redump.sh` makes the dumps again, and `imported-modules.txt` lists the library modules that the dumps' names belong to, as there.
