# What is known of a crate

The passes after elaboration read items and bodies that an earlier pass may have got wrong. This crate tests them once, and then its readers can't fail.

- `Known` is a crate's items and one function's own, with the marks of those that `types::Tested` has passed. `Scope` is a table that has been tested against them.
- `admit` tests the bodies that one function becomes, and gives an `Admitted`, which the borrow checker and lowering share.
- `admit_all` adds what lowering needs, and gives a `Function` or a `Coroutine` for each body. `admit_item` gives a `Declared` for an item's header, and `InView` and `BuiltIns` serve the rest. Lowering takes only these handles.
- Both require that each body's handles are in range, which elaboration proves. `admit_unproved` tests that, for a body made by hand.
- A failed test is an internal error. `specs/World.antt` has the words that contracts pass on.

`admit`, `admit_all`, `admit_item` and `view_with` accept exactly what `specs/Admissible.antt` describes, whatever was tested before. It isn't proved that elaboration gives only such bodies. Only the libraries and the programs in `tests/` show that, so such a refusal is still an open way to fail.
