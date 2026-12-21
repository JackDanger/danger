# agda2antt-copies

What `tools/agda2antt` emits for its fixture development `tools/agda2antt/fixtures/copies`, in which modules with parameters are applied.
Every module under `src/` is generated: its text below the `-- expect: accept` line is the converter's output, compared byte for byte by the converter's test `the_copies_fixture_emits_the_library_antt_s_fixture_gate_admits`.
The fixture gate requires every module to be admitted in full, and most end in equations proved by `refl` whose sides compute through what the module applications copied, so a copy resolved to the wrong original is refused here.
A second library of this project, `agda2antt-copies-pins` in `pins/`, is written by hand.
Its module `CopyPins` applies each copy whose clause the converter writes out (`tools/agda2antt/src/dropped.rs`) to closed arguments and states the value.
The generated modules' closing equations cannot test those clauses, because Agda stores each use of such a copy as a use of the original.
To regenerate the modules after a deliberate change of the converter, run that test with `AGDA2ANTT_BLESS_FIXTURES=1` and read the new text against the Agda sources.
