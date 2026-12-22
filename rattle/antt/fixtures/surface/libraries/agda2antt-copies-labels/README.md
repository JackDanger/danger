# agda2antt-copies-labels

What `tools/agda2antt` emits with `--qualified-labels` for three roots of its fixture development `tools/agda2antt/fixtures/copies` (`Neighbor`, `UsePerm`, `AtValue`) and the modules they use: every record field's label carries its record's module and name (`Neighbor-R-fst0`).
Every module under `src/` is generated: its text below the `-- expect: accept` line is the converter's output, compared byte for byte by the converter's test `with_qualified_labels_the_copies_fixture_emits_the_library_antt_s_fixture_gate_admits` (`tools/agda2antt/src/main.rs`).
AnTT's fixture gate requires every module to be admitted in full.
To regenerate the modules after a deliberate change of the converter, run that test with `AGDA2ANTT_BLESS_FIXTURES=1` and read the new text before committing it.
