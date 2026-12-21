# agda2antt-modules

What `tools/agda2antt` emits for its fixture development `tools/agda2antt/fixtures/modules`: Agda's named modules, written as AnTT modules.
Every module here is generated: its text below the `-- expect: accept` line is the converter's output, compared byte for byte by the converter's test `the_modules_fixture_emits_the_library_antt_s_fixture_gate_admits`.
The fixture gate requires every module to be admitted in full; the equations by `refl` hold Agda's values.
To regenerate the modules after a deliberate change of the converter, run that test with `AGDA2ANTT_BLESS_FIXTURES=1` and read the new text against the Agda sources.
