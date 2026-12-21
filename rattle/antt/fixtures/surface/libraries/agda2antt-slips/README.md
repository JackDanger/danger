# agda2antt-slips

What `tools/agda2antt` emits for its fixture development `tools/agda2antt/fixtures/slips`: shapes of Agda code that the converter once printed in a form AnTT refused.
Every module here is generated: its text below the `-- expect: accept` line is the converter's output, compared byte for byte by the converter's test `the_slips_fixture_emits_the_library_antt_s_fixture_gate_admits`.
The fixture gate requires every module to be admitted in full.
To regenerate the modules after a deliberate change of the converter, run that test with `AGDA2ANTT_BLESS_FIXTURES=1` and read the new text against the Agda sources.
