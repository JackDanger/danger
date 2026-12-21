# agda2antt-cubical-slips

What `tools/agda2antt` emits for its fixture development `tools/agda2antt/fixtures/cubical-slips`: shapes of Agda code over the cubical library for which the converter once printed text that AnTT admitted and that meant something else.
Every module here but `Cubical.Core.Everything` is generated: its text below the `-- expect: accept` line is the converter's output, compared byte for byte by the converter's test `the_cubical_slips_fixture_emits_the_library_antt_s_fixture_gate_admits`.
The modules under `Slip/` are the development's own; those under `Agda/` and `Cubical/` are the parts of Agda's built-in library and of the cubical library that they reach.
`Cubical/Core/Everything.antt` is a copy of the hand-written support module of `port/cubical/src`, which the same test requires to equal the port's file: a change of that file in the port needs this library regenerated in the same change.
The fixture gate requires every module to be admitted in full.
To regenerate the modules after a deliberate change of the converter or of the support module, run that test with `AGDA2ANTT_BLESS_FIXTURES=1` and read the new text against the Agda sources.
