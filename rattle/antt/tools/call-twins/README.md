# call-twins

Twins, made by program, of right AnTT texts with a recursive call, and what holds two programs together over them. What they are for: `fixtures/calls/README.md`.

```
python3 tools/call-twins/twins.py OUT fixtures/surface/accept          # the twins, and OUT/MANIFEST.tsv
python3 tools/call-twins/table.py PATH/TO/antt before.tsv OUT           # a row a declaration: status, kinds, steps, hash, notes, panic, who asked, blanks left unsolved
python3 tools/call-twins/table.py PATH/TO/OTHER/antt after.tsv OUT
python3 tools/call-twins/compare.py before.tsv after.tsv                # what moved, by class; exit status 1 if a bar is broken
```

- `twins.py`: the twins of single texts. Five modes say what their source says. Three more (V, VA, VW) VARY a field inside a constructor argument of the call and decide it late; they say something else than their source, and are for holding one program against another.
- `tree.py`: the first mode for whole libraries at once.
- `libtwins.py` and `libcompare.py`: twins of real library modules, one argument of one recursive call at a time, each module checked alone in its library; and two such tables held together.
- `table.py` and `compare.py`: one program against another, declaration by declaration. The bars: no declaration of a finished text lost, no new panic. Run a program against itself first: nothing may differ, to the step and the hash.
- `twinrun.py`: a quicker look, a row a twin, with counts by mode.

A sketch STANDS if its status is `has-holes` and it leaves no blank unsolved. One that leaves a blank unsolved beside its hole keeps the status, and antt exits 1 on it.

Each script's head says what it takes and what it writes. `crates/antt/tests/calls_table.rs` runs `twins.py` with `MODES=U` on each gate; the rest is run by hand, `twins.py --cases` too.
