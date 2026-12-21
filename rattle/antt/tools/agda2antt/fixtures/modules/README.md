# fixtures/modules: Agda's named modules as AnTT modules

A small Agda development for `src/emit/modules.rs`. Its equations hold by `refl` at Agda's values.

- `Above`: a module that nothing else in the file needs is a child that uses the file. It has a data type, a nested module, a name that it also imports, and a definition of its own name beside it. `Few` is too small for a module, and `Above.Above` is called like the file.
- `Below`: modules that the file needs stand below its private module `Defs`, with what they need of the file. One is a record's. Hidden arguments are spelled like a module, like one of its names, and like a name that moved.
- `Woven`: three modules that keep their dashes, and one that does not.
- `Namesakes`: a field that is spelled like its module, a name like the AnTT library, and a definition that moves and takes the module of its name along.
- `OnlyRecord`: a file that is left with nothing but what it passes on.
- `User`, with `Other`: two modules of one name, and a type that is spelled like a module and has a constructor spelled like one of its names.

The emitted library is `fixtures/surface/libraries/agda2antt-modules`. `fixtures/redump.sh` makes the dumps again (Agda 2.8.0).
