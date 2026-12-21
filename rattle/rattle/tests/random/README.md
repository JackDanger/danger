# Random programs

`random_program` prints a random program of two crates, for testing the front end.

Names come from small pools, so that modules, imports, impls and variables compete for them, and every function, constant and impl logs a number of its own. The generator knows nothing of scopes, types or moves, so most lines of a new program are wrong. Blanking the lines that the compiler refuses, until it accepts the rest, gives a program that runs.

Such a program has no floats, threads, linear types, contracts or lifetime parameters. Given one of the topics in `src/topics/`, the generator instead prints many small cases in the Rust dialect, which build on `support.rt`. A `// twin:` comment gives its line's spelling for another compiler.

`sample/` holds one pruned program and its log. Don't regenerate the log with the compiler that it tests.
