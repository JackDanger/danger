# Mounts

A crate's specs normally check only with the compiler, which makes their `types` from its source. These small libraries let plain `antt` use them:

- The specs, and most of what they import, are links to the crates' own files.
- `generate.sh` writes the few types and constants that they need. Run it when a token, an instruction or a limit changes.
- The other files here stand in for definitions whose own modules import much more. Nothing checks that they agree.
