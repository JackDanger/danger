# Parallel work on chunks

`each_chunk` runs a closure on each chunk of a slice, each on a thread of its own, and ensures the closure's postcondition for every chunk. `number_rows` uses it to fill an image by rows, and proves what each pixel ends as.

It is safe code over `thread::join`, whose contract has both closures' postconditions. `specs/Lib.antt` says what a chunk is, and `proofs/Halves.antt` that a list's chunks are those of its two halves. It isn't proved to end.

```sh
bazel build //examples/chunks
```
