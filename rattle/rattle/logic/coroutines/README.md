# Coroutines

A coroutine's body is proved from top to bottom, as any other body is. Each label is a place where that proof could also have started. So one theorem, `coroutine_implements`, gives the contracts of the functions that resume and drop it.

| File | What it has |
|---|---|
| `Types` | What a coroutine's type owns |
| `Suspending` | The judgment for a body with labels in it |
| `Functions` | The theorem |
| `Frames`, `Labels` | The frame, and the code that saves and restores locals |
| `Steps`, `Calling` | Steps for a proof by hand |

`../contracts/tests/src/Async` has examples, and `../futures` has the rules for an `async fn`'s generated proof.
