# os

What needs an operating system, but no heap. That is `lock`, which `std`'s `Mutex` uses, `semaphore`, which its `RwLock` uses, and `thread_local`, which [`heap`](../heap/README.md) uses and `std` has under the same name.

## Big ideas

- **Taking a lock with a level is total, however often other threads take it.** That assumes a fair run, as the logic's README says. It isn't first come, first served, and nothing bounds how often a waiter is overtaken.
- **A thread local's destructor is total, and best effort.** `thread_local::ThreadLocal<T>` drops its value when a spawned thread ends, and a proof has to allow that any is skipped. The main thread runs none. It is open whether MIR's machine should make that choice, in place of this library.
- **`access::thread_local!` gives one an initializer and a safe `replace`.** Each declaration has the goal `drop_at_exit`: its value's drop ends and can't panic. That needs no answer if every drop that it reaches is total by default.
- **A value can be lent in place,** as `std`'s `with` does. It then stays until its destructor, and a borrow costs one load and one test. `specs/Lending.antt` says why no borrow needs counting.
- **`#[thread_local(uses(A))]` is dropped before `A`.** That syntax is provisional. A use of `A` has to be proved to find it alive, and a destructor's generated proof shows that only of what its thread local declares. A type marked `#[uses(A)]` can be named in place of `A`, as `std`'s `Global` is for the heap. Another crate can name `A` there if it is `pub`, and nowhere else.

## What isn't proved

`lend`'s contract doesn't say which value it gives, or when it gives none.

No contract rules out a `ThreadLocal` that loses its value, never drops it, or is live again when its static is next named.
