# bump

A bump allocator that a program can set as its global one. It needs only `core`.

- **Allocating is a plain load and store** of a thread local pointer, until the thread's chunk runs out.
- **Freeing does nothing,** so any thread may free any block, and memory is never given back.
- **A request that doesn't fit maps new pages,** and gives up the rest of the old chunk unless it is over 16 KiB.
