# The reference's tests

Run these after a change to the reference, the grammar or the library. A change to `core` alone can make the reference miscompile, and `../check.sh` doesn't see that.

```sh
RUN_UNDER=COMMAND reference/tests/run.sh
```

The programs are unproved, so each runs under that command, such as a sandbox or just `env`.

| Folder | What its cases expect, on their `//=` lines |
|---|---|
| `programs/` | What they print and return, once stage 0 has built them. They share the modules in `helpers/`, and the default allocator. |
| `verdicts/` | The reference's verdict and its reason, without its checks of `main` and of sizes. |
