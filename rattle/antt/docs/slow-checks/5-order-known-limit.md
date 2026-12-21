# A known limit: cost depends on the order of declarations

*For an author: entry [5](5-order.md).
[Index](../slow-checks.md).*

**The limit.**
Where conversion meets two different definitions that both unfold, neither built on the other, it has to open one first, and one choice can cost a thousand times the other (entry 5's toys).
The choice goes by the import graph and, in one module, by the order of the text.
It does not go by the run: a file alone and its directory, either order of two `use` lines, a check over the cache and one with `--no-cache` take the same steps. (At the edge of the stack, or at a chain of 4,095 imports, one road can stop where another passes.)

**What can still move a cost, or a verdict at a limit:**

- a declaration that moves past another of its module;
- an import that is added far below;
- the order of a host's own calls, for what it builds by them.

**Argued:** either choice only unfolds a definition, so nothing ill typed is admitted by it; but a tactic's call, a look-up or an implicit argument can then give another term, and a statement over it, an axiom's too, say something else.

**Tested, not proved,** while the order still went by the run:
no refusal moved but a limit's, and what two orders both admitted had the same hashes, in 22,082 declarations of AnTT's ports with their import lines reversed, and in 4,788 of two users'.
An implicit argument could get another term: in made-up texts, and in six files of one user's logic, where 31 of 62 declarations had other hashes alone than in their directory, and no status moved.
That such terms convert is argued, not run.
