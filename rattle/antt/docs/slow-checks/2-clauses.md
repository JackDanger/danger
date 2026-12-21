# 2. The cost is in compiling or confirming a match

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
`confirmation` or `clauses` is the largest phase.
A refusal says "56% went to confirming the compiled clauses, 36% to compiling the clauses, … that is work on this declaration's clauses".

**Why.**
AnTT reads a clause's right-hand side twice, and the kernel checks it twice: in the compiled function, and in the clause's equation (`elaborator/s6-what-the-kernel-is-asked.md`).
The phase says where the cost is, not that there is something to cure.

**Test.**
Hoist the longest right-hand side, as below, and take look 1 again: its share of E and of K should fall to half.

**Cure.**

```
sum (cons x r) = add (costly term of x) (sum r)   -- before

-- hoist the term, or the whole right-hand side, into a top-level definition with only variables on its left
seen x = costly term of x
sum (cons x r) = add (seen x) (sum r)
```

| `E2Long`: one right-hand side of 64 uses of `trans` | E | K |
|---|---|---|
| two clauses | 2,005 | 105 |
| a flat `elim x` (names alone under each constructor), of which the kernel is not asked again | 1,850 | 53 |
| hoisted: the body and the function | 970 and 188 | 49 and 33 |
| a `where` helper of the clause | 1,308 | 70 |
| a `let` in the clause: no cure | 2,115 | 106 |
| three clauses, one pattern nested | 2,055 | 111 |
| `elim x` with that nested pattern | 2,123 | 112 |

`E2Recursive` has the recursion above: K 101 by clauses, 48 by an `elim`, 45 and 29 hoisted.
A call of the function by its name, on a variable that the `elim` binds, is refused: `NotStructural`.

**Price.**
It wants a signature that repeats the clause's context, and the hoisted definition is abstract (entry [0](0-where.md), "Price").

**Many constructors** cost in a line: `E2Many`, K at 33 and 65 constructors, takes 213 and 438 by clauses, 60 and 106 by a flat `elim x`.

**Indices written as patterns.**
Match the value, and leave its indices as variables (`primer-pitfalls.md` §6.6).
`E2Index`: E 2,715, K 633 with patterns; E 978, K 119 without.

**Also.**
A `refl` that computes is run twice in a clause (entry [4](4-long-run.md)); a tactic's call once (entry [9](9-tactics.md)).
Very deep patterns at an indexed type cost up to the cube of the depth: peel them off in a helper.
If the match is simply large, raise `--step-limit`.
