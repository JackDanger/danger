# 3. Sibling facts by `refl` each repeat one long closed computation

*[The index](../slow-checks.md) has the looks and the words.*

**Symptom.**
Several facts `test_k (heavy p) ≡ true` are each proved by `refl`, each costly, at almost the same price.

**Why.**
Each fact is checked in a task of its own, and what AnTT remembers of the calls that it has answered ends with the task.

**Test.**
First ask entry [7](7-function.md)'s question of the shared function.
In look 1 the siblings' K agree to three digits or more; in look 2 their `body` lines share the long function.
Three such facts took K 106,266, 106,254 and 106,257.

**Cure.**
Name the value, let the kernel check that it is the call's value in one place, and prove each fact along that equation.

```
shared : ℕ   -- a name for the call:  antt nf --no-cache F.antt shared  prints its value
shared = heavy 16

v : ℕ
v = suc zero   -- what nf printed

e : Id ℕ v (heavy 16)   -- the one place where the long call is run
unfolding v heavy mod3 step3 pow2 ◌+◌
e = refl

fact1 : Id Bool (test1 (heavy 16)) true
unfolding v test1 not is_zero
fact1 = J ℕ v (λ x p. Id Bool (test1 x) true) refl (heavy 16) e
```

That took K 106,240 for `e`, then 72, 61 and 92.

**Price.**
One run outside the proof, and an equation that forces the whole value, where a fact may look at a part only.
It pays from the second sibling on.
`antt nf` takes the name of a definition, opens all that it calls outside proofs, checks the file first, and stops at the step limit too.
It counts several times K's steps for the same run: where a `refl` passes, it may want a higher `--step-limit`.
For a value that is too large to print: entry [4](4-long-run.md), `--shared`.
