# From a simple spec to a fast, proved program

Work in this order. Redoing proofs after a change of design is the largest avoidable cost.

1. **Settle the claim.** Ask what a lazy or hostile program could return and still meet it, such as one that ignores an IO error. Note what it leaves free: order, algorithm, layout and rounding.
2. **Run, test and time before proving.** Add a second `rattle_binary` for this, with `proved = False`, `o3 = True` and `whole_program = True`. Test against an independent implementation, and test each inner contract that you plan. Such a build checks no index or overflow. Edits rename goals, so prove once the design holds still.
3. **Write the plain version first.** It follows the spec function by function, and gives you lemmas and an oracle. The fast version gets the same contract text. Give each of its stages a contract on what its result means, and not on how it is stored.
4. **Keep heuristics out of the proof.** A search, an ordering or a schedule needs only bounds and termination. Pass its result through a narrow function whose `requires` asks for validity, or check each guess at run time and fall back to a slow path. Give a structure that is only for speed a `Model` that forgets it.
5. **Put the mathematics in AnTT lemmas that cite no goal,** so that answers are a line or two. A crate's `lemmas/` can be imported by other crates.
6. **Shape code for proofs.** Write small functions with named clauses, since `#[inline(always)]` usually removes the call. Put wide loads, stores and lane types in one small crate. Label loops, and `return` in the arms of a large `match`.
7. **Keep checks short.** A build reproves the whole of an edited crate, so split at about a thousand lines. Each declaration has a step limit that can't be raised. Cut a long answer into lemmas over `needs.f-at-GOAL`, the type of that goal's `known`, and make large definitions `unfoldable` instead of `abbrev`.
8. **Look for speed in this order:** algorithm and data layout, allocation, branches, SIMD, threads, assembly. Measure each trick alone, and drop what is within noise before proving it. `std::thread::join` over disjoint slices costs few proof lines.
9. **Read O3's notes and the disassembly.** A function that O3 declines isn't optimized, and only a note says so. Keep a hot loop in a function of its own, move cold paths out, and copy fields to locals. On `Simd`, casts from or to floats, integer division, and swizzles whose indices aren't literals go a lane at a time.
10. **For floats, budget the error on paper first,** and test extreme inputs. Prove one lemma for each operation, that its result is near a real value, and compose them. Let the cases of a branch overlap by a margin, so that either rounding is allowed. `Simd` and `MaybeNan` have no goals about NaN.
11. **Use `asm fn` last,** for whole loops. It is never inlined, and an unproved build runs its reference body, so time it from a proved one. See `rattle/logic/assembly/README.md`.
12. **Finish by planting bugs,** and see each proof fail. Time inputs that you didn't tune on, both large and tiny.

Keep a short file of notes: the contracts that are settled, the goals that are open, and the lemmas that you have. `rattle/examples/zlib` and `rattle/examples/ray_tracer` have a plain version and a fast one, and `rattle/examples/exprc` has contracts by stage. Their READMEs explain how.
