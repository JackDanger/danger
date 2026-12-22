# wip/simd: integration build triage

Built: wip/integration aaea20c9a plus fixes, dev compiler from dev/seed.sh.

## Open

1. **Bootstrap order, `library/core/src/num/wide.rt:78` and `library/core/src/num/bits.rt:50` (5 macro expansions), from 06ae76f62:**
   `error: this calls an intrinsic that doesn't exist, or has another signature`.
   - The trusted stage 0 doesn't know `carryless_mul` or `widening_carryless_mul`. Your own commit message expects this ("once a compiler that knows them is the seed").
   - Handled by `dev/seed.sh` (c6f773d8b).

No other errors in stages 1–3. Stage 3's proofs did not run: `checked_logic` stops at a wip/dialect proof error.
