# wip/inbounds: integration build triage

Built: wip/integration aaea20c9a plus fixes, dev compiler from dev/seed.sh.

## Open

1. **Bootstrap order, `library/core/src/ptr.rt:149`, from 1757689c5:**
   `error: unknown lang item` on `#[lang = "with_addr_inbounds"]`.
   - The trusted stage 0 (fork/danger 8ddc9af6a) doesn't know the lang item that 7dd380acc adds.
   - Handled by `dev/seed.sh` (c6f773d8b). A push to fork danger needs a bootstrap from such a seed.

No other errors in stages 1–3. Stage 3's proofs did not run: `checked_logic` stops at a wip/dialect proof error.
