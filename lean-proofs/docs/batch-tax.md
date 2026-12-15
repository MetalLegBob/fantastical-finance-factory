# Batch: Tax lanes (targets 11, 12, 13, 23, 28, 67)

2026-12-14 (overnight). Model: `rust/fff_tax` (namespace `fff_tax`, Lean
`lean/FffTax`), stand-ins `rust/stand-ins-tax` (a copy of `rust/stand-ins` plus additions, and an
`amm` stand-in crate). Proofs: `lean/FffProofs/TaxLive.lean` (machine-translated live helpers) and
`lean/FffProofs/TaxLanes.lean` (hand transcriptions of the five taxed lanes and the split).
Every theorem is audited in `FffProofs/Axioms.lean` (standard axioms only, no `sorry`).

## What is live code and what is a transcription

| Code | How it is in Lean |
|---|---|
| `EpochState::get_tax_bps` (state/epoch_state_reader.rs:124-131) | **live**, Aeneas (FffTax) |
| `classify_faction_pool`, `oriented_reserves` (helpers/faction_pool_reader.rs:29-60) | **live**, Aeneas (FffTax) |
| `calculate_tax` (helpers/tax_math.rs:34-51) | **live**, Aeneas (FffTax; definitionally the FffPure copy, `calculate_tax_same`) |
| `split_distribution` (tax_math.rs:77-106) | **live**, Aeneas (FffPure, same pinned file) |
| `derive_taxes` (epoch tax_derivation.rs) | **live**, Aeneas (FffEpoch) |
| the five taxed lanes: `swap_sol_buy`, `swap_sol_buy_wsol`, `swap_sol_sell`, `swap_spl_buy`, `swap_spl_sell` | **transcribed by hand** (TaxLanes.lean; Aeneas fails, B1) |
| `execute_split_distribution` (helpers/split.rs:33-123) | **transcribed by hand** (B2) |
| `consume_pause_end_slot` (consume_randomness.rs:102-105) | **transcribed** (Carnage batch's `pauseEnd`, reused) |
| genesis rates (initialize_epoch_state.rs:57-60) | read (stated as hypotheses of `genesis_fields_live`) |

The hand copies keep every `require!` in live order, every value-moving CPI (source, destination,
amount) and every checked arithmetic step, and use the live `calculate_tax` / `split_distribution`
for the numbers. They drop account metas, signer seeds, events and instruction-data byte layout.
Each definition's doc comment cites the pinned lines (pinned copies = live at `09fa2c6fc`; all
eleven new copies are byte-identical to the live files, `pins.toml`).

## Named assumptions (used only through `TaxLanes.step`)

| Name | Assumption |
|---|---|
| TS-SYS | A System transfer of n moves n lamports from source to destination. |
| TS-TOK | An SPL Transfer / transfer_checked of n moves n token units (and n lamports between two native-WSOL accounts). No transfer fee: every lane runs the AMM's `validate_amount_preserving_mint` on both mints first (opaque here). |
| TS-CLOSE | CloseAccount moves all lamports to the destination and leaves the account empty. |
| TS-NEW | create_account moves n lamports from the funder; InitializeAccount3 leaves amount 0. |
| TS-AMM | The AMM CPI runs `swap_sol_pool`: takes exactly `amount_in` from the input account (`AmmHandlers.swap_ok_inv_*`, input leg), credits `out` ≥ its minimum, `out > 0` (swap_sol_pool.rs:137-151). |
| TS-ATOM | A failing CPI aborts the transaction; on success every listed CPI ran. |
| T-LAYOUT | Tax's `EpochState` reader struct sees the bytes the Epoch program wrote (same field order; the live round-trip test in epoch_state_reader.rs checks it, Lean does not). |

## Per target

- **28 — proven (live code + T-LAYOUT).** `get_tax_bps_spec`: the rate is exactly the field for
  (token, direction). `classify_ok_spec` / `classify_rejects`: the token is fixed by the pool's own
  mints. `consume_rates_live`: for every VRF output, the four fields consume writes are all in
  {100, 200, 300, 400, 1100, 1200, 1300, 1400}, so every rate charged is; `genesis_fields_live` for
  the genesis values. The only writers of the four fields are consume_randomness.rs:234-237 and
  initialize_epoch_state.rs:57-60 (grep at `09fa2c6fc`).
- **23 — proven at handler level (on the transcriptions).** Helper: `live_after_tax_pos`. Lanes:
  `buys_never_insufficient` (no `InsufficientInput`, no `TaxOverflow`, any input ≥ 1, any live
  rate); `sells_never_insufficient` (no `InsufficientOutput` once the AMM credits ≥ 1, which it
  does on every success, TS-AMM). The exact error sets are `*_err`.
- **11 — proven (transcriptions + TS-*).** `solBuy_conserves`, `solBuyWsol_conserves`,
  `splBuy_conserves`: tax + swapped = `amount_in`; the lane's CPIs debit the user's accounts by
  exactly `amount_in`.
- **12 — proven (transcription + TS-*).** `solSell_conserves`: net + tax = gross; user WSOL gets
  exactly net; intermediary ends with 0 WSOL and `rentNew` lamports; escrow + Carnage vault +
  treasury get exactly the tax; swap_authority ends at `A + L − rentNew`.
  `solSell_sa_restored`: if the intermediary held exactly the re-create rent (`L = rentNew`, true
  after every sell and WSOL buy while `Rent` is unchanged and nobody sends it raw lamports),
  swap_authority ends with exactly what it started with. A donation is a gain to swap_authority,
  never a loss. `solBuyWsol_cycle`: the same cycle in the WSOL buy.
- **13 — proven (transcription + TS-*).** `splSell_never_overforwards`: the only debit of the
  sweep ATA is net ≤ gross, and the ATA ends at exactly `before + tax`.
- **67 (tax side) — proven on the transcriptions.** `gates_ok_iff` (with the other checks passing,
  the gates pass iff not paused and `slot ≥ pause_end_slot`), `taxed_lanes_respect_pause` (each
  lane succeeds only then). Epoch side: `consume_never_shortens` (on the transcription).

## Blockers (Aeneas)

- **B1. Taxed swap handlers.** With the stand-ins compiling under cargo, Aeneas fails on every
  lane at the `for account in ctx.remaining_accounts.iter()` loops: "Joining region abstractions
  containing shared loans whose shared value contains borrows is not supported yet" (a minimal
  generic form is reported upstream as AeneasVerif/aeneas#1652). Likely
  trigger: `swap_authority_seeds: &[&[u8]]` (a shared borrow of a borrow) live across the loop.
  Moving the seeds after the loop (diagnostic only, not a live copy) gives "Internal error,
  please file an issue". A `RemainingAccounts`/`AccIter` stand-in (gap X5) did not change it.
- **B2. split.rs.** Same family as aeneas#1570 (`seeds_holder` / `source_signers` slice-of-slices
  built from an `Option<&[&[u8]]>`). `execute_split_distribution` is therefore an opaque stand-in
  (`rust/fff_tax/src/helpers/split_standin.rs`, gap X1) and transcribed by hand.
- **Pure-model degeneracy (for whoever retries B1).** `swap_sol_sell` reads
  `token_amount(&wsol_intermediary)` before and after the AMM CPI on an argument the CPI does not
  change in a pure model, so with a deterministic opaque `token_amount`, gross = 0 and the
  translated sell would be vacuous. A retry needs the CPI to thread account state (as `reload()`
  does on the buy lanes, `&mut`).

## Gaps (stand-ins and fills)

| Gap | What | Used by the current proofs? |
|---|---|---|
| X1 | `execute_split_distribution` opaque stand-in (split_standin.rs) | no (handlers not extracted) |
| X2 | `amm` stand-in crate: `validate_amount_preserving_mint` opaque, `PoolState` discriminator | no |
| X3 | `invoke` opaque (stand-in anchor_lang) | no |
| X4 | `reload()` opaque (stand-in anchor_spl) | no |
| X5 | `RemainingAccounts` / `AccIter` with inherent `map`/`collect` | no |
| X6 | `<u64 as TryFrom<u128>>::try_from` fill (= FffPure gap 1) | yes (`calculate_tax`) |
| X7 | `Option::branch` fill (= FffPure gap 2) | yes |
| X8 | `Option::from_residual` fill (= FffPure gap 3) | yes |
| X9 | `Result::ok` fill (= FffPure gap 4) | yes |
| X10 | derived `Pubkey == Pubkey` fill (byte equality) | yes (`classify_faction_pool`) |

X6-X10 are in `lean/FffTax/FunsExternal.lean`, inside `namespace fff_tax` (so FffTax can be
imported with FffPure; the first attempt, outside the namespace, collided on
`core.option...from_residual`).

## Scripts

- `scripts/extract.sh`: new FffTax block (rate selection, classification, `calculate_tax`).
- `scripts/check-gaps.sh`: FffTax in the model list. `scripts/verify.sh`: FffTax in the scan.
- `scripts/mutate-tax.sh rust <file> '<sed>'` (live Rust, re-extracts FffTax only) and
  `scripts/mutate-tax.sh lean <TaxLanes|TaxLive> '<perl>'` (transcription / statement mutations).
  Results: docs/mutations-2026-12-14.md, Tax batch.
