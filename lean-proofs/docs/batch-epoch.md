# Batch: Epoch state machine (targets 32, 38, 58-60, 62-65, 67 epoch side, 69-73)

2026-12-14 (overnight). Model: `rust/fff_epoch_sm` (namespace
`fff_epoch_sm`, Lean `lean/FffEpochSm`). Proofs: `lean/FffProofs/EpochSmBase.lean`,
`EpochHelpers.lean`, `EpochArb.lean`, `EpochSteps.lean`, `EpochSmTax.lean`, `EpochTrace.lean`.
Every theorem is audited in `FffProofs/Axioms.lean`: standard axioms only, no `sorry`
(`./scripts/verify.sh` OK).

## What is live code

The 11 Epoch handlers that touch EpochState or ArbConfig are extracted by Aeneas from
byte-identical copies of the live files at `09fa2c6fc` (`pins.toml`):

- `initialize_epoch_state`, `activate_epoch_safety`, `trigger_epoch_transition`,
  `consume_randomness`, `retry_epoch_vrf` and `terminal_vrf_fallback`;
- `initialize_arb_config`, `update_arb_config` and `accept_arb_config_authority`;
- `set_trading_pause` and `clear_trading_pause`;
- the helpers `vrf.rs`, `tax_derivation.rs` and `carnage.rs`.

Some handlers are not in this model:

- `execute_carnage[_atomic]` and `expire_carnage` belong to the Carnage batch. Here they enter only through assumption CF (below).
- `initialize_carnage_fund` does not touch EpochState.
- `force_carnage` is compiled only with the `devnet` feature (lib.rs:306).

What the external calls are (33 gaps, each documented in `lean/FffEpochSm/FunsExternal.lean`):

| Gaps | How modelled |
|---|---|
| E7 `Clock::get`, E12 `try_borrow_data`, E18 `invoke_signed`, E19 `system_instruction::transfer`, E20/E21 rent, E26 ORAO `try_deserialize`, E30 ORAO request address, E31 ORAO `request_v2`, E32 Staking `finalize_staking_epoch` CPI, E33 `epoch_vrf_seed` (sha256) | **opaque**: proofs assume nothing about the result, and every value used is a named equation in the step relation |
| E1-E6, E8-E11, E13-E17, E22-E25, E27-E29 | faithful stand-ins (keys, account fields, Option combinators, Deref/DerefMut, version/seed/randomness getters) |

### Name clash workaround (shared with the Carnage batch, gap C19)

Aeneas's `@[discriminant]` creates root-level instances. Two models that both have `Token`, `CarnageAction` or `EpochError` therefore clash when they are imported together.

`scripts/extract.sh` (and the mutation scripts) post-process `FffEpochSm` as follows:

- they rename `Token` to `TokenSm`, `CarnageAction` to `CarnageActionSm` and `EpochError` to `EpochErrorSm`;
- they qualify `state.*` names in `Funs.lean`.

`EpochSmTax.lean` re-proves targets 31, 33 and 53 on this model. Its proofs are copied from `Epoch.lean` with only the names changed. Both crates pin the same `tax_derivation.rs` and `carnage.rs` hash.

After a merge, re-running `extract.sh` should only produce comment diffs.

## Assumptions (all explicit in the statements)

1. **Clock is a per-step parameter.** `Clock::get` is opaque. Each handler theorem holds for whatever slot it returned. The run model gives every step its own slot and does **not** assume slots increase.
2. **Anchor account constraints are not in the model.** These are seeds, `init`, `initialized` and signer flags. Where one matters it is a hypothesis:
   - the EpochState address `key` is the same at every step of a run;
   - `initialize_arb_config`'s payer is not the all-zero key (no one can sign for it).
3. **CF.** A Carnage execution or expiry either changes nothing (the atomic no-op when nothing is pending) or requires `carnage_pending` and clears only the five Carnage fields. Execution also sets `last_carnage_epoch`. This is read off carnage_execution.rs:387-392, expire_carnage.rs:97-101 and execute_carnage_atomic.rs:208-210. The Carnage batch proves the expiry half on live code (`CarnageExpire.expire_ok`).
4. **SeedInjective.** This is sha256 collision resistance in the one form used: a different `(epoch, attempt)` under the same EpochState key and genesis slot gives a different seed.
5. **Staking's finalisation CPI** is the opaque `Fin`. Consume and terminal succeed only if it returns Ok. What Staking does inside is not modelled here.
6. **ArbConfig in runs.** Retry, consume and the other non-trigger steps accept any ArbConfig, so those results hold for every configuration. A **trigger** step must use a *reachable* ArbConfig (`ArbReach`: made by `initialize_arb_config` and changed only by update/accept, so `epoch_length_slots ≥ 150` by target 69). For a live trigger call this is a hypothesis of `trig_bridge` (Anchor's `seeds` constraint makes `arb_config` the single PDA).

## Results

"Handler" means the theorem is about the live handler's Lean translation. "Run" means it holds in every state reachable from `initialize_epoch_state` by any sequence of live-handler steps; `*_bridge` shows each successful handler call is such a step.

| # | Status | Theorems | In words |
|---|---|---|---|
| 32 | **proven** (run) | `rates_reachable`, `reach_inv`, `rates_of_derive`, `EpochSmTax.one_low_one_high` | In every reachable state the four rates have one LOW and one HIGH per token, with the cheap side LOW buy / HIGH sell. So Carnage's friction `buy + sell + 200` is in [1400, 2000] bps for both tokens. |
| 38 | **proven** (run) | `rates_frame` | Every run step other than consume leaves the four rate fields unchanged. ArbConfig handlers do not take EpochState. |
| 58 | **proven** (run) | `trig_epoch`, `epoch_frame`, `epoch_mono` | A trigger sets `epoch + 1`, starts the new epoch at its slot and needs `start + epoch_length ≤ slot`. No other step changes the epoch, its start or `genesis_slot`. The epoch never falls. |
| 59 | **proven** (run) | `phase_exclusion` | A pending VRF means taxes are unconfirmed and no Carnage is pending. A pending Carnage means no VRF is pending. |
| 60 | **proven** (this batch: the conditions; the Epoch2 batch: the handler-level forward proofs, `docs/batch-epoch2.md`) | `term_enabled`, `carnage_deadline_bound`, `full_reveal_window` | VRF: from trigger + 1,200, terminal's checks pass for anyone and it returns to "no VRF, no Carnage". Carnage: a pending Carnage belongs to the current epoch and has deadline ≤ trigger + 1,499, so expiry's success condition holds from trigger + 1,500. The forward (success) proofs of the terminal and expire handlers are in the Epoch2 batch. |
| 62 | **proven** (run) | `attempts_le_three`, `full_reveal_window`, `retry_ok_inv` | Pending means 1-3 requests. For 300 slots after the latest request the terminal reason is `none`. Every admitted retry has `slot + 300 < start + 1200`. |
| 63 | **proven** (run) | `retry_windows`, `public_never_third` | Retries only at S+301..S+899. A public payer only from request + 601, which is S+601.. for the first retry. With 2 requests made, a retry's payer is a keeper wallet: the public never makes the 3rd. |
| 64 | **proven** (Epoch side here; the Staking side in the Epoch2 batch, `docs/batch-epoch2.md`) | `consume_term_exclusive`, `finalise_fresh` | At any slot consume and terminal cannot both succeed. Along a run, the epoch passed to Staking's finalisation is never one already finalised. The Staking side (`update_cumulative`'s `AlreadyUpdated` check matches this) is in the Epoch2 batch. |
| 65 | **proven** (run, under SeedInjective) | `consume_bound`, `ReadsRequest`, `requests_fresh`, `request_new_trig`, `request_new_retry`, `seeds_distinct` | Consume accepts only the account stored as pending. The data it uses is what ORAO's `try_deserialize` parsed from **that account's** bytes (`try_borrow_data` of the passed account; both functions opaque, nothing assumed about them). That data is V2, carries exactly the seed for `(key, genesis, current_epoch, vrf_attempts)` and is fulfilled. Every request in a run is for a new `(epoch, attempt)`, so the seeds differ. |
| 67 (epoch) | **proven** | `consume_pause_end_never_shortens`, `consume_keeps_pause` | Consume's new pause end is `max(old, slot + pause)`. The taxed-lane half is the Tax batch's. |
| 69 | **proven** (run) | `arb_reach_inv`, `init_arb_inv`, `update_arb_inv`, `accept_arb_inv`, `bounds_spec`, `no_zero_spec`, `role_overlap_spec` | Every reachable ArbConfig is within bounds, has no zero role, and its roles are distinct (wallet_a = wallet_b allowed). |
| 70 | **proven** | `authority_changes_only_by_accept`, `update_arb_inv`, `accept_arb_inv`, `cancel_always_succeeds` | The authority changes only by an accept from the non-zero pending key, and never becomes zero. Cancel always succeeds (given the clock returns). |
| 71 | **proven** | `tripwire_cannot_clear`, `wallet_cannot_set`, `set_pause_ok_inv`, `clear_pause_ok_inv` | The tripwire key can set but never clear. Keeper wallets can never set. |
| 72 | **proven** | `trig_ok_inv` (TrigBounty), `bounty_exact`, `bounty_once`, `trig_spacing`, `bounty_drain` | The bounty is exactly 1,000,000 lamports, paid only if the vault holds 1,000,000 + rent minimum, so it keeps its rent. Each trigger opens a never-before-seen epoch number, so the bounty is paid at most once per epoch. Along a run, consecutive triggers are ≥ 150 slots apart (each uses the reachable ArbConfig). So triggers spanning slots `first..last` number at most `(last − first)/150 + 1`, and the bounty paid is at most 1,000,000 × that. |
| 73 | **proven** | `term_keeps_rates`, `inv_term` | Terminal fallback keeps the cheap side and all rates, schedules no Carnage, and keeps #32. |

Handler inversions (each says exactly what a successful live call checked and wrote):

- EpochState handlers: `init_es_ok_inv`, `act_ok_inv`, `trig_ok_inv`, `consume_ok_inv`, `retry_ok_inv`, `term_ok_inv`;
- ArbConfig handlers: `init_arb_ok_inv`, `update_arb_ok_inv`, `accept_arb_ok_inv`;
- pause handlers: `set_pause_ok_inv`, `clear_pause_ok_inv`.

**Non-vacuity**:

- `witness_run_full`: a real run from genesis through a trigger and a terminal fallback, ending idle in epoch 1. The ArbConfig comes from a real `initialize_arb_config` call (`arb_witness`). It assumes only that the clock, the opaque seed hash and the ORAO address calls return.
- `cancel_always_succeeds`.
- `inv_g0`.
- The trigger/consume inversions have satisfiable conclusions; `witness_run` exercises TrigStep and TermStep.

## Mutations (`scripts/mutate-epoch.sh`, live Rust copy, re-extracted FffEpochSm only)

See `docs/mutations-2026-12-14.md` (section "Epoch state-machine batch").

## Observation (no decision taken)

`consume_ok_inv` ties the parsed request data `d` to the passed account (`ReadsRequest`). It does not yet tie `v` (the 32 VRF bytes the tax derivation uses) to the first 32 bytes of `d.randomness`. `v` is existential, which is weaker but sound.

## Review fixes (2026-12-15)

- **Target 65:** `ConsumeStep` and `consume_bound` now carry the deserialise link (`ReadsRequest`: `try_borrow_data` of the passed randomness account, taken whole, then `try_deserialize`). Before this, the data clause held for any `d`.
- **Target 72:** a trigger step now requires a reachable ArbConfig. The ghost now records each trigger's `(epoch, slot)`. `trig_spacing` (≥ 150 slots between consecutive triggers) and `bounty_drain` (the drain bound) are theorems. They were previously prose.
