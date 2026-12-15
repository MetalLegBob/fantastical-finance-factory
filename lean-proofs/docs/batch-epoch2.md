# Batch epoch2: targets 60 and 64 finished

New files only: `lean/FffProofs/EpochFinish.lean`
(namespace `FffProofs.EpochSm`) and `lean/FffProofs/StakingLast.lean` (namespace
`FffProofs.Staking`). No existing Epoch*.lean, Staking or shared script was edited.
All theorems on the three standard axioms (`./scripts/verify.sh` OK).

## Status

| # | Status | Main theorems |
|---|---|---|
| 60 | **proven**, with two named assumptions (below) | `idle_within_1500`, `term_succeeds`, `expire_from_reach`, `terminal_live_joint` |
| 64 | **proven**, with the same named assumptions | `pending_epoch_not_finalised`, `already_updated_never_fires`, `finalise_cpi_succeeds`, `joint_not_vacuous` |

## Target 60: back to idle within 1,500 slots

Let `start = vrf_transition_start_slot` (the trigger slot, or the safety-activation slot).
From **every reachable state** (`Reach`, the Epoch batch's run model):

* **VRF pending:** from slot `start + 1,200`, `terminal_vrf_fallback` (no signer check)
  **succeeds** on the live handler (`term_succeeds`, a forward proof, not an inversion), and the
  state it leaves has `vrf_pending = false` and `carnage_pending = false` and is reachable
  again (`idle_within_1500`, first half). `vrf_attempts ≥ 1` and "no Carnage pending" come from
  the run invariant (`Inv.vrf`, `Inv.ph2`), so the only open premise is that the Staking CPI
  returns Ok.
* **No VRF pending, Carnage pending:** from slot `start + 1,500`, the live `expire_carnage`
  (Carnage batch model) **succeeds** with the current epoch as the generation argument, clears
  Carnage, changes nothing else, and the result is again reachable (`expire_from_reach`,
  `idle_within_1500` second half). Uses `carnage_deadline_bound` and the Carnage batch's
  `expire_ok`.
* **Neither:** already idle.

So the exact bound: **idle by slot `start + 1,500`**, i.e. within 1,500 slots of the
generation start (1,200 for the VRF leg, 1,500 for the Carnage leg; the two never both apply,
because `Inv.ph2` excludes VRF and Carnage pending together). Both calls are permissionless.

**The Staking CPI is discharged** in `terminal_live_joint`: on a reachable joint state, the
CPI's Staking handler succeeds (`finalise_cpi_succeeds`, via the Staking batch's
`run_consequences` / `update_cumulative_succeeds`), so with CPI-2 the terminal's `Fin`
premise holds.

### Bridge between the two EpochState types (stated explicitly)

`expire_carnage` lives in the Carnage crate's translation (`FffCarnage`), whose `EpochState`
is a **different Lean type** from the Epoch state machine's (`FffEpochSm`), though both are
the same live struct (same 32 fields; `Pubkey` is definitionally the same array type).
`toC : FffProofs.EpochSm.ES → FffProofs.Carnage.ES` is the field-by-field map;
`toC_injective` shows it loses nothing, and `toC_expired` shows the Carnage model's
`expired` is the image of the Epoch model's `expiredSm`. The two crates' `Clock::get` are
separate opaque constants, so each theorem takes the clock of the model it calls.

## Target 64: consume is never blocked by AlreadyUpdated

`JStep` runs the Epoch model and the Staking model (`SStep`, Trace.lean) side by side;
`JReach` starts from a fresh epoch state and a fresh pool (`SInv`, `last_update_epoch = 0`,
as the live `initialize_stake_pool` gives).

* `jreach_parts`: projects a joint run to an Epoch run (`Reach`) and a Staking run, and shows
  `LastFin`: the pool's `last_update_epoch` is 0 or an epoch in the Epoch run's `fin` list.
* `pending_epoch_not_finalised` (**the target**): whenever a VRF generation is pending (the
  only time consume or terminal can run), `last_update_epoch < current_epoch`. Uses the
  Epoch invariant `Inv.fin` (finalised epochs are below the current one, or equal only when
  no VRF is pending) and `vrf_pending_epoch_pos` (current epoch ≥ 1 while pending).
* `already_updated_never_fires`: so the `AlreadyUpdated` guard
  (`handler_rejects_stale_epoch`'s condition `epoch ≤ last_update_epoch`) is false for the
  finalisation CPI.
* `finalise_cpi_succeeds`: and the Staking handler actually succeeds, unless the lifetime
  `total_distributed` counter would pass u64::MAX (about 18.4 billion SOL).
* `sstep_last` (StakingLast.lean): every live Staking step leaves `last_update_epoch` alone
  except a successful `update_cumulative`, which sets it to its (strictly larger) argument;
  `unstake_keeps_last` is the new handler fact that needed (the existing `unstake_ok_inv`
  does not state it).
* `joint_not_vacuous`: a real joint run (live pool init, live trigger) reaches a pending
  state, so the theorems are not about an empty set.

## Assumptions (named, not proven)

* **CPI-1, only Epoch finalises.** `update_cumulative` succeeds only when invoked by Epoch's
  finalisation CPI (the live account constraint on the `epoch_authority` signer PDA; Anchor
  constraints are not in the Aeneas model). In `JStep`, other Staking steps must keep
  `last_update_epoch`; `staking_side_condition` proves that this side condition holds for
  every Staking step that is not a successful `update_cumulative`, so the assumption is
  exactly "no direct `update_cumulative` call".
* **CPI-2, the CPI is the handler.** The opaque `helpers::staking::finalize_staking_epoch`
  (gap E32) returns Ok iff Staking's `update_cumulative(current_epoch)` does, on the pool
  passed. Used in two directions: `JStep.fin` (a finalising Epoch step carries the Staking
  call it made) and `CpiFaithful` (a hypothesis of `terminal_live_joint`).
* **Lifetime counter:** `total_distributed + pending_rewards ≤ u64::MAX` (as in target 9).
* The usual model gaps: each crate's `Clock::get` returns Ok (taken as a hypothesis).

## Non-vacuity

`joint_not_vacuous` / `joint_not_vacuous_full` (64 and the VRF leg of 60; the `_full`
form takes the ArbConfig from a real `initialize_arb_config` via `arb_witness`) and the Epoch
batch's `witness_run` (trigger → terminal).

`carnage_pending_reachable` (added after merging the Epoch 65/72 rework): genesis, a trigger
at slot 150, then a consume at slot 151 whose VRF bytes fire Carnage reaches a state with
Carnage pending, no VRF pending, generation = current epoch = 1. So the expire leg of 60 is
not about an empty set. Hypotheses: an `ArbReach` ArbConfig; the opaque seed hash, ORAO
address derivation, account read (`try_borrow_data`) and ORAO `try_deserialize` returning the
request for this epoch's seed with randomness revealed. Helpers: `ok_of_spec`,
`carnage_triggered_spec` (Carnage fires iff VRF byte 5 < 11).

## Mutations

See `docs/mutations-2026-12-14.md`, section "Epoch2 batch".

## Merge note

Merged `origin/main` with the Epoch 65/72 fixes (`TrigStep` now needs `ArbReach`, the run
records trigger `(epoch, slot)`, `ConsumeStep` carries the account-read link). Fixed by
adjusting the positional patterns in `vrf_pending_epoch_pos` and passing `ArbReach` in the
witnesses. `vrf_pending_epoch_pos` and `carnage_pending_reachable` still destructure/build
`TrigStep` and `ConsumeStep` by position, so a later change to those definitions will need
the same kind of edit.
