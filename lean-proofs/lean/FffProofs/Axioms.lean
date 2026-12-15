/- Axiom audit. Every theorem must depend ONLY on Lean's three standard axioms
   (propext, Classical.choice, Quot.sound). `sorryAx` or any other axiom here = NOT proven. -/
import FffProofs.TaxSplit
import FffProofs.Tax
import FffProofs.AmmK
import FffProofs.AmmMore
import FffProofs.StakingTargets
import FffProofs.Epoch
import FffProofs.UpdateCumulative
import FffProofs.StakingLive
import FffProofs.TaxRoundTrip
import FffProofs.Claim
import FffProofs.Unstake
import FffProofs.Stake
import FffProofs.Solvency
import FffProofs.Witness
import FffProofs.TokenVault
import FffProofs.InitDeposit
import FffProofs.Trace
import FffProofs.NoBrick
import FffProofs.AmmWitness
import FffProofs.Lifetime
import FffProofs.Escrow
import FffProofs.EpochArb
import FffProofs.EpochSteps
import FffProofs.VaultWitness
import FffProofs.HookWitness
import FffProofs.MathsTax
import FffProofs.MathsCost
import FffProofs.MathsOdds
import FffProofs.MathsRoundTrip
import FffProofs.MathsSandwich
import FffProofs.MathsLane
import FffProofs.MathsBand
import FffProofs.CarnageCap
import FffProofs.CarnagePause
import FffProofs.CarnageExpire
import FffProofs.CarnageCore
import FffProofs.EpochSmTax
import FffProofs.EpochTrace
import FffProofs.Amm2Price
import FffProofs.Amm2Vault
import FffProofs.Amm2Witness
import FffProofs.Amm2VaultWitness
import FffProofs.Amm2LockCex
import FffProofs.VoteHandlers
import FffProofs.VoteWitness
import FffProofs.TaxLive
import FffProofs.TaxLanes
import FffProofs.EpochFinish
import FffProofs.LayoutMirrors
import FffProofs.LayoutPool
import FffProofs.LayoutVote
import FffProofs.LayoutConsts

-- Tax (targets 10, 22, 23, 25, 26, 27)
#print axioms FffProofs.split_distribution_sums
#print axioms FffProofs.split_bounds
#print axioms FffProofs.split_rounding_many
#print axioms FffProofs.tax_le_amount
#print axioms FffProofs.after_tax_pos
-- AMM (targets 16, 17, 18, 19, 74, 75, 76)
#print axioms FffProofs.swap_k_never_decreases
#print axioms FffProofs.verify_k_invariant_passes
#print axioms FffProofs.swap_example
#print axioms FffProofs.output_lt_reserve
#print axioms FffProofs.round_trip_no_profit
#print axioms FffProofs.split_swap_no_better
#print axioms FffProofs.fee_rounds_for_pool
#print axioms FffProofs.output_monotone
#print axioms FffProofs.average_price_no_better
#print axioms FffProofs.swap_total
-- Staking (targets 3, 5, 8) on the live update_rewards
#print axioms FffProofs.Staking.update_rewards_never_overflows
#print axioms FffProofs.Staking.update_rewards_no_double_pay
#print axioms FffProofs.Staking.epoch_payout_le_deposit
#print axioms FffProofs.Staking.credit_le_pro_rata
-- Epoch tax regime and Carnage decision (targets 31, 33, 53)
#print axioms FffProofs.Epoch.derive_taxes_spec
#print axioms FffProofs.Epoch.one_low_one_high
#print axioms FffProofs.Epoch.tax_sums
#print axioms FffProofs.Epoch.carnage_action_spec
#print axioms FffProofs.Epoch.carnage_target_spec
#print axioms FffProofs.Epoch.carnage_trigger_spec
#print axioms FffProofs.Epoch.lock_lt_deadline
-- Live update_cumulative handler (targets 3, 9): whole instruction body, machine-translated
#print axioms FffProofs.Staking.handler_rejects_stale_epoch
#print axioms FffProofs.Staking.handler_skip
#print axioms FffProofs.Staking.handler_distribute
#print axioms FffProofs.Staking.handler_ok_inv
#print axioms FffProofs.Staking.accumulator_never_decreases
#print axioms FffProofs.Staking.accumulator_add_fits
#print axioms FffProofs.Staking.finalise_never_overpays
-- Target 5(b) on live bytes (update_cumulative chain + update_rewards)
#print axioms FffProofs.Staking.chain_growth
#print axioms FffProofs.Staking.live_credit_le_pro_rata
-- Target 18 follow-up (DEC-554): round trip including both taxes
#print axioms FffProofs.round_trip_with_tax_no_profit
-- Live claim handler (target 4)
#print axioms FffProofs.Staking.update_rewards_total
#print axioms FffProofs.Staking.claim_ok_inv
#print axioms FffProofs.Staking.claim_conserves_lamports
#print axioms FffProofs.Staking.claim_keeps_rent_minimum
#print axioms FffProofs.Staking.claim_pays_exactly_earned
-- Live unstake handler (target 6; target 7 bookkeeping step)
#print axioms FffProofs.Staking.u64_sat_sub_val
#print axioms FffProofs.Staking.update_rewards_keeps
#print axioms FffProofs.Staking.unstake_ok_inv
#print axioms FffProofs.Staking.unstake_forfeits_exactly
#print axioms FffProofs.Staking.unstake_keeps_total_staked_books
-- Live stake handler (target 7 bookkeeping step; target 5 checkpoint)
#print axioms FffProofs.Staking.update_rewards_ok_checkpoint
#print axioms FffProofs.Staking.stake_ok_inv
#print axioms FffProofs.Staking.stake_keeps_total_staked_books
#print axioms FffProofs.Staking.stake_checkpoints_position
-- Target 1: solvency invariant (Ckpt, Books, Solvent) preserved by every live staking handler
#print axioms FffProofs.Staking.update_rewards_ok_spec
#print axioms FffProofs.Staking.update_rewards_owed
#print axioms FffProofs.Staking.finalise_preserves
#print axioms FffProofs.Staking.update_cumulative_preserves
#print axioms FffProofs.Staking.claim_preserves
#print axioms FffProofs.Staking.unstake_preserves
#print axioms FffProofs.Staking.stake_preserves
#print axioms FffProofs.Staking.deposit_preserves
#print axioms FffProofs.Staking.init_solvent
#print axioms FffProofs.Staking.solvent_covers_each
#print axioms FffProofs.Staking.claim_always_funded

-- Non-vacuity: the handlers can succeed, and the solvency step hypotheses hold together
#print axioms FffProofs.Staking.Witness.stake_reachable
#print axioms FffProofs.Staking.Witness.claim_reachable
#print axioms FffProofs.Staking.Witness.unstake_reachable
#print axioms FffProofs.Staking.Witness.claim_preserves_not_vacuous
#print axioms FffProofs.Staking.Witness.stake_preserves_not_vacuous
#print axioms FffProofs.Staking.Witness.unstake_preserves_not_vacuous

-- Target 7, token half (ledger + Token-2022 spec T22): vault ≥ total_staked over any run
#print axioms FffProofs.Staking.Token.stake_keeps_vault
#print axioms FffProofs.Staking.Token.unstake_keeps_vault
#print axioms FffProofs.Staking.Token.ext_keeps_vault
#print axioms FffProofs.Staking.Token.claim_keeps_total_staked
#print axioms FffProofs.Staking.Token.vault_covers_total_staked
#print axioms FffProofs.Staking.Token.stake_step_not_vacuous
#print axioms FffProofs.Staking.Token.unstake_step_not_vacuous

-- deposit_rewards + initialize_stake_pool on live code (target 1 base + deposit step; target 7 base)
#print axioms FffProofs.Staking.deposit_ok_inv
#print axioms FffProofs.Staking.init_ok_inv
#print axioms FffProofs.Staking.init_live_solvent
#print axioms FffProofs.Staking.init_live_vault
#print axioms FffProofs.Staking.deposit_live_preserves
#print axioms FffProofs.Staking.deposit_keeps_total_staked
#print axioms FffProofs.Staking.init_reachable
#print axioms FffProofs.Staking.init_live_vault_not_vacuous
#print axioms FffProofs.Staking.deposit_reachable
#print axioms FffProofs.Staking.deposit_live_preserves_not_vacuous

-- Targets 1 and 9 over any sequence of live instructions (Trace.lean)
#print axioms FffProofs.Staking.unstake_keeps_acc_fields
#print axioms FffProofs.Staking.acc_step_le
#print axioms FffProofs.Staking.acc_add_fits_of_bound
#print axioms FffProofs.Staking.update_cumulative_succeeds
#print axioms FffProofs.Staking.update_cumulative_keeps_accbound
#print axioms FffProofs.Staking.books_min
#print axioms FffProofs.Staking.sstep_preserves
#print axioms FffProofs.Staking.sinv_forever
#print axioms FffProofs.Staking.init_live_sinv
#print axioms FffProofs.Staking.run_consequences
#print axioms FffProofs.Staking.trace_not_vacuous

-- Target 8 over any sequence of live instructions (NoBrick.lean)
#print axioms FffProofs.Staking.posbound_update
#print axioms FffProofs.Staking.bal_le_total
#print axioms FffProofs.Staking.update_cumulative_keeps_pos
#print axioms FffProofs.Staking.sstep_preserves_pos
#print axioms FffProofs.Staking.sinv_pos_forever
#print axioms FffProofs.Staking.posbound_zero
#print axioms FffProofs.Staking.update_rewards_never_bricks
#print axioms FffProofs.Staking.nobrick_not_vacuous

-- Target 5 over any sequence of live instructions (Lifetime.lean)
#print axioms FffProofs.Staking.gstep_sstep
#print axioms FffProofs.Staking.sstep_lifts
#print axioms FffProofs.Staking.uncredited_nonneg
#print axioms FffProofs.Staking.gstep_preserves_ginv
#print axioms FffProofs.Staking.ginv_forever
#print axioms FffProofs.Staking.srun_lifts
#print axioms FffProofs.Staking.lifetime_credit_le_share
#print axioms FffProofs.Staking.lifetime_not_vacuous

-- Target 4, "only claim debits escrow" (Escrow.lean)
#print axioms FffProofs.Staking.escrow_untouched_by_deposit_and_init
#print axioms FffProofs.Staking.escrow_falls_only_in_claim

-- AMM handler level (AmmHandlers.lean, AmmReserves.lean, AmmWitness.lean): live swap / add /
-- remove / initialize_pool handlers; targets 17 and 76
#print axioms FffProofs.Amm.init_ok_inv
#print axioms FffProofs.Amm.swap_ok_inv_atob
#print axioms FffProofs.Amm.swap_ok_inv_btoa
#print axioms FffProofs.Amm.add_ok_inv
#print axioms FffProofs.Amm.compute_remove_ok
#print axioms FffProofs.Amm.remove_ok_inv
#print axioms FffProofs.Amm.epoch_id_eq
#print axioms FffProofs.Amm.crime_mint_eq
#print axioms FffProofs.Amm.fraud_mint_eq
#print axioms FffProofs.Amm.try_from_ok
#print axioms FffProofs.Amm.swap_output_same
#print axioms FffProofs.Amm.init_reserves_pos
#print axioms FffProofs.Amm.swap_keeps_pos
#print axioms FffProofs.Amm.add_keeps_pos
#print axioms FffProofs.Amm.remove_leaves_dust_floor
#print axioms FffProofs.Amm.astep_keeps_pos
#print axioms FffProofs.Amm.reserves_pos_forever
#print axioms FffProofs.Amm.checked_add_none_iff
#print axioms FffProofs.Amm.swap_atob_reserve_in
#print axioms FffProofs.Amm.swap_btoa_reserve_in
#print axioms FffProofs.Amm.swap_overflow_refused
#print axioms FffProofs.Amm.Witness.init_reachable
#print axioms FffProofs.Amm.Witness.swap_reachable
#print axioms FffProofs.Amm.Witness.add_reachable
#print axioms FffProofs.Amm.Witness.quote_spec
#print axioms FffProofs.Amm.Witness.remove_spec
#print axioms FffProofs.Amm.Witness.remove_reachable
#print axioms FffProofs.Amm.Witness.amm_run_not_vacuous
#print axioms FffProofs.EpochSm.is_epoch_due_eq
#print axioms FffProofs.EpochSm.is_grace_open_eq
#print axioms FffProofs.EpochSm.is_public_retry_open_eq
#print axioms FffProofs.EpochSm.retry_preserves_full_reveal_window_eq
#print axioms FffProofs.EpochSm.terminal_vrf_reason_eq
#print axioms FffProofs.EpochSm.consume_pause_end_slot_eq
#print axioms FffProofs.EpochSm.consume_pause_end_never_shortens
#print axioms FffProofs.EpochSm.no_zero_spec
#print axioms FffProofs.EpochSm.role_overlap_spec
#print axioms FffProofs.EpochSm.bounds_spec
#print axioms FffProofs.EpochSm.init_arb_ok_inv
#print axioms FffProofs.EpochSm.update_arb_ok_inv
#print axioms FffProofs.EpochSm.accept_arb_ok_inv
#print axioms FffProofs.EpochSm.init_arb_inv
#print axioms FffProofs.EpochSm.update_arb_inv
#print axioms FffProofs.EpochSm.accept_arb_inv
#print axioms FffProofs.EpochSm.cancel_always_succeeds
#print axioms FffProofs.EpochSm.set_pause_ok_inv
#print axioms FffProofs.EpochSm.clear_pause_ok_inv
#print axioms FffProofs.EpochSm.tripwire_cannot_clear
#print axioms FffProofs.EpochSm.wallet_cannot_set
#print axioms FffProofs.EpochSm.init_es_ok_inv
#print axioms FffProofs.EpochSm.act_ok_inv
#print axioms FffProofs.EpochSm.term_ok_inv
#print axioms FffProofs.EpochSm.retry_ok_inv
-- Batch vaulthook: conversion vault (targets 20, 21, 84, 85, 86)
#print axioms FffProofs.Vault.crime_mint_eq
#print axioms FffProofs.Vault.fraud_mint_eq
#print axioms FffProofs.Vault.profit_mint_eq
#print axioms FffProofs.Vault.compute_output_cases
#print axioms FffProofs.Vault.convert_ok_inv
#print axioms FffProofs.Vault.convert_v2_ok_inv
#print axioms FffProofs.Vault.transfer_hold
#print axioms FffProofs.Vault.two_legs
#print axioms FffProofs.Vault.conv_value
#print axioms FffProofs.Vault.convert_never_loses
#print axioms FffProofs.Vault.convert_v2_never_loses
#print axioms FffProofs.Vault.convert_v2_spends_own
#print axioms FffProofs.Vault.compute_output_total
#print axioms FffProofs.Vault.compute_output_rejects_iff
#print axioms FffProofs.Vault.motion_round_trip
#print axioms FffProofs.Vault.zig_round_trip
#print axioms FffProofs.Vault.conv_keeps_inv21
#print axioms FffProofs.Vault.ext_keeps_inv21
#print axioms FffProofs.Vault.convert_is_step
#print axioms FffProofs.Vault.convert_v2_is_step
#print axioms FffProofs.Vault.inv21_forever
#print axioms FffProofs.Vault.base_case_mainnet
#print axioms FffProofs.Vault.Witness.convert_reachable
#print axioms FffProofs.Vault.Witness.convert_v2_reachable
#print axioms FffProofs.Vault.Witness.convert_never_loses_not_vacuous
#print axioms FffProofs.Vault.Witness.inv21_not_vacuous
-- Batch vaulthook: transfer hook (targets 90, 91, 92) and the vault relay (target 93)
#print axioms FffProofs.Hook.id_eq
#print axioms FffProofs.Hook.is_whitelisted_true
#print axioms FffProofs.Hook.hook_ok_iff
#print axioms FffProofs.Hook.hook_ok_iff_wl
#print axioms FffProofs.Hook.wl_unique
#print axioms FffProofs.Hook.add_ok_inv
#print axioms FffProofs.Hook.add_fails_after_burn
#print axioms FffProofs.Hook.burn_ok_inv
#print axioms FffProofs.Hook.xfer_ok_inv
#print axioms FffProofs.Hook.xfer_fails_after_burn
#print axioms FffProofs.Hook.init_ok
#print axioms FffProofs.Hook.hook_admin_forever
#print axioms FffProofs.Hook.tstep_counterparty
#print axioms FffProofs.Hook.run_counterparty
#print axioms FffProofs.Relay.convert_accepts_any_output
#print axioms FffProofs.Relay.hook_accepts_from_whitelisted
#print axioms FffProofs.Relay.hook_accepts_to_whitelisted
#print axioms FffProofs.Hook.Witness.burn_reachable
#print axioms FffProofs.Hook.Witness.burn_idempotent
#print axioms FffProofs.Hook.Witness.xfer_reachable
#print axioms FffProofs.Hook.Witness.add_reachable
#print axioms FffProofs.Hook.Witness.init_reachable
#print axioms FffProofs.Hook.Witness.admin_run_not_vacuous
#print axioms FffProofs.Hook.Witness.hook_not_vacuous
#print axioms FffProofs.Hook.Witness.counterparty_not_vacuous
#print axioms FffProofs.Relay.Witness.relay_not_vacuous

-- MATHS batch: targets 24, 29, 30 (MathsTax, MathsCost)
#print axioms FffProofs.Maths.tax_live
#print axioms FffProofs.Maths.gross_floor_sound
#print axioms FffProofs.Maths.gross_floor_gap_le_two
#print axioms FffProofs.Maths.gross_floor_not_tight
#print axioms FffProofs.Maths.gross_floor_not_tight_low
#print axioms FffProofs.Maths.netN_mono
#print axioms FffProofs.Maths.buy_monotone
#print axioms FffProofs.Maths.sell_monotone
#print axioms FffProofs.Maths.sell_checks_monotone
#print axioms FffProofs.Maths.buy_lane_live
#print axioms FffProofs.Maths.sell_lane_live
#print axioms FffProofs.Maths.floor_bounds
#print axioms FffProofs.Maths.g_diff
#print axioms FffProofs.Maths.buy_closed_form
#print axioms FffProofs.Maths.sell_closed_form
#print axioms FffProofs.Maths.buy_example
-- MATHS batch: targets 34, 35, 36, 56, 66 (MathsOdds), 37 (MathsRoundTrip)
#print axioms FffProofs.Maths.odds_single
#print axioms FffProofs.Maths.odds_independent
#print axioms FffProofs.Maths.odds_trigger_sell_crime
#print axioms FffProofs.Maths.pCheap_closed
#print axioms FffProofs.Maths.mean_low_high
#print axioms FffProofs.Maths.long_run
#print axioms FffProofs.Maths.long_run_limit
#print axioms FffProofs.Maths.straddle
#print axioms FffProofs.Maths.straddle_total
#print axioms FffProofs.Maths.straddle_values
#print axioms FffProofs.Maths.drought_exact
#print axioms FffProofs.Maths.mean_gap
#print axioms FffProofs.Maths.droughtAt_prob
#print axioms FffProofs.Maths.drought_union
#print axioms FffProofs.Maths.drought_example
#print axioms FffProofs.Maths.grinding_bound
#print axioms FffProofs.Maths.grinding_bound_tight
#print axioms FffProofs.Maths.same_token_range
#print axioms FffProofs.Maths.cross_cheap_range
#print axioms FffProofs.Maths.cross_expensive_range
#print axioms FffProofs.Maths.compounded_lt_additive
-- MATHS batch: targets 39, 40, 46, 54 (MathsSandwich)
#print axioms FffProofs.Maths.sandwich_eq
#print axioms FffProofs.Maths.sandwich_ratio_le
#print axioms FffProofs.Maths.breakeven_iff
#print axioms FffProofs.Maths.sandwich_law
#print axioms FffProofs.Maths.capIneq_mono
#print axioms FffProofs.Maths.capIneq_iff
#print axioms FffProofs.Maths.capIneq_iff_below_breakeven
#print axioms FffProofs.Maths.cap_below_breakeven_live
#print axioms FffProofs.Maths.capN_le
#print axioms FffProofs.Maths.carnage_buy_bounds
#print axioms FffProofs.Maths.burns_are_depth
-- MATHS batch: targets 42, 89 (MathsLane), 87, 88 (MathsBand)
#print axioms FffProofs.Maths.laneDen_pos
#print axioms FffProofs.Maths.lane3_eq
#print axioms FffProofs.Maths.lane_key
#print axioms FffProofs.Maths.buy_sandwich_safe
#print axioms FffProofs.Maths.sell_sandwich_safe
#print axioms FffProofs.Maths.cond_of_ratio
#print axioms FffProofs.Maths.livePair_cases
#print axioms FffProofs.Maths.live_cap_conditions
#print axioms FffProofs.Maths.KL_nonneg
#print axioms FffProofs.Maths.livePair_bounds
#print axioms FffProofs.Maths.affine_interp
#print axioms FffProofs.Maths.inflated_key
#print axioms FffProofs.Maths.inflated_safe_of
#print axioms FffProofs.Maths.carnage_sandwich_inflated
#print axioms FffProofs.Maths.carnage_sandwich_inflated_k2
#print axioms FffProofs.Maths.inflated_additive
#print axioms FffProofs.Maths.k2_reproduces_documented_residual
#print axioms FffProofs.Maths.shipped_k_no_residual
#print axioms FffProofs.Maths.user_threshold_live
#print axioms FffProofs.Maths.user_buy_safe_live
#print axioms FffProofs.Maths.user_sell_safe_live
#print axioms FffProofs.Maths.user_threshold_sharp
#print axioms FffProofs.Maths.cycleOut_eq
#print axioms FffProofs.Maths.mobius_profit_le
#print axioms FffProofs.Maths.mobius_best
#print axioms FffProofs.Maths.mobius_no_profit
#print axioms FffProofs.Maths.mobius_profit_iff
#print axioms FffProofs.Maths.band_edge
#print axioms FffProofs.Maths.motion_band
#print axioms FffProofs.Maths.make_cost_ge
#print axioms FffProofs.Maths.redeem_value_le
#print axioms FffProofs.Maths.band_frictionless
#print axioms FffProofs.Maths.cycle_best_size
#print axioms FffProofs.Maths.dead_band
#print axioms FffProofs.Maths.dead_band_live_cheap
#print axioms FffProofs.Maths.dead_band_lower_price
-- Carnage batch (targets 44, 45, 50)
#print axioms FffProofs.Carnage.friction_spec
#print axioms FffProofs.Carnage.spec_eq_ok
#print axioms FffProofs.Carnage.friction_eq
#print axioms FffProofs.Carnage.cap_pipeline
#print axioms FffProofs.Carnage.cap_den
#print axioms FffProofs.Carnage.cap_ok
#print axioms FffProofs.Carnage.cap_err
#print axioms FffProofs.Carnage.capVal_zero
#print axioms FffProofs.Carnage.capVal_lt
#print axioms FffProofs.Carnage.capVal_ge
#print axioms FffProofs.Carnage.capVal_mono_R
#print axioms FffProofs.Carnage.capVal_mono_f
#print axioms FffProofs.Carnage.cap_live
#print axioms FffProofs.Carnage.cap_witness
#print axioms FffProofs.Carnage.cap_err_reachable
#print axioms FffProofs.Carnage.validate_bounds_ok_iff
#print axioms FffProofs.Carnage.pause_covers_lock_iff
#print axioms FffProofs.Carnage.lock_uncovered_counter_state
#print axioms FffProofs.Carnage.validator_accepts_zero
#print axioms FffProofs.Carnage.mainnet_pause_accepted
#print axioms FffProofs.Carnage.mainnet_pause_covers
#print axioms FffProofs.Carnage.expire_ok
#print axioms FffProofs.Carnage.expire_err
#print axioms FffProofs.Carnage.expire_clears_pending
#print axioms FffProofs.Carnage.expire_witness
-- Carnage batch, transcription-based (targets 47, 49, 50, 55)
#print axioms FffProofs.Carnage.total_buy_le_cap
#print axioms FffProofs.Carnage.wrap_le_available
#print axioms FffProofs.Carnage.wrap_keeps_rent
#print axioms FffProofs.Carnage.wsol_stranded
#print axioms FffProofs.Carnage.wsol_nets_zero
#print axioms FffProofs.Carnage.wsol_strands
#print axioms FffProofs.Carnage.stranded_case_shape
#print axioms FffProofs.Carnage.wsol_stranded_witness
#print axioms FffProofs.Carnage.floor_implied_nat
#print axioms FffProofs.Carnage.slippage_floor_implied
#print axioms FffProofs.Carnage.slippage_floor_fires_on_dust
#print axioms FffProofs.Carnage.amm_checks_pass_iff
#print axioms FffProofs.Carnage.buy_revert_iff
#print axioms FffProofs.Carnage.one_lamport_reverts
#print axioms FffProofs.EpochSm.zip_all_eq
#print axioms FffProofs.EpochSm.allM_true
#print axioms FffProofs.EpochSm.arr_eq_of_true
#print axioms FffProofs.EpochSm.consume_ok_inv
#print axioms FffProofs.EpochSm.ite3
#print axioms FffProofs.EpochSm.trig_ok_inv
#print axioms FffProofs.EpochSmTax.derive_taxes_spec
#print axioms FffProofs.EpochSmTax.one_low_one_high
#print axioms FffProofs.EpochSmTax.tax_sums
#print axioms FffProofs.EpochSmTax.carnage_action_spec
#print axioms FffProofs.EpochSmTax.carnage_target_spec
#print axioms FffProofs.EpochSm.ck32
#print axioms FffProofs.EpochSm.ck8
#print axioms FffProofs.EpochSm.inv_g0
#print axioms FffProofs.EpochSm.inv_trig
#print axioms FffProofs.EpochSm.inv_retry
#print axioms FffProofs.EpochSm.reason_none_age
#print axioms FffProofs.EpochSm.rates_of_derive
#print axioms FffProofs.EpochSm.inv_cons
#print axioms FffProofs.EpochSm.fin_add
#print axioms FffProofs.EpochSm.inv_term
#print axioms FffProofs.EpochSm.inv_act
#print axioms FffProofs.EpochSm.inv_pause
#print axioms FffProofs.EpochSm.inv_carn
#print axioms FffProofs.EpochSm.inv_step
#print axioms FffProofs.EpochSm.reach_inv
#print axioms FffProofs.EpochSm.phase_exclusion
#print axioms FffProofs.EpochSm.low_bounds
#print axioms FffProofs.EpochSm.high_bounds
#print axioms FffProofs.EpochSm.rates_reachable
#print axioms FffProofs.EpochSm.term_keeps_rates
#print axioms FffProofs.EpochSm.rates_frame
#print axioms FffProofs.EpochSm.trig_epoch
#print axioms FffProofs.EpochSm.epoch_frame
#print axioms FffProofs.EpochSm.epoch_mono
#print axioms FffProofs.EpochSm.attempts_le_three
#print axioms FffProofs.EpochSm.full_reveal_window
#print axioms FffProofs.EpochSm.retry_windows
#print axioms FffProofs.EpochSm.public_never_third
#print axioms FffProofs.EpochSm.consume_term_exclusive
#print axioms FffProofs.EpochSm.finalise_fresh
#print axioms FffProofs.EpochSm.consume_bound
#print axioms FffProofs.EpochSm.requests_fresh
#print axioms FffProofs.EpochSm.seeds_distinct
#print axioms FffProofs.EpochSm.request_new_trig
#print axioms FffProofs.EpochSm.request_new_retry
#print axioms FffProofs.EpochSm.bounty_exact
#print axioms FffProofs.EpochSm.bounty_once
#print axioms FffProofs.EpochSm.term_enabled
#print axioms FffProofs.EpochSm.carnage_deadline_bound
#print axioms FffProofs.EpochSm.trig_bridge
#print axioms FffProofs.EpochSm.retry_bridge
#print axioms FffProofs.EpochSm.consume_bridge
#print axioms FffProofs.EpochSm.term_bridge
#print axioms FffProofs.EpochSm.act_bridge
#print axioms FffProofs.EpochSm.set_pause_bridge
#print axioms FffProofs.EpochSm.clear_pause_bridge
#print axioms FffProofs.EpochSm.init_bridge
#print axioms FffProofs.EpochSm.witness_run
#print axioms FffProofs.EpochSm.consume_keeps_pause
#print axioms FffProofs.EpochSm.arb_reach_inv
#print axioms FffProofs.EpochSm.authority_changes_only_by_accept
#print axioms FffProofs.Amm.astep_same_keys
#print axioms FffProofs.Amm.init_keeps_lock
#print axioms FffProofs.Amm.locked_false_forever
#print axioms FffProofs.Amm.remove_exact
#print axioms FffProofs.Amm.add_never_lowers_k
#print axioms FffProofs.Amm.remove_proportional
#print axioms FffProofs.Amm.removes_never_empty
#print axioms FffProofs.Amm.split_swap_handler_atob
#print axioms FffProofs.Amm.split_swap_handler_btoa
#print axioms FffProofs.Amm.U128.checked_div_zero
#print axioms FffProofs.Amm.compute_quote_ok
#print axioms FffProofs.Amm.add_price_step
#print axioms FffProofs.Amm.add_step_orient
#print axioms FffProofs.Amm.add_orient_fixed
#print axioms FffProofs.Amm.add_chain_price
#print axioms FffProofs.Amm.Vault.meta_all
#print axioms FffProofs.Amm.Vault.leg_into
#print axioms FffProofs.Amm.Vault.leg_out_of
#print axioms FffProofs.Amm.Vault.vmeta_step
#print axioms FffProofs.Amm.Vault.swap_atob_keeps_vaults
#print axioms FffProofs.Amm.Vault.swap_btoa_keeps_vaults
#print axioms FffProofs.Amm.Vault.remove_keeps_vaults
#print axioms FffProofs.Amm.Vault.add_keeps_vaults
#print axioms FffProofs.Amm.Vault.init_vaults
#print axioms FffProofs.Amm.Vault.ext_keeps_vaults
#print axioms FffProofs.Amm.Vault.vaults_cover_reserves
#print axioms FffProofs.Amm.Vault.pool_always_backed
#print axioms FffProofs.Amm.Witness2.init_pool_eq
#print axioms FffProofs.Amm.Witness2.swap_reachable_amt
#print axioms FffProofs.Amm.Witness2.locked_run_not_vacuous
#print axioms FffProofs.Amm.Witness2.remove_run_not_vacuous
#print axioms FffProofs.Amm.Witness2.add_chain_not_vacuous
#print axioms FffProofs.Amm.Witness2.split_not_vacuous
#print axioms FffProofs.Amm.VaultWitness.xfer_ok
#print axioms FffProofs.Amm.VaultWitness.init_reachableV
#print axioms FffProofs.Amm.VaultWitness.init_poolV
#print axioms FffProofs.Amm.VaultWitness.swap_reachableV
#print axioms FffProofs.Amm.VaultWitness.vault_run_not_vacuous
#print axioms FffProofs.Amm.Witness2.init_keeps_stale_lock
#print axioms FffProofs.Vote.current_week_spec
#print axioms FffProofs.Vote.current_week_ok
#print axioms FffProofs.Vote.current_week_err
#print axioms FffProofs.Vote.current_week_inv
#print axioms FffProofs.Vote.listEqM_u8
#print axioms FffProofs.Vote.slice_eq_array_u8
#print axioms FffProofs.Vote.vote_id_eq
#print axioms FffProofs.Vote.vec_val_len
#print axioms FffProofs.Vote.u128_add_cast_some
#print axioms FffProofs.Vote.vec_index_range
#print axioms FffProofs.Vote.init_spec
#print axioms FffProofs.Vote.finalize_ok_inv
#print axioms FffProofs.Vote.cast_ok_inv
#print axioms FffProofs.Vote.bind_eq_ok_iff
#print axioms FffProofs.Vote.spec_exists
#print axioms FffProofs.Vote.cast_live_eff
#print axioms FffProofs.Vote.fin_live_eff
#print axioms FffProofs.Vote.init_vinv
#print axioms FffProofs.Vote.sumW_cons
#print axioms FffProofs.Vote.u8_0_ne_1
#print axioms FffProofs.Vote.cast_step_vinv
#print axioms FffProofs.Vote.fin_step_vinv
#print axioms FffProofs.Vote.step_vinv
#print axioms FffProofs.Vote.vinv_forever
#print axioms FffProofs.Vote.tally_eq_sum_receipts
#print axioms FffProofs.Vote.counters_grow
#print axioms FffProofs.Vote.counters_grow_run
#print axioms FffProofs.Vote.receipts_kept
#print axioms FffProofs.Vote.finalized_at_most_once
#print axioms FffProofs.Vote.fin_target_above
#print axioms FffProofs.Vote.last_finalized_rises
#print axioms FffProofs.Vote.last_finalized_monotone
#print axioms FffProofs.Vote.finalized_kept
#print axioms FffProofs.Vote.skipped_never_finalized
#print axioms FffProofs.Vote.week_governs_next
#print axioms FffProofs.Vote.policy_burn_val
#print axioms FffProofs.Vote.policy_lp_val
#print axioms FffProofs.Vote.burn_iff
#print axioms FffProofs.Vote.tie_is_lp_default
#print axioms FffProofs.Vote.lp_win_no_default
#print axioms FffProofs.Vote.tallyRead_det
#print axioms FffProofs.Vote.fin_caller_independent
#print axioms FffProofs.Vote.fin_live_caller_independent
#print axioms FffProofs.Vote.read_of_link
#print axioms FffProofs.Vote.finalize_policy_from_receipts
#print axioms FffProofs.Vote.calendar_checks
#print axioms FffProofs.Vote.genesis_live
#print axioms FffProofs.Vote.week_live
#print axioms FffProofs.Vote.genesis_is_monday_midnight
#print axioms FffProofs.Vote.every_week_starts_monday
#print axioms FffProofs.Vote.exactly_one_week
#print axioms FffProofs.Vote.before_genesis_err
#print axioms FffProofs.Vote.current_week_bracket
#print axioms FffProofs.Vote.vote_in_current_week
#print axioms FffProofs.Vote.finalize_after_week_end
#print axioms FffProofs.Vote.init_moves_nothing
#print axioms FffProofs.Vote.cast_moves_nothing
#print axioms FffProofs.Vote.fin_moves_nothing
#print axioms FffProofs.Vote.Witness.cast_ok_of
#print axioms FffProofs.Vote.Witness.stake_len
#print axioms FffProofs.Vote.Witness.stake_disc
#print axioms FffProofs.Vote.Witness.stake_key
#print axioms FffProofs.Vote.Witness.stake_amt
#print axioms FffProofs.Vote.Witness.s_val
#print axioms FffProofs.Vote.Witness.u128_checked_add_ok
#print axioms FffProofs.Vote.Witness.cast_s_val
#print axioms FffProofs.Vote.Witness.cast_reachable
#print axioms FffProofs.Vote.Witness.weight_of_stake
#print axioms FffProofs.Vote.Witness.pk_ne
#print axioms FffProofs.Vote.Witness.ka_ne_kb
#print axioms FffProofs.Vote.Witness.two_wallets_double_weight
#print axioms FffProofs.Vote.Witness.fin_ok_of
#print axioms FffProofs.Vote.Witness.fin_ok_absent
#print axioms FffProofs.Vote.Witness.weeks_exist
#print axioms FffProofs.Vote.Witness.vote_run_not_vacuous
-- Tax batch: live helpers (FffTax, machine-translated) and lane transcriptions (targets 11, 12, 13, 23, 28, 67)
#print axioms FffProofs.TaxLive.get_tax_bps_spec
#print axioms FffProofs.TaxLive.get_tax_bps_live
#print axioms FffProofs.TaxLive.genesis_fields_live
#print axioms FffProofs.TaxLive.consume_rates_live
#print axioms FffProofs.TaxLive.pk_eq
#print axioms FffProofs.TaxLive.classify_ok_spec
#print axioms FffProofs.TaxLive.classify_rejects
#print axioms FffProofs.TaxLive.calculate_tax_same
#print axioms FffProofs.TaxLive.LiveRate.lt
#print axioms FffProofs.TaxLive.live_after_tax_pos
#print axioms FffProofs.TaxLanes.liveTax_of
#print axioms FffProofs.TaxLanes.liveSplit_of
#print axioms FffProofs.TaxLanes.liveTax_eq
#print axioms FffProofs.TaxLanes.liveTax_le
#print axioms FffProofs.TaxLanes.liveSplit_eq
#print axioms FffProofs.TaxLanes.debits_append
#print axioms FffProofs.TaxLanes.step_sys_lam
#print axioms FffProofs.TaxLanes.step_sys_amt
#print axioms FffProofs.TaxLanes.step_deposit
#print axioms FffProofs.TaxLanes.split_ok
#print axioms FffProofs.TaxLanes.split_debits
#print axioms FffProofs.TaxLanes.gates_ok_iff
#print axioms FffProofs.TaxLanes.gates_ok_imp
#print axioms FffProofs.TaxLanes.solBuy_pause
#print axioms FffProofs.TaxLanes.solBuyWsol_pause
#print axioms FffProofs.TaxLanes.splBuy_pause
#print axioms FffProofs.TaxLanes.solSell_pause
#print axioms FffProofs.TaxLanes.splSell_pause
#print axioms FffProofs.TaxLanes.taxed_lanes_respect_pause
#print axioms FffProofs.TaxLanes.solBuy_conserves
#print axioms FffProofs.TaxLanes.solBuyWsol_conserves
#print axioms FffProofs.TaxLanes.splBuy_conserves
#print axioms FffProofs.TaxLanes.sell_gross_is_diff
#print axioms FffProofs.TaxLanes.run_append
#print axioms FffProofs.TaxLanes.split_run
#print axioms FffProofs.TaxLanes.fin_create_init
#print axioms FffProofs.TaxLanes.fin_create_init_amm
#print axioms FffProofs.TaxLanes.solSell_ok
#print axioms FffProofs.TaxLanes.solSell_conserves
#print axioms FffProofs.TaxLanes.solSell_sa_restored
#print axioms FffProofs.TaxLanes.solBuyWsol_cycle
#print axioms FffProofs.TaxLanes.splSell_ok
#print axioms FffProofs.TaxLanes.splSell_never_overforwards
#print axioms FffProofs.TaxLanes.gates_err
#print axioms FffProofs.TaxLanes.split_err
#print axioms FffProofs.TaxLanes.solBuy_err
#print axioms FffProofs.TaxLanes.solBuyWsol_err
#print axioms FffProofs.TaxLanes.splBuy_err
#print axioms FffProofs.TaxLanes.buys_never_insufficient
#print axioms FffProofs.TaxLanes.solSell_err
#print axioms FffProofs.TaxLanes.splSell_err
#print axioms FffProofs.TaxLanes.sells_never_insufficient
#print axioms FffProofs.TaxLanes.consume_never_shortens
#print axioms FffProofs.TaxLanes.okReads_live
#print axioms FffProofs.TaxLanes.lanes_reachable
#print axioms FffProofs.TaxLanes.pause_refuses_one_slot_early
-- batch epoch2 (targets 60 and 64)
#print axioms FffProofs.Staking.unstake_keeps_last
#print axioms FffProofs.Staking.sstep_last
#print axioms FffProofs.EpochSm.term_succeeds
#print axioms FffProofs.EpochSm.vrf_pending_epoch_pos
#print axioms FffProofs.EpochSm.toC_injective
#print axioms FffProofs.EpochSm.toC_expired
#print axioms FffProofs.EpochSm.expire_from_reach
#print axioms FffProofs.EpochSm.idle_within_1500
#print axioms FffProofs.EpochSm.staking_side_condition
#print axioms FffProofs.EpochSm.jreach_parts
#print axioms FffProofs.EpochSm.pending_epoch_not_finalised
#print axioms FffProofs.EpochSm.already_updated_never_fires
#print axioms FffProofs.EpochSm.finalise_cpi_succeeds
#print axioms FffProofs.EpochSm.terminal_live_joint
#print axioms FffProofs.EpochSm.joint_not_vacuous
#print axioms FffProofs.Carnage.eff_check_false_iff
#print axioms FffProofs.Carnage.out_check_false_iff
#print axioms FffProofs.Carnage.buy_reverts_live
#print axioms FffProofs.Carnage.one_lamport_reverts_live

#print axioms FffProofs.EpochSm.chain_span
#print axioms FffProofs.EpochSm.trig_spacing
#print axioms FffProofs.EpochSm.bounty_drain
#print axioms FffProofs.EpochSm.keyOf_ne
#print axioms FffProofs.EpochSm.zeroKey_eq
#print axioms FffProofs.EpochSm.arb_witness
#print axioms FffProofs.EpochSm.witness_run_full
#print axioms FffProofs.EpochSm.joint_not_vacuous_full
#print axioms FffProofs.EpochSm.ok_of_spec
#print axioms FffProofs.EpochSm.carnage_triggered_spec
#print axioms FffProofs.EpochSm.carnage_pending_reachable
-- Target 100 (batch layout): byte layouts and constant mirrors.
#print axioms FffProofs.Layout.arr_ext
#print axioms FffProofs.Layout.u64_le_roundtrip
#print axioms FffProofs.Layout.u16_le_roundtrip
#print axioms FffProofs.Layout.u32_le_roundtrip
#print axioms FffProofs.Layout.u128_le_roundtrip
#print axioms FffProofs.Layout.i64_le_roundtrip
#print axioms FffProofs.Layout.u64_read
#print axioms FffProofs.Layout.eU8_inj
#print axioms FffProofs.Layout.eBool_inj
#print axioms FffProofs.Layout.eArr_inj
#print axioms FffProofs.Layout.eU16_inj
#print axioms FffProofs.Layout.eU32_inj
#print axioms FffProofs.Layout.eU64_inj
#print axioms FffProofs.Layout.eU128_inj
#print axioms FffProofs.Layout.eI64_inj
#print axioms FffProofs.Layout.app_split
#print axioms FffProofs.Layout.epoch_owner_len
#print axioms FffProofs.Layout.epoch_tax_len
#print axioms FffProofs.Layout.epoch_tax_agrees
#print axioms FffProofs.Layout.epoch_tax_inj
#print axioms FffProofs.Layout.epoch_tax_decodes
#print axioms FffProofs.Layout.epoch_carnage_agrees
#print axioms FffProofs.Layout.arb_owner_len
#print axioms FffProofs.Layout.arb_data_len_const
#print axioms FffProofs.Layout.arb_amm_agrees
#print axioms FffProofs.Layout.arb_tax_agrees
#print axioms FffProofs.Layout.arb_carnage_agrees
#print axioms FffProofs.Layout.arb_amm_inj
#print axioms FffProofs.Layout.arb_tax_inj
#print axioms FffProofs.Layout.arb_amm_decodes
#print axioms FffProofs.Layout.arb_tax_decodes
#print axioms FffProofs.Layout.mirrors_decode_nonvacuous
#print axioms FffProofs.Layout.pool_len
#print axioms FffProofs.Layout.pool_account_len_matches
#print axioms FffProofs.Layout.off_disc
#print axioms FffProofs.Layout.off_mint_a
#print axioms FffProofs.Layout.off_mint_b
#print axioms FffProofs.Layout.off_reserve_a
#print axioms FffProofs.Layout.off_reserve_b
#print axioms FffProofs.Layout.off_initialized
#print axioms FffProofs.Layout.off_len
#print axioms FffProofs.Layout.slice_eq_u8
#print axioms FffProofs.Layout.from_eArr
#print axioms FffProofs.Layout.u64_from_eU64
#print axioms FffProofs.Layout.read_pool_mint_a_ok
#print axioms FffProofs.Layout.read_pool_reserves_ok
#print axioms FffProofs.Layout.read_faction_pool_ok
#print axioms FffProofs.Layout.read_faction_pool_uninit
#print axioms FffProofs.Layout.user_stake_len
#print axioms FffProofs.Layout.staked_balance_offset
#print axioms FffProofs.Layout.stake_read_owner
#print axioms FffProofs.Layout.stake_read_of_owner
#print axioms FffProofs.Layout.cast_weight_is_staked_balance
#print axioms FffProofs.Layout.amm_fee_mirror
#print axioms FffProofs.Layout.amm_fee_is_100
#print axioms FffProofs.Layout.sol_pool_fee_within_cap
#print axioms FffProofs.Layout.staking_bps_mirror
#print axioms FffProofs.Layout.carnage_bps_mirror
#print axioms FffProofs.Layout.bps_denominator_mirror
#print axioms FffProofs.Layout.treasury_bps_is_remainder
#print axioms FffProofs.Layout.split_shares_sum
#print axioms FffProofs.Layout.micro_threshold_mirror
#print axioms FffProofs.Layout.micro_threshold_value
