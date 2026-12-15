# Mutation tests, live `unstake` and `stake` handlers (2026-12-14)

> Record of the mutation runs (2026-12-14/15). Rows whose only killing theorems belong to targets that are not published here were removed, and the totals adjusted; row ids are kept, so some numbers are missing. `File:line` references are to the proof files as they were at the time of each run.

Each line is one deliberate bug, applied with `scripts/mutate.sh` to a throwaway copy of the
pinned Rust (the pinned copy is never edited), then re-extracted and rebuilt. KILLED = a proof in
`lean/FffProofs` stopped building, which is what should happen. Line numbers are in the live
files at `09fa2c6fc`. Result: **11/11 killed.** (Proof line numbers are from the run before
`stake_ok_inv` gained its new-user conjunct and `Solvency.lean` was added.)

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| U1 | unstake.rs:162 | forfeit not added to pending (`checked_add(0)`) | KILLED | Unstake.lean:161 |
| U2 | unstake.rs:164 | rewards_earned not zeroed on unstake | KILLED | Unstake.lean:202 |
| U3 | unstake.rs:175 | total_staked lowered by amount / 2 | KILLED | Unstake.lean:168 |
| U4 | unstake.rs:203 | token CPI sends amount / 2 | KILLED | Unstake.lean:190-192 |
| U5 | unstake.rs:140 | dust rule `<` → `<=` | KILLED | Unstake.lean:146-147 |
| U6 | unstake.rs:130 | cooldown halved | KILLED | Unstake.lean:124-125 |
| U7 | unstake.rs:114 | owner check made vacuous | KILLED | Unstake.lean:114-115 |
| S1 | stake.rs:125 | total_staked raised by amount / 2 | KILLED | Stake.lean:81 |
| S2 | stake.rs:120 | balance raised by amount / 2 | KILLED | Stake.lean:79 |
| S3 | stake.rs:139 | token CPI sends amount / 2 | KILLED | Stake.lean:89-91 |
| S4 | stake.rs:115 | `update_rewards` removed (new stake would earn on past epochs) | KILLED | Stake.lean:72 |

Earlier batches: `claim` 7/7 killed (no rent reserve, pay double, earned not cleared, rent check
off by one, escrow not debited, `update_rewards` removed, owner check vacuous; "pay double" first
used `saturating_mul`, which Aeneas does not model, and was re-run with `+`); `update_cumulative`
7/7 killed (see README).

## After the independent review (CPI arguments pinned)
The review showed that swapping the CPI's accounts or dropping its signer seeds would have
survived, because only the amount was pinned. After pinning every argument:

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| P1 | unstake.rs:198,200 | CPI source and destination swapped | KILLED | Unstake.lean:212 |
| P2 | unstake.rs:205 | signer seeds replaced by `&[]` | KILLED | Unstake.lean:212 |

## Target 7 token half (TokenVault.lean, Token-2022 spec T22)
Rust mutations (throwaway copies, re-extracted and rebuilt):

| # | File | Bug | Result | Broke |
|---|---|---|---|---|
| T1 | stake.rs | CPI source and destination swapped (vault → user on stake) | KILLED | Stake.lean:115 |
| T2 | unstake.rs | CPI sends `amount + 1` | KILLED | Unstake.lean:200-202 |
| T3 | unstake.rs | CPI authority = the user instead of the pool PDA | KILLED | Unstake.lean:210 |

Statement mutations of `TokenVault.lean` (does each theorem really need what it says?):

| # | Change | Result | Broke |
|---|---|---|---|
| N1 | stake's T22 hypothesis with direction reversed (vault → user) | KILLED | the vault-balance step (rewrite fails: the vault is now the source) |
| N3 | invariant without "vault has no delegate" | KILLED | `vault_meta` (the delegate case cannot be closed) |
| N4 | unstake's T22 hypothesis moving `a1 + 1` | KILLED | `omega` in `unstake_keeps_vault` |

Two hypotheses could not be mutation-tested meaningfully, because removing them only breaks a
name reference. They are needed by counterexample instead:
- `hP` (stake's signer is not the pool PDA). Take signer = P and the source token account = the
  vault. Then T22 allows it (P owns the vault), it is a self-transfer so nothing moves, and
  total_staked still rises by `amount`. So the invariant breaks.
- T22's owner/delegate check. Without it, the same self-transfer is allowed for any signer.

Live check (read-only, mainnet, 2026-12-14): vault 11,405,710.936345 MOTION = total_staked
11,405,710.936345.

## deposit_rewards + initialize_stake_pool (InitDeposit.lean), and the trace theorem (Trace.lean)

| # | File | Bug | Result | Broke |
|---|---|---|---|---|
| D1 | deposit_rewards.rs:92 | pending raised by amount / 2 | KILLED | InitDeposit.lean:47 (`deposit_ok_inv`), :252 |
| D2 | deposit_rewards.rs:100 | escrow reconciliation made vacuous (`>= 0`) | KILLED | InitDeposit.lean:53-57 |
| I1 | initialize_stake_pool.rs:162 | total_staked = MINIMUM_STAKE + 1 | KILLED | InitDeposit.lean:94, :195 |
| I2 | initialize_stake_pool.rs:136 | accumulator starts at 1 | KILLED | InitDeposit.lean:95 |
| I3 | initialize_stake_pool.rs:156 | dead-stake CPI sends MINIMUM_STAKE / 2 | KILLED | InitDeposit.lean:89-91, :195 |

Statement mutations of `Trace.lean`:

| # | Change | Result | Broke |
|---|---|---|---|
| R1 | outside steps may lower the escrow | KILLED | `sstep_preserves` (outside case) |
| R2 | invariant with no dead stake (Books 0) | KILLED | `books_min` uses (AccBound needs total_staked ≥ 1 MOTION) |
| R3 | deposit step without the Tax transfer into escrow | KILLED | `sstep_preserves` (deposit case) |
| R4 | AccBound with 10^11 instead of 10^12 | KILLED | `acc_step_le` |

## Target 8 (NoBrick.lean) and target 5 (Lifetime.lean), any run

| # | File | Bug | Result | Broke |
|---|---|---|---|---|
| B1 | update_cumulative.rs:100 | total_distributed grows by pending / 2 (under-counts what was finalised) | KILLED | UpdateCumulative.lean:101, :139 (the handler spec that PosBound's update step rests on) |

Statement mutations (does each theorem really need what it says?):

| # | Change | Result | Broke |
|---|---|---|---|
| N8a | drop "escrow ≤ u64::MAX" | KILLED | the add bound in `update_rewards_never_bricks` (nothing else in the model bounds the escrow) |
| N8b | PosBound with 10^17 instead of 10^18 | KILLED | `update_cumulative_keeps_pos` (Lean hit its recursion limit on the literal; the statement is false anyway, see below) |
| N8b′ | PosBound with total_distributed / 2 | KILLED | `update_cumulative_keeps_pos` (the rewrite of the update step no longer matches) |
| N8c | claim the credit is one more than it is | KILLED | `update_rewards_never_bricks` (does not match the live result) |
| L1 | share grows by only half the pro-rata slice | KILLED | `gstep_preserves_ginv` (cumul case, `linarith`) and `lifetime_credit_le_share` |
| L2 | a user step credits twice what `update_rewards` credited | KILLED | `gstep_preserves_ginv` (user case, `linarith`) |
| L3 | user label without "checkpoint moved to the accumulator" | KILLED | `gstep_preserves_ginv` (user case) |

N8a, N8b, N8b′ and L3 fail where the proof uses the removed fact, so they also count as "needed by
counterexample":
- N8a: the world allows any escrow, and a position's earned can be as large as solvency allows.
- N8b: one epoch with pending = p and a single position holding all of total_staked moves its
  term by p × 10^18 (up to flooring), more than 10^17 × p.
- L3: without the checkpoint move, the same growth could be credited again at the next step,
  so credited would pass share. That is the double pay that target 5 rules out.


## AMM handlers (targets 17 and 76, handler level)

Source mutations, run with `scripts/mutate.sh` on the `fff_amm` copies (each re-runs Charon,
Aeneas and the full Lean build; the pristine copies and `check-source.sh` are untouched):

| # | File | Bug | Result | Broke |
|---|---|---|---|---|
| A1 | remove_liquidity_double_sided.rs:90 | dust floor `remaining_a >= 1_000` weakened to `>= 0` | KILLED | AmmHandlers.lean:821 (`compute_remove_ok`, the floor the forever theorem rests on) |
| A2 | initialize_pool.rs:51 | `amount_a > 0 && amount_b > 0` → `amount_b > 0` (allow a zero seed on side A) | KILLED | AmmHandlers.lean:122 (`init_ok_inv`) |
| A3 | swap_sol_pool.rs:173 | reserve_out reduced by `reserve_out` instead of `amount_out` (drain the output side) | KILLED | AmmHandlers.lean:360, :362, :486, :488 (`swap_ok_inv_atob` and `swap_ok_inv_btoa`) |
| A4 | swap_sol_pool.rs:170 | reserve_in grows by `lp_fee` instead of `amount_in` | KILLED | AmmHandlers.lean:356, :358, :482, :484 (both swap inversions) |
| A5 | add_liquidity_double_sided.rs:250, :260 | `checked_add(faction_amount)` → `checked_sub` on both orientations (add shrinks the pool) | KILLED | AmmHandlers.lean:755, :758 (`add_ok_inv`) |

Statement mutations (`FffProofs.Amm.Mut` scratch namespace, each with an unmutated control that
builds with 0 errors):

| # | Change | Result | Broke |
|---|---|---|---|
| S1 | forever theorem claims `1000 ≤ reserve_a` instead of `0 < reserve_a` | KILLED (2 errors) | `reserves_pos_forever` (init accepts a seed of 1, so the claim is false at the first state) |
| S2 | remove's dust floor stated as 1001 | KILLED | `remove_leaves_dust_floor` |
| S3 | swap's new reserve_in stated as old + amount_in − 1 | KILLED | `swap_atob_reserve_in` |
| S4 | overflow iff: `<` → `≤` (claim the add fails at exactly u64::MAX) | KILLED | `checked_add_none_iff` |
| S5 | `swap_keeps_pos` without its "reserves > 0 before" premise | KILLED | `swap_keeps_pos` (with reserve_in = 0 the output can be the whole reserve_out) |
| H1 | `init_ok_inv` with `reserve_a := b` in the stored record | KILLED (4 errors) | `init_ok_inv` |

Non-vacuity: `init_reachable`, `swap_reachable` (any SPL pool with reserves > 0 and room for the
trade), `add_reachable`, `remove_reachable` and `amm_run_not_vacuous` (one concrete run
init → remove → add → swap where every step returns Ok and the end state has both reserves > 0),
so none of the handler theorems holds only because its premise is impossible.

## Conversion vault + transfer hook (targets 20, 21, 84–86, 90–93)

Source mutations, run with `scripts/mutate.sh` on the `fff_vault` / `fff_hook` copies (each
re-runs Charon, Aeneas and the full Lean build; the pristine copies are untouched):

| # | File | Bug | Result | Broke |
|---|---|---|---|---|
| V-M1 | fff_vault convert.rs:105 | MOTION → ZIG multiplies by `CONVERSION_RATE + 1` (mints 101 per MOTION) | KILLED | VaultConvert.lean:51 (`compute_output_cases`, which every vault value theorem rests on) |
| V-M2 | fff_vault convert_v2.rs:19 | owner check `==` → `!=` (convert from an account the signer does not own) | KILLED | VaultHandlers.lean:128–180, 13 errors (`convert_v2_ok_inv`) |
| H-M3 | fff_hook transfer_hook.rs:172 | `is_whitelisted` empty-account branch `return false` → `return true` | KILLED | HookTransfer.lean:49 (`is_whitelisted_true`) |
| H-M4 | fff_hook burn_authority.rs:38 | burn writes `Some(signer)` instead of `None` | KILLED | HookAdmin.lean:91 (`burn_ok_inv`) |
| H-M5 | fff_hook add_whitelist_entry.rs:18 | authority check `==` → `!=` (anyone but the authority may whitelist) | KILLED | HookAdmin.lean:42, :52 (`add_ok_inv`) |

Statement mutations (each altered statement re-proved with the original proof):

| # | Change | Result |
|---|---|---|
| SM1 | ZIG → MOTION → ZIG loses nothing (`z = a`) | KILLED |
| SM2 | rejection threshold `a < 99` instead of `< 100` | KILLED |
| SM3 | base case with half the vault's MOTION | KILLED (norm_num: False) |
| SM4 | hook accepts without the `check_is_transferring` conjunct | KILLED |
| SM5 | the whitelist authority never changes over a run | KILLED |

Non-vacuity: `convert_reachable`, `convert_v2_reachable`, `convert_never_loses_not_vacuous`,
`inv21_not_vacuous`, `burn_reachable`, `xfer_reachable`, `add_reachable`, `init_reachable`,
`admin_run_not_vacuous`, `hook_not_vacuous`, `Relay.Witness.relay_not_vacuous`.
## MATHS batch — statement mutations

Each mutant is a scratch copy of one `Maths*.lean` file with ONE statement changed, compiled
standalone outside the repo (`lake env lean /tmp/mmut/M*.lean`); the unmutated files build with
0 errors (verify.sh). KILLED = Lean rejects the mutated file; "Broke" lists the theorems that
carry the errors.

| # | Change | Result | Broke |
|---|---|---|---|
| M1 | sell gross floor over-reject claimed ≤ 1 raw unit (was ≤ 2) | KILLED | `gross_floor_gap_le_two` (false: `gross_floor_not_tight` is a gap of 2) |
| M2 | NS-1 build check claimed to hold up to 3456 bps (was 3455) | KILLED | `capIneq_iff` |
| M3 | best-of-3 grinding bounded by the best-of-2 figure 1 − (245/256)² | KILLED | `grinding_bound` |
| M4 | long-run expected buy tax 751 bps (was 750) | KILLED (2) | `long_run`, `long_run_limit` |
| M5 | same-token minimum loss raised by 10⁻⁸ | KILLED | `same_token_range` |
| M6 | cap ratio with k = 54/31 ≈ 1.74 instead of 54/25 | KILLED | `live_cap_conditions` |
| M7 | pool-side sandwich-safe threshold 7.649% (was 7.648%) | KILLED (2) | `user_threshold_live`, `user_sell_safe_live` |
| M8 | buy-side threshold 7.726% of SOL spend (was 7.725%) | KILLED (2) | `user_threshold_live`, `user_buy_safe_live` |
| M9 | lane key lemma with K ≤ a²μ weakened to K ≤ a²μ + 1 | KILLED (5) | `lane_key`, `buy_sandwich_safe`, `sell_sandwich_safe` (false: K = 1, μ = 0, V = 0) |
| M10 | inflated-read lemma without a³c ≥ 1 − a² | KILLED (3) | `inflated_key`, `inflated_safe_of` (false: K = a², c = 0.001, x ≫ X) |
| M11 | MOTION band edge inclusive (β ≤ α instead of β < α) | KILLED (4) | `mobius_profit_iff`, `motion_band` (at α = β nothing pays) |
| M12 | cheap-route friction 3.9404% (was 3.940399%) | KILLED | `dead_band_live_cheap` |
| M14 | sharpness witness moved inside the safe zone (7.64%) | KILLED | `user_threshold_sharp` |
| M15 | taxed-buy worked example off by one raw unit | KILLED | `buy_example` |

14 of 14 killed.
## Carnage batch (`scripts/mutate-carnage.sh`, live Rust, re-extracted FffCarnage only)
Line numbers are in the pinned copies under `rust/fff_carnage/src` (= live at `09fa2c6fc`).
Result: **7/7 killed.** C9 and C11 were re-run on a clean tree (the first runs overlapped
with in-progress proof edits or the shared-toolchain outage); the table shows the clean runs.

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| C1 | carnage_execution.rs:438 | friction adds one AMM fee, not two | KILLED | CarnageCap.lean:17 (`friction_spec`) |
| C2 | carnage_execution.rs:500 | cap multiplies by 26, not `CARNAGE_CAP_K_NUM` | KILLED | CarnageCap.lean:70, 74, 83, 92 |
| C3 | carnage_execution.rs:501 | cap divides by 1,000 × DEN | KILLED | CarnageCap.lean:70, 83 |
| C8 | expire_carnage.rs:78 | expiry allowed AT the deadline (`>=`) | KILLED | CarnageExpire.lean:44, 61 |
| C9 | expire_carnage.rs:97 | expiry leaves `carnage_pending` set | KILLED | CarnageExpire.lean:44 |
| C10 | arb_config.rs:79 | pause may equal the epoch length | KILLED | CarnagePause.lean:18 |
| C11 | arb_config.rs:71 | pause cap 299, not 300 | KILLED | CarnagePause.lean:18 |

Transcription / statement mutations (edit the hand transcription or the claim, re-check the file):
**6/6 killed.** T1 WSOL left-over claimed `sale − cap + 1`; T2 `total_buy < cap`; T3 wrap
≤ available − 1; T4 the floor at 96% instead of 85%; T5 one-lamport revert at fee 0; T10 lock
covered from `pause_slots ≥ 49`.

## Epoch state-machine batch (`scripts/mutate-epoch.sh`, live Rust, re-extracted FffEpochSm only)
Line numbers are in the pinned copies under `rust/fff_epoch_sm/src` (= live at `09fa2c6fc`).
Baseline B0 (a comment-only edit, consume_randomness.rs:136) **SURVIVED**, as it must, so the
pipeline itself does not break proofs. Result: **10/10 killed.**

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| E1 | trigger_epoch_transition.rs:225 | epoch advances by 2 | KILLED | `trig_ok_inv` |
| E2 | trigger_epoch_transition.rs:211 | trigger allowed while Carnage is pending | KILLED | `trig_ok_inv` |
| E3 | consume_randomness.rs:269 | consume leaves `taxes_confirmed` false | KILLED | `consume_ok_inv` |
| E4 | constants.rs:170 | `MAX_VRF_ATTEMPTS` 2, not 3 | KILLED | `terminal_vrf_reason_eq` |
| E5 | consume_randomness.rs:152 | randomness account must NOT be the pending one (`!=`) | KILLED | `consume_ok_inv` |
| E6 | constants.rs:190 | Carnage deadline 301 slots, not 300 | KILLED | `consume_ok_inv` |
| E7 | constants.rs:196 | bounty 1,000,001 lamports | KILLED | `trig_ok_inv` (TrigBounty) |
| E8 | clear_trading_pause.rs:14 | clearer check inverted (`!=`) | KILLED | `clear_pause_ok_inv` |
| E9 | retry_epoch_vrf.rs:97 | public retry from `request + 600` (`>=`) | KILLED | `is_public_retry_open_eq` |
| E10 | helpers/vrf.rs:20 | absolute-age limit strict (`>`), terminal one slot late | KILLED | `terminal_vrf_reason_eq` |

Every kill lands in a handler inversion or helper equation, so the run theorems in
EpochTrace.lean, which are built on them, cannot be re-proved for the mutated code without
changing their statements.
## AMM batch 2 (targets 15, 19, 77-80)

Statement mutations (each next to an unchanged copy of the theorem and proof, which builds with
0 errors; scratch namespace `….Mut2`, deleted after the run):

| # | Change | Result | Why it must fail |
|---|---|---|---|
| S1 | `locked_false_forever` from any `Initialized` pool (drop INIT-ZERO) | KILLED | false: `init_keeps_stale_lock` (init on an account with locked = true succeeds and stays locked) |
| S2 | `add_chain_price` with bound n / (2 × faction reserve) | KILLED (linarith) | a single add can move the price by more than half a unit per faction reserve |
| S3 | `remove_proportional` claims exact proportion x·rb ≤ y·ra | KILLED | flooring each side separately can break exact proportion by up to one unit |
| S4 | `swap_atob_keeps_vaults` concludes shortfall 0 from shortfall Da, Db | KILLED | a swap does not repair an issuer shortfall (nothing syncs) |
| S6 | `split_swap_handler_atob` with strict `<` | KILLED (omega) | the two routes can tie |
| S7 | `init_vaults` without "the admin is not the pool PDA" | KILLED | if the signer could be the PDA, the seed "deposit" could come from the vault itself and move nothing |

Source mutations (`scripts/mutate.sh` on throwaway copies of the pinned `fff_amm` files):

| # | File | Bug | Result | Broke |
|---|---|---|---|---|
| B1 | swap_sol_pool.rs:340 | the swap leaves the pool locked (`locked = true` at the end) | KILLED | AmmHandlers.lean:374, :500 (both swap inversions; `locked_false_forever` rests on them) |
| B2 | add_liquidity_double_sided.rs:117 | quote computed on reserve_quote + 1 (charges above the pool price) | KILLED | Amm2Price.lean:35 (`compute_quote_ok`, the floor that target 77 rests on); run with only `FffProofs.Amm2Price` built, see note |
| B3 | swap_sol_pool.rs:238 | Token-2022 input leg A transfers the post-fee input instead of `amount_in` (pool books more than it receives) | KILLED | AmmHandlers.lean:374 (`swap_ok_inv_atob` pins the leg amount that target 15 uses) |
| B4 | remove_liquidity_double_sided.rs:168 | remove books only half of amount_a off reserve_a (reserve > vault after the payout) | KILLED | AmmHandlers.lean:1028, :1030, :1032 (`remove_ok_inv`) |
| B5 | initialize_pool.rs:39 | canonical-order check `<` replaced by `!=` (both orders of a pair allowed) | KILLED | AmmHandlers.lean:113, :114, :117 (`init_ok_inv`) |

Note: `mutate.sh` only counts a kill when the failing file matches `FffProofs/[A-Za-z]+\.lean`,
so a failure in a file whose name has a digit (all `Amm2*` files) is reported as INCONCLUSIVE.
B2 was reported that way; the error text is an unsolved goal in `compute_quote_ok`'s proof
(Amm2Price.lean:35), i.e. a proof failure, so it is recorded as KILLED. The script is shared
and was not changed in this batch (suggested fix: `[A-Za-z0-9]+`). B3-B5 first failed with a
missing aeneas package while the shared toolchain was broken (~22:18) and were re-run after it
was restored.
## Vote program (targets 94-99; VoteHandlers/VoteTrace/VoteTargets/VoteWitness)

Rust mutations with `scripts/mutate-vote.sh` (as `mutate.sh`, but re-extracts only fff_vote and
reuses the build cache; a vote-only edit cannot change the other models). Result: **8/8 killed.**

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| VM1 | finalize_week.rs:134 | Burn on a tie (`>` → `>=`) | KILLED | VoteHandlers.lean:134,136 (`finalize_ok_inv`) |
| VM2 | finalize_week.rs:100 | AlreadyFinalized guard removed | KILLED | VoteHandlers.lean:137 |
| VM3 | finalize_week.rs:154 | effective_week = target (not + 1) | KILLED | VoteHandlers.lean:134,136 |
| VM4 | cast_vote.rs:165 | Burn vote added to the LP counter | KILLED | VoteHandlers.lean:219 (`cast_ok_inv`) |
| VM5 | cast_vote.rs:121 | current-week check removed | KILLED | VoteHandlers.lean:206 |
| VM6 | cast_vote.rs:153 | zero-weight votes allowed | KILLED | VoteHandlers.lean:219,222 |
| VM7 | constants.rs:55 | genesis one day later (a Tuesday) | KILLED | VoteLemmas.lean:33-42 (`current_week_spec`) |
| VM8 | finalize_week.rs:155 | last_finalized_week = target − 1 | KILLED | VoteHandlers.lean:134,136 |

Statement mutations (does each theorem need what it says?). Model premises were replaced by
`True` (same arity), so a kill is a real dependency and not a broken pattern match:

| # | Change | Result | Broke |
|---|---|---|---|
| T1 | cast step without ONCE (no fresh-receipt premise) | **SURVIVED** | none. 94 and 96 do not need one-vote-per-week: tally = Σ receipts holds even with repeat receipts. ONCE stays in the model because Anchor enforces it; the theorems are simply stronger. |
| T2 | cast step's tally not tied to the stored tally (FRESH/SEEDS) | KILLED | `step_vinv`, `counters_grow` |
| T3 | finalize's HaulPolicy not tied to the stored one (SINGLE) | KILLED | `step_vinv`, `last_finalized_rises`, `skipped_never_finalized` |
| T4 | invariant without the ordering of finalised weeks | KILLED | `init_vinv`, `fin_step_vinv`, `fin_target_above`, `finalized_at_most_once` |
| T5 | Anchor's fresh tally with weight_burn 1 | KILLED | `init_vinv`, `read_of_link` |
| T6 | DESER without the absent case | KILLED | `read_of_link` |
| S1 | Burn also on a tie (`burn_iff` with ≤) | KILLED | `burn_iff`, `finalize_policy_from_receipts` |
| S2 | tie without the default flag | KILLED | `tie_is_lp_default`, `finalize_policy_from_receipts` |
| S3 | genesis a Tuesday | KILLED | `genesis_is_monday_midnight` |
| S4 | week boundary one second late | KILLED | `exactly_one_week` |
| S5 | finalize claimed only a further week later | KILLED | `finalize_after_week_end` |
| S6 | 98: total weight bounded by one stake | KILLED | `two_wallets_double_weight` |

## Tax batch (`scripts/mutate-tax.sh`)

**Transcription and statement mutations** (`mutate-tax.sh lean`, a throwaway copy of the proof
file, re-checked): **15/15 killed.**

| # | Where | Bug | Result | Broke |
|---|---|---|---|---|
| T1 | `gates` | pause gate off by one (`slot + 1 < pause_end`) | KILLED | `gates_ok_iff`, `gates_ok_imp`, `gates_err`, `pause_refuses_one_slot_early` |
| T2 | `gates` | manual-pause check dropped | KILLED | `gates_ok_iff`, `gates_ok_imp`, `gates_err`, `pause_refuses_one_slot_early` |
| T3 | `solBuy` | AMM asked for `amount_in`, not `amount_in − tax` | KILLED | `solBuy_conserves` |
| T4 | `solSell` | forwards gross, not net | KILLED | `solSell_conserves` |
| T5 | `split` (def only) | `deposit_rewards` before its transfer | KILLED | `split_ok` |
| T6 | `splSell` | forwards net + 1 | KILLED | `splSell_never_overforwards` |
| T7 | `solSell` | re-creates the intermediary with rent + 1 | KILLED | `solSell_conserves` |
| T8 | `split` | Carnage portion sent to the treasury | KILLED | `split_run` |
| T9 | `solBuyWsol` | tax taken from the user's native SOL, not WSOL | KILLED | `solBuyWsol_conserves`, `solBuyWsol_cycle` |
| T10 | `splBuy` | tax transfer of tax + 1 | KILLED | `splBuy_conserves` |
| T12 | `solSell` | slippage check (`net >= minimum_output`) dropped | KILLED | `solSell_ok`, `solSell_err` |
| S1 | statement | live rate set without 1400 | KILLED | `get_tax_bps_live`, `consume_rates_live` |
| S2 | statement | `get_tax_bps` CRIME buy/sell swapped | KILLED | `get_tax_bps_spec` |
| S3 | statement | classified token CRIME/FRAUD swapped | KILLED | `classify_ok_spec` |
| S4 | statement | after-tax ≥ 2 | KILLED | `live_after_tax_pos` |

**Live Rust mutations** (`mutate-tax.sh rust`, a throwaway copy of a pinned file, FffTax
re-extracted, TaxLive + TaxLanes rebuilt): **6/6 killed.** Line numbers are in the pinned copies
under `rust/fff_tax/src` (= live at `09fa2c6fc`). A first run of R3, R4 and R6 had line numbers
off by one; the script reported "did not apply" for all three, and the table shows the corrected runs.

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| R1 | epoch_state_reader.rs:126 | CRIME buy charged the CRIME sell rate | KILLED | TaxLive.lean:38 (`get_tax_bps_spec`) |
| R2 | epoch_state_reader.rs:128 | FRAUD buy charged the CRIME buy rate | KILLED | TaxLive.lean:38 |
| R3 | faction_pool_reader.rs:37 | mint A = FRAUD classified as CRIME | KILLED | TaxLive.lean:92 (`classify_ok_spec`) |
| R4 | faction_pool_reader.rs:48 | faction on side B reported as side A | KILLED | TaxLive.lean:92 |
| R5 | tax_math.rs:46 | tax divides by 1,000, not 10,000 | KILLED | TaxLive.lean:113, 116 (`calculate_tax_same`, `live_after_tax_pos`) |
| R6 | faction_pool_reader.rs:49 | a non-faction pool accepted as CRIME, side A | KILLED | TaxLive.lean:92, 97, 104, 109 |

Total for the Tax batch: **21/21 killed** (15 transcription/statement + 6 live Rust). Not
mutation-tested against Rust: the lane hand copies themselves (the handlers do not translate
with Aeneas yet), so a lane bug that is ALSO copied into the transcription would not be
caught; the transcriptions were matched line by line against `09fa2c6fc`.

## Epoch2 batch (targets 60 and 64; EpochFinish.lean, StakingLast.lean)
The Rust runs used throwaway copies of `scripts/mutate-epoch.sh` (with EpochFinish in the
module list) and a Staking-only variant of it (the Staking extraction line from extract.sh).
The shared scripts were not changed. Result: **7/7 killed.**

| # | Where | Bug | Result | Broke |
|---|---|---|---|---|
| X1 | fff_epoch_sm constants.rs:174 | `MAX_VRF_PENDING_SLOTS` 1,201 (terminal 1 slot late) | KILLED | EpochHelpers.lean:79, 81, 102 (`terminal_vrf_reason_eq`, below `term_succeeds`) |
| X2 | fff_staking unstake.rs:153 | unstake resets `last_update_epoch` to 0 | KILLED | StakingLast.lean:81 (`unstake_keeps_last`) |
| X3 | fff_staking update_cumulative.rs:78 | AlreadyUpdated fires one epoch early (`epoch > last + 1`) | KILLED | UpdateCumulative.lean (`handler_ok_inv` and others, below `finalise_cpi_succeeds`) |
| S1 | `term_succeeds` | slot premise start + 1,199 | KILLED | omega fails |
| S2 | `JStep.staking` | drop the keeps-`last_update_epoch` side condition (CPI-1) | KILLED | `jreach_parts`: `LastFin` no longer preserved |
| S3 | `pending_epoch_not_finalised` | drop "VRF pending" | KILLED | proof fails (false: after consume, last = current) |
| S4 | `expire_from_reach` | slot premise start + 1,499 | KILLED | `carnage_deadline_bound` premise fails |
Vault + hook, target 92 revision (2026-12-15, after independent review; same scratch method,
unmutated control builds with 0 errors):

| # | Change | Result |
|---|---|---|
| SM6 | `tstep_counterparty`: when `k` is the destination, claim the destination (not the source) is whitelisted | KILLED |
| SM7 | `tstep_counterparty` without the hypothesis `k ∉ w.adm.wl` | KILLED (2 errors) |

The target-92 witness is now `counterparty_not_vacuous`. `hooked_*_counterparty` were removed
because their conclusion was near-vacuous. T22V's wiring assumption about the opaque
`transfer_t22_checked` (gap V13) is now stated in batch-vaulthook.md.
## Layout batch (target 100)

**Statement / mirror mutations** (a throwaway copy of the proof file, `lake env lean`): **8/8 killed.**

| # | Where | Mutation | Result | Broke |
|---|---|---|---|---|
| M1 | LayoutMirrors `encEpochOwner` | owner EpochState with `crime_buy` / `crime_sell` swapped | KILLED | `epoch_tax_agrees` (and dependents) |
| M2 | LayoutMirrors `toEpochTax` | Tax mirror reads `vrf_pending` / `taxes_confirmed` crossed (by name) | KILLED (by heartbeat timeout in `rfl`, not a clean mismatch) | `epoch_tax_agrees` |
| M3 | LayoutMirrors `encArbOwner` | owner ArbConfig without its `bump` byte | KILLED | `arb_owner_len`, `arb_amm_agrees`, `arb_tax_agrees`, `arb_carnage_agrees` |
| M4 | LayoutPool `off_reserve_a` | reserve_a at 136..144 | KILLED | `off_reserve_a` |
| M5 | LayoutPool `off_initialized` | initialized at byte 156 (`locked`) | KILLED | `off_initialized` |
| M6 | LayoutVote `staked_balance_offset` | offset statement 9 + 32 | KILLED | `staked_balance_offset` |
| M7 | LayoutConsts `amm_fee_mirror` | `AMM_FEE_BPS` vs `MAX_LP_FEE_BPS` (500) | KILLED | `amm_fee_mirror` |
| M8 | LayoutConsts `treasury_bps_is_remainder` | remainder + 1 | KILLED | `treasury_bps_is_remainder` |

**Live Rust mutations** (`scripts/mutate-layout.sh`, a throwaway copy of a pinned Tax reader,
FffLayoutTax re-extracted, FffProofs.LayoutPool rebuilt): **5/5 killed.**

| # | File:line | Bug | Result | Broke |
|---|---|---|---|---|
| R1 | faction_pool_reader.rs:76 | `initialized` check reads byte 156 (`locked`) | KILLED | LayoutPool.lean:154 (`read_faction_pool_ok`), :200 (`read_faction_pool_uninit`) |
| R2 | faction_pool_reader.rs:81 | reserve_a read from 136..144 | KILLED | LayoutPool.lean:154 |
| R3 | faction_pool_reader.rs:13 | `POOL_ACCOUNT_LEN` 232 | KILLED | LayoutPool.lean:55 (`pool_account_len_matches`), :154 |
| R4 | pool_reader.rs:46 | mint_a read from 8..40 | KILLED | LayoutPool.lean:106 (`read_pool_mint_a_ok`) |
| R5 | pool_reader.rs:97 | reserve_a read from reserve_b's bytes | KILLED | LayoutPool.lean:126 (`read_pool_reserves_ok`) |

R3 leaves `read_faction_pool_uninit` standing, correctly: a reader that wants 232 bytes refuses
every 224-byte pool, so it still refuses the uninitialised one. Total for the layout batch:
**13/13 killed.**
