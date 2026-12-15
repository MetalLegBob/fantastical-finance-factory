# Lean proofs about the live programs

Machine-checked Lean 4 proofs about the seven live Fantastical Finance Factory programs.
The Rust they are about is copied **byte for byte** from the live program source (the same files
as `programs/` in this repository; `scripts/check-source.sh` checks every SHA-256 in `pins.toml`)
and translated to Lean by [Aeneas](https://github.com/AeneasVerif/aeneas) and
[Charon](https://github.com/AeneasVerif/charon). Theorems are proven against that translation.

- **Results:** [`docs/results.md`](docs/results.md): 87 targets, 85 proven and 2 refuted (both
  expected), 666 theorems, only Lean's three standard axioms. The remaining 13 targets of the list
  are only partly proven and are not published.
- **What was set out to prove:** [`docs/targets.md`](docs/targets.md).
- **What the proofs trust beyond the Rust:** [`docs/gap-report.md`](docs/gap-report.md) and each
  batch's `docs/batch-*.md` (named assumptions such as "Token-2022 `transfer_checked` moves exactly
  the amount asked" are stated there and in the theorems).

**Read the scope before quoting a result.** A Lean proof covers the model, for every input and
every sequence of instructions it describes. It does not cover Anchor's account constraints (not
modelled), the deployed bytes (that is the verified build, see the top-level README), what the
upgrade or admin authorities may do, or the off-chain keeper. Where Aeneas cannot translate a file
yet, the proof is on a line-by-line hand copy and is marked ✍️. `DEC-###` references point at the
project's internal decision log, which is not public.

## Layout
| Path | What |
|---|---|
| `pins.toml` | the live source commit, the SHA-256 of every copied file, and every tool version |
| `rust/fff_*/` | byte-identical copies of the live program files, one crate per model: `fff_pure` (AMM + tax helpers), `fff_staking`, `fff_amm`, `fff_epoch` (tax derivation + Carnage decision), `fff_epoch_sm` (the epoch state machine), `fff_carnage`, `fff_tax`, `fff_vault`, `fff_hook`, `fff_vote`. Never edited |
| `rust/stand-ins*/` | minimal stand-ins for `anchor_lang` and friends, so Aeneas can translate the live files unchanged |
| `lean/Fff<Model>/` | the Aeneas-generated Lean model of each crate (`Types`, `Funs`) + the hand-written fills for what Aeneas leaves opaque (`FunsExternal`); `FffLayoutTax` / `FffLayoutAmm` check byte layouts |
| `lean/FffProofs/` | theorems and proofs (81 files) |
| `docs/` | `results.md`, `targets.md`, `gap-report.md`, per-batch notes, mutation-test log |
| `scripts/` | `setup-toolchain.sh`, `check-source.sh`, `extract.sh`, `check-gaps.sh`, `verify.sh`, `mutate*.sh` |

## Rebuild from scratch (macOS arm64)
```sh
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"; source "$HOME/.cargo/env"
brew install elan-init
./scripts/setup-toolchain.sh     # Aeneas + Charon release, SHA-256 checked; pinned Rust nightly
./scripts/extract.sh             # Rust -> Lean; regenerates lean/FffPure/{Types,Funs}.lean
./scripts/check-gaps.sh          # every Aeneas axiom has a fill
(cd lean && lake exe cache get)  # prebuilt Mathlib (~7 GB in lean/.lake)
./scripts/verify.sh              # hashes + gaps + build + axiom audit; prints OK or FAIL
```

## Theorem index for the first targets (2026-12-14)
The full per-target results are in [`docs/results.md`](docs/results.md); this older index gives theorem names for the first targets proven.
All rest only on Lean's three standard axioms (`./scripts/verify.sh`). Most are helper-level (about
the pure functions; how handlers use the results is stated in each docstring). The
`update_cumulative`, `claim`, `stake`, `unstake`, `deposit_rewards` and `initialize_stake_pool` rows are **handler-level**: the whole live
instruction body, machine-translated (Anchor's account constraints run before it and are not
modelled; the token CPI helper is opaque, so token balances are covered only through the
hand-written Token-2022 spec T22 in `TokenVault.lean`, see `docs/gap-report.md` S22 and Target 7).

| Target | Theorem | Statement |
|---|---|---|
| 10, 26 | `split_distribution_sums` | every u64 tax splits (never `None`) and s + c + t = tax |
| 25 | `split_bounds` | tax ≥ 4: 5% ≤ treasury < 5% + 2; staking ≤ 71%; Carnage ≤ 24%; staking > 0 whenever tax > 0 |
| 27 | `split_rounding_many` | over n ≥ 1 swaps: treasury gains < 2n, staking and Carnage each lose < n, against exact 71/24/5 |
| 22 | `tax_le_amount` | bps ≤ 10000: tax = floor(amount × bps / 10000) ≤ amount, never `None` |
| 23 | `after_tax_pos` | bps < 10000 and amount ≥ 1 ⇒ amount − tax ≥ 1 |
| 16 | `swap_k_never_decreases`, `verify_k_invariant_passes` | k never falls; out ≤ reserve_out; the on-chain k check always passes |
| 17 | `Amm.reserves_pos_forever` (any run); helpers: `output_lt_reserve`, `init_reserves_pos`, `swap_keeps_pos`, `add_keeps_pos`, `remove_leaves_dust_floor` | **live handlers, any sequence of instructions** (`AmmReserves.lean`): after a successful `initialize_pool`, every pool state reached by any sequence of successful `swap_sol_pool` (either direction), `add_liquidity` and `remove_liquidity` has reserve_a > 0 and reserve_b > 0. Init needs both seeds > 0; a swap's out < reserve_out; add only grows reserves; remove leaves ≥ 1000 on each side. These four handlers are the only writers of `PoolState`. Witness: `amm_run_not_vacuous` (init → remove → add → swap, all succeed) |
| 18 | `round_trip_no_profit` | swap in, swap all of it straight back (same pool, same fee): get back ≤ what you put in |
| 18 + tax | `round_trip_with_tax_no_profit` | buy (tax on SOL in) then sell everything straight back (tax on SOL out), any rates ≤ 100%: net back + both taxes ≤ SOL paid |
| 19 | `split_swap_no_better` | swapping a then b never yields more than swapping a + b at once |
| 74 | `fee_rounds_for_pool` | fee kept ≥ amount × fee_bps / 10000 (rounding favours the pool) |
| 75 | `output_monotone`, `average_price_no_better` | more in ⇒ at least as much out; a bigger trade's average price is never a whole unit better |
| 76 | `swap_total`; handler: `Amm.swap_overflow_refused`, `swap_atob_reserve_in`, `swap_btoa_reserve_in`, `checked_add_none_iff` | helper: fee ≤ 10000: effective input always computed; output is `None` exactly when reserve_in + effective input = 0; no u128 overflow. **Live `swap_sol_pool`**: if reserve_in + amount_in > u64::MAX the handler never returns Ok (it refuses with Overflow, so nothing is written); on Ok, the new reserve_in = old + amount_in exactly (and ≤ u64::MAX). `checked_add` is `None` exactly when the sum passes u64::MAX |
| AMM handlers | `Amm.init_ok_inv`, `swap_ok_inv_atob`, `swap_ok_inv_btoa`, `add_ok_inv`, `remove_ok_inv`, `compute_remove_ok` | **live handlers** (`AmmHandlers.lean`): whenever `initialize_pool`, `swap_sol_pool`, `add_liquidity` or `remove_liquidity` returns Ok, the new pool record is exactly the one stated (reserves from the live maths, every other field kept, `locked` back to false), every check it passed is named, and each token CPI is pinned: program (SPL or Token-2022 by key), from/to accounts, mint, authority, amount, decimals and signer seeds (none for user legs; `["pool", mint_a, mint_b, bump]` for pool legs). Transfers and `validate_amount_preserving_mint` are opaque (gaps A31-A33). Witnesses in `AmmWitness.lean` show each Ok case is reachable |
| 8 | `Staking.update_rewards_never_bricks` (any run); helper: `update_rewards_never_overflows` | **live handlers, any sequence of instructions** (`NoBrick.lean`): from a fresh pool, in every reachable state and for every position, the live `update_rewards` succeeds and credits exactly floor(balance × growth / 10^18), so reward arithmetic can never lock a position out of claim, stake or unstake. New invariant `PosBound`: balance × (accumulator − checkpoint) ≤ total_distributed × 10^18 for every position; total_distributed is a checked u64, so the product stays < u128::MAX, and solvency bounds the add by the escrow's lamports (a u64). Re-shared forfeits count again in total_distributed each time round, but that counter is a checked u64 add in `update_cumulative`, which refuses (cleanly) rather than overflow, so the loop is bounded too. Premise: escrow lamports ≤ u64::MAX |
| 5 | `Staking.lifetime_credit_le_share` (any run); helpers: `update_rewards_no_double_pay`, `sstep_lifts` | **live handlers, any sequence of instructions** (`Lifetime.lean`): with ghost counters (credited = everything `update_rewards` ever credited to a position, i.e. claimed + forfeited + still held; share = Σ over every successful `update_cumulative` of balance × pending / total_staked, exact in ℚ), every position's lifetime credit ≤ its pro-rata share of the rewards finalised while it held a balance, across stakes, unstakes and claims. `sstep_lifts`: every real step has a ghost step, so this covers every real run. Also: once the checkpoint equals the accumulator, another update credits nothing |
| 5(b) live | `Staking.chain_growth`, `live_credit_le_pro_rata` | **live handler + live update_rewards**: over any chain of successful update_cumulative runs the accumulator grows by exactly Σ floor(pending × 10^18 / total); a user at constant balance is credited ≤ their exact pro-rata share of that chain |
| 5 (part) | `Staking.credit_le_pro_rata` | a credit is ≤ the exact pro-rata share Σ balance × pending_e / total_e (formula-level per-epoch increment) |
| 3 (maths) | `Staking.epoch_payout_le_deposit` | balances summing to ≤ total_staked ⇒ one epoch's credits sum to ≤ pending (formula-level) |
| 3 | `Staking.finalise_never_overpays` | **live handler**: after any successful `update_cumulative`, positions whose balances sum to ≤ total_staked are credited in total ≤ the pending_rewards it cleared |
| 9 | `Staking.update_cumulative_succeeds`, `acc_add_fits_of_bound`, `run_consequences`, `accumulator_never_decreases` | **live handler, any sequence of instructions**: every successful run leaves the accumulator ≥ before; and in every reachable state the next `update_cumulative` for a new epoch succeeds unless total_distributed + pending would pass u64::MAX (≈18.4 bn SOL). The accumulator add itself never fails first (invariant: accumulator ≤ total_distributed × 10^12). So the binding limit is the lifetime total_distributed counter (forfeits counted again each time they are re-shared), not the accumulator |
| — | `Staking.handler_rejects_stale_epoch`, `handler_skip`, `handler_distribute`, `handler_ok_inv` | **live handler**: stale epoch refused; nothing pending or nothing staked ⇒ pending := 0, epoch recorded, accumulator unchanged; otherwise the exact update; and these are the only two ways it can succeed |
| 1 | `Staking.sinv_forever`, `init_live_sinv`, `run_consequences`; steps: `claim_preserves`, `stake_preserves`, `unstake_preserves`, `update_cumulative_preserves`, `deposit_live_preserves`, `claim_always_funded` | **live handlers, any sequence of instructions** (`Trace.lean`): with Owed = pending + Σ exact claims (rewards_earned + balance × (accumulator − checkpoint) / 10^18, in ℚ), the invariant "checkpoints ≤ accumulator, total_staked = 1 MOTION dead stake + Σ balances, rent minimum + Owed ≤ escrow, accumulator ≤ total_distributed × 10^12" holds right after the live `initialize_stake_pool` and after any sequence of live claim, stake, unstake, update_cumulative and deposit_rewards runs and outside steps. So escrow always covers every claim. The Tax side (it sends `amount` to escrow before calling `deposit_rewards(amount)`) is matched to `split.rs` by reading: its machine translation is blocked by an Aeneas limitation (`docs/gap-report.md`). Assumptions in the headers of `Solvency.lean` and `Trace.lean` |
| 4 | `Staking.claim_ok_inv`, `claim_conserves_lamports`, `claim_keeps_rent_minimum`, `claim_pays_exactly_earned`, `escrow_untouched_by_deposit_and_init`, `escrow_falls_only_in_claim` | **live handlers**: a successful claim moves lamports escrow → claimant and creates none; never leaves escrow below the rent-exempt minimum the runtime reports; pays exactly the up-to-date rewards_earned (old earned + floor(balance × growth / 10^18)), more than 0, and zeroes it. Only claim debits escrow: `deposit_rewards` and `initialize_stake_pool` leave the escrow account unchanged; `stake`, `unstake` and `update_cumulative` have no escrow account (their translated account structs have no such field); over any run the escrow falls only in claim steps. Rests on the escrow being owned by the staking program (Anchor `init`, checked on mainnet) |
| 6 | `Staking.unstake_ok_inv`, `unstake_forfeits_exactly` | **live handler**: a successful unstake adds the position's up-to-date rewards_earned to pending_rewards exactly and zeroes it (pending + earned unchanged); it moves no lamports (no escrow account; the user's account is untouched) |
| 7 | `Staking.Token.vault_covers_total_staked`, `stake_keeps_vault`, `unstake_keeps_vault`; books: `unstake_keeps_total_staked_books`, `stake_keeps_total_staked_books`, `unstake_ok_inv`, `stake_ok_inv` | **live handlers + Token-2022 spec (assumption T22)**: the inversions pin every CPI argument (vault → user signed by the pool PDA with its seeds on unstake, user → vault signed by the user on stake) and the amount to the change in total_staked. With a token ledger moved as Token-2022 `transfer_checked` specifies, the vault stays owned by the pool PDA with no delegate and holds ≥ total_staked after any sequence of stake/unstake/claim/update_cumulative/outside steps. Assumptions T22 and EXT and the on-chain checks behind them: `docs/gap-report.md` |
| 5 (support) | `Staking.stake_checkpoints_position` | **live handler**: after a successful stake the position's checkpoint equals the accumulator, so new stake earns nothing for epochs already finalised |
| — | `Staking.stake_ok_inv` | **live handler**: the only way stake succeeds (amount > 0, new-user init only when owner is the all-zero key, update_rewards first, both checked adds, CPI Ok) |
| 31 | `Epoch.derive_taxes_spec`, `Epoch.one_low_one_high` | every VRF output, either prior cheap side: never fails; exact rates (LOW = 100·(b%4+1), HIGH = 1000 + 100·(b%4+1)); each token one LOW + one HIGH; cheap token LOW buy / HIGH sell |
| 33 | `Epoch.tax_sums` | same token 1200-1800 bps; cross-token cheap route 200-800; expensive route 2200-2800 |
| 53 | `Epoch.carnage_action_spec`, `carnage_target_spec`, `carnage_trigger_spec`, `lock_lt_deadline` | action None ⇔ no holdings; Sell ⇔ byte 6 < 5; target CRIME ⇔ byte 7 < 128 (takes no holdings input); trigger ⇔ byte 5 < 11; lock 50 < deadline 300 |
| sanity | `swap_example` | concrete swap (1000/1000, 100 in, 1% fee → 90 out) — the k theorem is not vacuous |

## Mutation testing
`./scripts/mutate.sh <file> '<sed>'` breaks a throwaway copy of the Rust, re-extracts, and reports
which proofs fail (KILLED), or SURVIVED / INCONCLUSIVE. Killed so far: staking 71→77%, AMM
denominator without `+ effective_input`, tax divisor 10000→1000, fee added instead of subtracted,
output rounded up instead of down, staking checkpoint not moved (double pay), PRECISION 10^18→10^17, CRIME-cheap branch with FRAUD rates swapped, Carnage sell threshold 5→6, and on the live `update_cumulative` handler: double-update guard `>`→`>=`, pending not cleared, PRECISION+1, divide by total/2, accumulator add→sub, total_distributed +1, epoch recorded as epoch−1; on the live `claim` handler: no rent reserve, pay double, earned not
cleared, rent check off by one, escrow not debited, `update_rewards` removed, owner check made
vacuous (7/7); on the live `unstake` and `stake` handlers: see `docs/mutations-2026-12-14.md`; on the live AMM
handlers: dust floor removed, zero seed allowed, swap drains reserve_out, reserve_in grows by the fee
only, add subtracts instead of adds (5/5).
