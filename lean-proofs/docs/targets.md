# Top 100 things to prove in Lean about the live on-chain protocol

> Drafted on 2026-12-14, before any proof was attempted; the ranking is a judgement call. Results: [`results.md`](results.md). The 13 targets whose proofs are not finished (2, 14, 41, 43, 48, 51, 52, 57, 61, 68, 81, 82, 83) are left out of this list.
> Source read: the live program source, the same files as `programs/` in this repository (the commit and every file hash are in `../pins.toml`).
> "Canon" means the project's internal protocol spec and `DEC-###` its internal decision log; neither is public. Paths like `epoch/constants.rs` are relative to `programs/<program>/src/`.

## How to read this

**What a Lean proof gives us.** A theorem about a *model* of the programs, true for every input and every sequence of instructions, not just the ones a test tried. It rests on three kinds of assumption, which each proof must list:

1. **Model = code.** The Lean definitions match the Rust. The pure helpers (`amm/helpers/math.rs`, `tax/helpers/tax_math.rs`, `epoch/helpers/tax_derivation.rs`, `carnage.rs`, `vrf.rs`) have no Anchor types, so they are the easiest to mirror or machine-translate.
2. **Runtime axioms.** Solana forbids re-entry, Token-2022 moves exactly the amount asked on a mint with no transfer fee, PDAs and sha256 do not collide.
3. **Chain facts.** Starting balances and who holds each authority. Lean cannot prove these; a chain read supplies them.

**Type column.**

| Code | Meaning |
|---|---|
| A | Arithmetic on one pure function (integers, floors, overflow) |
| I | Invariant over every sequence of instructions (proof by induction) |
| X | Property that spans two programs |
| E | Economic or game-theory statement (real numbers) |
| P | Exact probability |
| L | Liveness: the system can always get unstuck |
| **R** | "Prove or refute": Claude expects a counterexample or a known gap to surface |

**Order.** Rank 1 is most important. The order weighs funds at risk first, then how much a proof adds beyond today's tests, then how tractable it is.

## A. Money cannot leak (1-21)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 1 | **Staking is always solvent.** Escrow lamports above rent ≥ `pending_rewards` + the sum over every position of what it could claim. | `staking/helpers/math.rs:43-81`, `update_cumulative.rs:78-108`, `claim.rs:93-160`, `unstake.rs:153-176` | I | The program keeps no "total owed" field (canon 02, open question 3). Today solvency is an argument in prose. Needs #3. |
| 3 | Finalising an epoch never credits stakers more than was deposited: Σ floor(balance × floor(pending × 1e18 / total) / 1e18) ≤ pending. | `update_cumulative.rs:85-95`, `math.rs:66-70` | A | The dead stake's share and flooring dust stay in escrow. |
| 4 | A claim pays exactly `rewards_earned`, never takes escrow below its rent minimum, and is the only instruction that debits escrow. | `claim.rs:104-160` | I | |
| 5 | No position is ever paid twice for the same epoch, and its lifetime payout ≤ its pro-rata share of deposits made while it was staked. | `math.rs:43-81` | I | The checkpoint pattern. |
| 6 | Unstaking forfeits exactly `rewards_earned` back to `pending_rewards`; no lamport is created or lost. | `unstake.rs:153-165` | I | `total_distributed` double-counts forfeits; that is analytics, not a balance. |
| 7 | **Principal is always backed.** `stake_vault` balance ≥ `total_staked` = 1 MOTION dead stake + Σ staked balances, so every staker can always withdraw principal (after the cooldown). | `stake.rs:115-142`, `unstake.rs:168-206`, `initialize_stake_pool.rs:149-162` | I | Proven: only the safety half (vault ≥ `total_staked`). Not proven: that `unstake` returns Ok, so "can always withdraw" is not shown; the model has one clock, so cooldowns are out of scope. |
| 8 | **A position can never be bricked by overflow.** `balance × reward_delta ≤ (lamports finalised while staked) × 1e18 < 2^128` for any amount of SOL that exists. | `math.rs:55-71` | A, I | The code comment ("approaches u128::MAX at century scale… user retries next epoch") is wrong on both counts; canon 02 says an overflow would lock the position for good. Claude's hand bound: it needs ≥ 3.4e20 lamports finalised, about 500× all SOL. Forfeited SOL is re-shared and so counts each time round; the proof must bound that loop too. |
| 9 | The reward accumulator only grows and its add cannot overflow while `total_staked ≥ 1 MOTION` (the dead stake). | `update_cumulative.rs:85-95` | I | An overflow here would halt every epoch transition. |
| 10 | Tax split conserves: staking + carnage + treasury = tax, for every `u64`, including the under-4-lamport case. | `tax/helpers/tax_math.rs:78-106` | A | Kani and proptest cover this today; Lean makes it unbounded. |
| 11 | Buy lane conserves: tax + amount swapped = `amount_in`, and the user is debited exactly `amount_in`, never more. | `swap_sol_buy.rs:136-168`, `swap_sol_buy_wsol.rs`, `swap_spl_buy.rs:87-126` | I | |
| 12 | Sell lane conserves: net + tax = gross; the user gets exactly net; the WSOL intermediary ends empty; `swap_authority` ends with the lamports it started with. | `swap_sol_sell.rs:295-453` | I | The close → unwrap → split → re-create cycle is the most intricate value path in Tax. |
| 13 | `swap_spl_sell` never forwards more than the gross it received in that same instruction, so one swap can never drain other swaps' swept tax. | `swap_spl_sell.rs:189-221` | I | |
| 15 | **Pools are always backed.** After every AMM instruction, each vault's balance ≥ its stored reserve. | `swap_sol_pool.rs:169-333`, `add_liquidity_double_sided.rs:248-360`, `remove_liquidity_double_sided.rs:168-241` | I | Assumes amount-preserving mints (checked by `mint_policy.rs`) and no issuer action (DEC-240). |
| 16 | **`k` never falls in a swap**, for every input, by algebra. So the on-chain `KInvariantViolation` check can never fire. | `amm/helpers/math.rs:36-101` | A | |
| 17 | A swap's output is strictly less than the output reserve, and both reserves stay above zero forever. No pool can be emptied by swapping. | `math.rs:58-76`, `remove_liquidity_double_sided.rs:90-91` | I | |
| 18 | Swapping in and straight back out never returns more than was put in, for any sizes, any fee 0-500 bps, with rounding. | `math.rs` | A | No free money from rounding. |
| 19 | Splitting one swap into several never yields more output than doing it in one. | `math.rs` | A | Rules out fee-splitting and rounding games. |
| 20 | **The vault never creates value.** `ZIG + ZAG + 100 × MOTION` held by the vault never decreases under `convert` / `convert_v2` (it rises by `amount mod 100`). | `conversion-vault/instructions/convert.rs:86-110`, `:144-171` | I | `extract_profit` is dead (canon 04 invariant 12). |
| 21 | **MOTION stays redeemable, and ZIG/ZAG stay convertible, forever.** (a) vault ZIG + ZAG ≥ 100 × circulating MOTION; (b) 100 × vault MOTION ≥ circulating ZIG + ZAG. Both are preserved by every conversion, stake and burn. | `convert.rs`; supply facts canon 01 item 37 | I | Base case needs a fresh chain read. From canon's reads (2026-10-26 / 11-07), roughly: (a) 1,634M ≥ 1,584M, (b) 415M ≥ 298M. (a) is in aggregate: the vault could still run short of one of ZIG or ZAG. |

## B. Tax arithmetic (22-30)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 22 | `tax = floor(amount × bps / 10_000) ≤ amount`, with no overflow for any `u64` and any bps ≤ 10,000. | `tax_math.rs:34-51` | A | |
| 23 | With bps < 10,000, the amount left after tax is ≥ 1 whenever the input is ≥ 1. So `InsufficientInput` (buy) and `InsufficientOutput` (sell) cannot fire at live rates. | `swap_sol_buy.rs:140-146`, `swap_sol_sell.rs:316-317` | A | |
| 24 | **Sell floor is sound:** gross ≥ `ceil(min × 10_000 / (10_000 − bps))` implies net ≥ `min`. Then test whether it is *tight*. | `swap_sol_sell.rs:201-222`, `swap_spl_sell.rs:99-117` | A, **R** | Claude's hand check: sound, but it can reject a sell that would have met the user's minimum by 1 raw unit (bps 1000, min 9, gross 9). Harmless; confirm. |
| 25 | For tax ≥ 4: 5% ≤ treasury < 5% + 2 lamports; staking ≤ 71%; Carnage ≤ 24%; and staking > 0 whenever tax > 0. | `tax_math.rs:86-105` | A | The last part means the `deposit_rewards` "amount > 0" check never reverts a swap. |
| 26 | The split helper never returns `None` for any `u64`. | `tax_math.rs:78-106` | A | No swap can be bricked by a tax amount. |
| 27 | Over any `n` swaps, rounding moves at most `2n` lamports toward the treasury and takes less than `n` from staking and from Carnage. | `tax_math.rs` | A | Treasury share is not monotone in the tax (4 → 2, 5 → 1). |
| 28 | Every taxed swap is charged a rate in {100, 200, 300, 400, 1100, 1200, 1300, 1400} bps, chosen by the pool's token and the direction. | `epoch_state_reader.rs:124-131` + #32 | I | |
| 29 | Paying more never gets you less: buy output is non-decreasing in `amount_in`, and sell net is non-decreasing in `amount_in`, through both floors. | `tax_math.rs`, `amm/helpers/math.rs` | A | |
| 30 | Exact total cost of a taxed buy and of a taxed sell, as a closed formula with a rounding error of at most a few raw units. | Tax lanes + AMM math | A | The formula the website and the Jupiter adapter should both match. |

## C. The tax regime (31-38)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 31 | For every VRF output and either prior cheap side, each token gets exactly one LOW and one HIGH rate; the cheap token is LOW buy / HIGH sell. | `tax_derivation.rs:84-128` | A | Finite; fully decidable. |
| 32 | In every reachable EpochState (genesis, after consume, after terminal fallback) the four stored rates satisfy #31, so Carnage's friction input is always in [1400, 2000] bps. | `initialize_epoch_state.rs:52-60`, `consume_randomness.rs:226-252`, `terminal_vrf_fallback.rs:82-108` | I | The precondition the NS-1 compile-time proof silently relies on. |
| 33 | Tax sums: same token (buy + sell) ∈ [1200, 1800]; cross-token cheap route ∈ [200, 800]; cross-token expensive route ∈ [2200, 2800]. | `tax_derivation.rs` | A | |
| 34 | Exact odds with uniform VRF bytes: flip 3/4; each rate step 1/4 with no modulo bias; Carnage 11/256; sell 5/256; target 1/2; all independent. | `tax_derivation.rs`, `carnage.rs:25-64` | P | |
| 35 | Long run: each token is cheap half the time; expected buy tax = expected sell tax = 7.5%. | Markov chain on #34 | P | |
| 36 | Expected tax for "buy cheap, sell next epoch" (the flip-straddle), and for waiting `k` epochs. | #34 | P | Claude's hand value for one epoch: 7.5%, against the 12-18% same-epoch figure. Canon 01 item 21 notes the straddle. |
| 37 | The compounded round-trip figures in canon 01 items 21-22: 13.6-19.1% (same token), 3.9-9.7% and 22.4-27.5% (cross-token). | canon 01; DEC-362 | A | Exact rationals instead of rounded prose. |
| 38 | The four rate fields are written only by `initialize_epoch_state` and `consume_randomness`. | Epoch program | I | Frame property. |

## D. Carnage and the NS-1 cap (39-57)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 39 | **The sandwich law.** In a constant-product pool with round-trip cost `f`, the exact break-even victim size is `D* = R(√(1+f) − 1)`. | `epoch/constants.rs:280-340` (comment) | E | Today this is a derivation in a code comment and an internal doc. |
| 40 | **The cap is below break-even for every `f` in [1400, 2000] bps**: the integer inequality in the `const _` assert is equivalent to `cap < D*`, and is monotone in `f`. | `constants.rs:393-434` | A, E | rustc checks only the `f = 2000` endpoint and trusts the monotonicity argument. |
| 42 | The accepted live-read residual (SOS-H067 component B): the exact maximum an attacker gains when the cap is computed from reserves they have just inflated. | `constants.rs:341-381`, `carnage_execution.rs:264-279` | E | Verifies or corrects the documented 0.107-0.207% of spend. |
| 44 | The 50-slot Carnage lock is covered by the pause **only if** `pause_slots ≥ 50`. | `arb_config.rs:69-84`, `constants.rs:259` | **R** | The validator allows 0-300, so a counter-state exists. Known: canon 05 and DEC-429 ("stays at 50 or more"). |
| 45 | Cap arithmetic: `cap = floor(R × f × 25 / 540_000) < R`; no overflow for any `u64` reserve and `u16` taxes; monotone in `R` and `f`; `R = 0` gives 0. | `carnage_execution.rs:490-506` | A | |
| 46 | One Carnage can never buy more than about 8.5% of a pool's tokens or move its price by more than about 19.4%. | #45 + AMM math | A | Exact bounds to be derived. |
| 47 | Spend accounting: `total_buy ≤ cap`, and the amount wrapped ≤ SOL available above rent. | `carnage_execution.rs:283-299` | A | |
| 49 | **The slippage floor is implied by the AMM maths.** With the same-instruction reserve read and an LP fee ≤ 500 bps, `bought ≥ 85% of expected` always holds above a few lamports. | `carnage_execution.rs:349-365` | **R** | If true, the floor can only ever fire on dust; the cap and the pause are the real defences. Formalises canon 05 invariant 17. |
| 50 | Exactly which buy amounts make a Carnage buy revert (zero effective input, zero output, the floor on dust), and that outside that set it succeeds. Inside it, `expire_carnage` clears the state after the deadline. | AMM `swap_sol_pool.rs:138-151`; `expire_carnage.rs` | L, **R** | Claude's reading, untested: a vault holding only a few spendable lamports makes the buy revert until expiry. A bounded delay, not a stuck state. |
| 53 | The Carnage decision is total: action is None exactly when nothing is held; the target ignores holdings; lock < deadline. | `carnage.rs:25-64` | A | |
| 54 | **"Burns ARE depth"** (DEC-040, DEC-044): a Carnage buy followed by burning what it bought strictly raises the pool's SOL reserve and price and never lowers `k`. | AMM math + burn | E | The owner's thesis as a theorem. |
| 55 | Sell branch: sale proceeds are stranded in `carnage_wsol` exactly when they exceed the cap, by exactly `sale − cap`; otherwise the account nets to zero. | `carnage_execution.rs:283-322` | A | The "latent WSOL edge", canon 01 open question 1. |
| 56 | Carnage timing: mean gap 256/11 ≈ 23.3 epochs; P(drought ≥ k) = (245/256)^k; a bound for the longest drought over the protocol's lifetime. | #34 | P | The owner's "is this just randomness?" question, exactly. |

## E. The epoch state machine (58-73)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 58 | Each trigger raises `current_epoch` by exactly 1; it never falls; consecutive triggers are at least `epoch_length_slots` apart. | `trigger_epoch_transition.rs:116-128`, `:260-266` | I | |
| 59 | Phases exclude each other: a pending VRF means taxes unconfirmed and no Carnage pending; a pending Carnage means no VRF pending. | Epoch program | I | |
| 60 | **The protocol can never get permanently stuck.** From every reachable state, permissionless instructions alone return it to idle within about 1,500 slots of the trigger. | `terminal_vrf_fallback.rs`, `expire_carnage.rs`, `helpers/vrf.rs:13-30` | L | Assumes only that someone sends the transactions. Exact bound to be derived. |
| 62 | A VRF generation makes at most 3 requests, and every admitted request gets a full 300-slot reveal window before the 1,200-slot limit. | `retry_epoch_vrf.rs:93-109`, `:160-174` | A | |
| 63 | The retry windows canon 05 derived by hand: wallets S+301..S+899; public S+601..S+899; the public can never make the 3rd request. | same | A | |
| 64 | At every slot, consume and terminal fallback are mutually exclusive, and staking is finalised exactly once per epoch number. So consume can never be blocked by `AlreadyUpdated`. | `consume_randomness.rs:136-148`, `staking/update_cumulative.rs:78` | X | |
| 65 | Consume accepts only the request bound to `(current_epoch, vrf_attempts)`, and seeds never repeat. | `helpers/vrf.rs:57-71`, `consume_randomness.rs:151-187` | I | Assumes sha256 collision resistance. |
| 66 | **Grinding bound.** A party who can choose between consuming a fulfilled result and re-rolling gets at most best-of-3: for example P(Carnage) ≤ 1 − (245/256)³ ≈ 12.3%, against 4.3%. | `retry_epoch_vrf.rs` (no "already fulfilled" check) | P | The gap is known (canon 05 open question 2; fix ruled in DEC-429). It needs nobody else to consume for 300 slots. This sizes the worst case. |
| 67 | Consume never shortens a pause, and the taxed lanes reject exactly when `trading_paused` or `slot < pause_end_slot`. | `consume_randomness.rs:99-105`; Tax lanes | I | |
| 69 | ArbConfig always satisfies its bounds, has no zero role and keeps roles distinct (except `wallet_a == wallet_b`), in every reachable state. | `arb_config.rs:69-135`, `update_arb_config.rs:46-95` | I | |
| 70 | The ArbConfig authority changes only when the pending key accepts, can never become zero, and a pending transfer can always be cancelled. | `update_arb_config.rs:79-114`, `accept_arb_config_authority.rs` | I | No lock-out. |
| 71 | The tripwire key can set the pause but no sequence of its actions can clear it; the keeper wallets alone can never pause. | `set_trading_pause.rs`, `clear_trading_pause.rs` | I | DEC-135. |
| 72 | The trigger bounty is exactly 1,000,000 lamports, at most once per epoch, only when the vault keeps its rent. Worst-case drain rate follows. | `trigger_epoch_transition.rs:295-320` | A | |
| 73 | Terminal fallback keeps the previous rates, schedules no Carnage and preserves #32. | `terminal_vrf_fallback.rs:52-108` | I | |

## F. More AMM (74-83)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 74 | The LP fee always rounds in the pool's favour: fee taken ≥ `amount × fee_bps / 10_000`. | `math.rs:36-40` | A | |
| 75 | Output is non-decreasing in input, and a larger trade never gets a better average price (to within 1 raw unit). | `math.rs:58-76` | A | |
| 76 | The swap maths is total: the exact set of inputs that return `None` (only `reserve + amount` overflowing `u64`); the `u128` products never overflow. | `math.rs` | A | Kani covers part (`.bok/results/amm-kani-inv_amm_007_*`). |
| 77 | Adding liquidity moves the price by less than one raw unit of quote, and repeated adds cannot walk the price further than that each. | `add_liquidity_double_sided.rs:108-130` | A | |
| 78 | An add never lowers `k`; a remove takes both sides in proportion to within one raw unit; no sequence of removes can empty a pool. | `add_…:248-261`, `remove_…:62-94` | I | |
| 79 | A remove moves exactly `floor(reserve × share / 10_000)` per side, is two-sided, and leaves ≥ 1,000 raw units each. | `remove_liquidity_double_sided.rs:62-94` | A | DEC-097. |
| 80 | `locked` is false at every instruction boundary. | AMM instructions | I | |

## G. The vault and MOTION economics (84-89)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 84 | MOTION → ZIG → MOTION returns exactly the starting amount; ZIG → MOTION → ZIG loses exactly `amount mod 100`. | `convert.rs:97-106` | A | Why the relay is lossless. |
| 85 | A conversion is rejected exactly when: zero amount, same mint, wrong pair, output of zero, or `amount × 100` overflows. | `convert.rs:86-110` | A | |
| 86 | `convert_v2` never spends more than the signer's own balance in any of its three modes. | `convert_v2.rs:14-72` | A | |
| 87 | **The MOTION price band** (canon 01 item 36a): the cost-to-make and redeem-value formulas, and the exact condition under which the public cycle SOL → X → MOTION → Y → SOL is profitable. | canon 01 item 36a; DEC-494 | E | Claude's derivation in canon, hand-checked only. |
| 88 | **The taxed dead band.** The public cross-token arb needs a ZIG/ZAG price gap above the friction of #33 (about 3.9% on the cheap route), with a closed-form best size. | Tax lanes + vault + AMM | E | The thesis: inside the band only the tax-free protocol lane can trade. |
| 89 | A user swap smaller than about 7.6% of a pool's depth can never be profitably sandwiched through the taxed lanes within one epoch. | #33 | E | Claude's hand figure; the proof fixes the exact threshold. A user-facing claim. |

## H. The transfer hook (90-93)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 90 | A hooked transfer succeeds exactly when the source or the destination token account has a correctly derived whitelist entry. | `transfer_hook.rs:82-111`, `:169-182` | A | Spoof resistance assumes PDA collision resistance. |
| 91 | The whitelist only grows, and a burned whitelist authority can never be restored. | `transfer-hook/lib.rs:44-146`, `burn_authority.rs` | I | |
| 92 | In any sequence of hooked transfers, a non-whitelisted account's balance changes only against a whitelisted counterparty. | #90 | I | The assumptions must name what bypasses the hook: burns, and Token-2022 `SetAuthority` on the account owner (canon 04 open question 5). |
| 93 | Either no third-party pool can operate untaxed, or the exact sequence of instructions that lets one. | hook + `convert.rs:25-27` | **R** | Canon 04 open question 4. Claude's reading, untested: a pool's PDA can deliver tokens to a trader by calling the vault twice. The ruling stays with the owner (DEC-345, DEC-352). |

## I. The vote (94-99)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 94 | Each week's tally equals the sum of that week's receipts; counters only grow; a receipt never changes. | `cast_vote.rs:164-182` | I | |
| 95 | Burn wins exactly when `weight_burn > weight_lp`; every tie, including zero turnout, is LP-add with the default flag; the result does not depend on who calls. | `finalize_week.rs:129-158` | A | DEC-055. |
| 96 | Each week is finalised at most once, `last_finalized_week` only rises, skipped weeks can never be finalised, and week W always governs W+1. | `finalize_week.rs:89-102`, `:151-158` | I | |
| 97 | Week arithmetic: genesis is a Monday 00:00 UTC, every timestamp falls in exactly one week, and votes count only in the current week. | `vote-program/constants.rs:48-80` | A | |
| 98 | Total vote weight in a week is **not** bounded by MOTION supply. | `cast_vote.rs:93-99`, `:140-153` | **R** | Known issue: one holder can vote once per wallet for about 0.0029 SOL each. The Lean result shows only the per-wallet mechanism (two wallets, each reading stake S, give a tally of 2S); the same tokens counting twice is argued, not proven, until a joint Staking + Vote proof exists. |
| 99 | The Vote program moves no tokens and no lamports except account rent. | `vote-program/lib.rs:69-104` | I | |

## J. Cross-program contracts (100)

| # | Prove that… | Where | Type | Note |
|---|---|---|---|---|
| 100 | The byte-layout and constant mirrors agree: Tax's reads of `PoolState` (224 bytes) and `EpochState` (164), Vote's read of `UserStake` (balance at byte 40), the AMM and Tax copies of `ArbConfig` (273), Epoch's `AMM_FEE_BPS` and the pools' 100 bps, the unused split constants and the inline ones. | `faction_pool_reader.rs`, `epoch_state_reader.rs:19-73`, `vote/constants.rs:109-129`, `arb_config_reader.rs` | A | Partly pinned by `const` asserts and tests today. Mechanical, so last. |

---

## What Lean cannot prove (out of scope)

- Who holds each authority, and that the multisig behaves (chain facts and people).
- That the deployed bytes match the source (that is the verified build, canon 08).
- ORAO's honesty, and issuer powers over quote mints (DEC-149, DEC-240).
- Anything the keeper does off chain: arb sizing, band edges, sweep conversion, surplus disposal. Those are not "on chain"; a later list could cover them.
