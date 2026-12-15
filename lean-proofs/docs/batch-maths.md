# MATHS batch — notes (2026-12-14, overnight)

Targets 24, 29, 30, 34, 35, 36, 37, 39, 40, 42, 46, 54, 56, 66, 87, 88, 89 (numbers from
`docs/targets.md`). Files: `lean/FffProofs/MathsTax.lean`,
`MathsCost.lean`, `MathsOdds.lean`, `MathsRoundTrip.lean`, `MathsSandwich.lean`, `MathsLane.lean`,
`MathsBand.lean`. The theorems below are in the axiom audit (`Axioms.lean`), all from the
standard axioms only; no sorry, no native_decide. Statement mutations: M1-M12, M14, M15 in
`docs/mutations-2026-12-14.md`, 14/14 killed. No new extraction: live links go through the
existing spec theorems (`calculate_tax_spec`, `effective_input_spec`, `swap_output_spec`,
`Epoch.derive_taxes_spec` / `one_low_one_high` / `tax_sums`).

## Status per target

| # | Status | Theorems | Plain words |
|---|---|---|---|
| 24 | proven; NOT tight | `gross_floor_sound`, `gross_floor_gap_le_two`, `gross_floor_not_tight`, `gross_floor_not_tight_low` | The sell floor ceil(min·10⁴/(10⁴ − bps)) is sound (gross ≥ floor ⇒ net ≥ min). It can reject a sell that would have met the minimum by up to **2 raw units** (bps ≤ 5000), and 2 is reached: bps 1100, min 9, gross 9 nets 9 but the floor is 11. The hand example (1 unit at bps 1000) is right but is not the worst case. |
| 29 | proven (live helpers) | `buy_monotone`, `sell_monotone`, `sell_checks_monotone`, `buy_lane_live`, `sell_lane_live` | Paying more never gets less, buy and sell, through the tax floor and the AMM floors. |
| 30 | proven | `buy_closed_form`, `sell_closed_form`, `buy_example` | Buy output is within 1 + r_out/r_in raw units of g(a(1−b)(1−φ)), g(t) = r_out·t/(r_in + t); sell net within 1 + r_out/r_in of (1−s)·g(q(1−φ)). Note: on a buy r_out/r_in is tokens per lamport, so the error is "one lamport's worth of tokens + 1", not always "a few raw units". Example: 1e9 lamports at 3%/1% into (1e11, 1e12) gives exactly 9,511,659,533 (closed form 9,511,659,533.4998). |
| 34 | proven | `odds_single`, `odds_independent`, `odds_trigger_sell_crime` | Exact counts over Fin 256: flip 3/4, each rate step 1/4, Carnage 11/256, sell 5/256, target 1/2; independent (product rule over the bytes), e.g. trigger ∧ sell ∧ CRIME = 55/131072. |
| 35 | proven | `pCheap_closed`, `mean_low_high`, `long_run`, `long_run_limit` | P(cheap after n) = 1/2 + (p₀ − 1/2)(−1/2)ⁿ; expected buy = expected sell → 750 bps = 7.5%, within 500/2ⁿ bps after n epochs. |
| 36 | proven | `straddle`, `straddle_total`, `straddle_values` | Buy cheap now (LOW, mean 250) and sell k epochs later: expected total 1000 + 500(−1/2)^k bps: 15% same epoch, **7.5% next epoch** (hand value confirmed), 11.25% at k = 2. |
| 37 | proven; canon right | `same_token_range`, `cross_cheap_range`, `cross_expensive_range`, `compounded_lt_additive` | 13.643389-19.082944%, 3.940399-9.673984%, 22.366279-27.511804% (exact). Canon's 13.6-19.1 / 3.9-9.7 / 22.4-27.5 are right. |
| 39 | proven | `sandwich_eq`, `breakeven_iff`, `sandwich_law` | Profit = B·D(2R+B+D)/((R+B)²+BD); every front-run B loses (profit ≤ fB) iff D ≤ R(√(1+f) − 1). |
| 40 | proven (live-linked) | `capIneq_iff`, `capIneq_mono`, `capIneq_iff_below_breakeven`, `cap_below_breakeven_live` | The `const _` inequality ⇔ (25/54)f < √(1+f) − 1; it holds exactly for f ≤ 3455 bps (monotone); live friction is in [1400, 2000]. |
| 42 | proven (exact lane and the doc's additive model); **documented figure wrong** | `inflated_key`, `inflated_safe_of`, `carnage_sandwich_inflated`, `inflated_additive`, `shipped_k_no_residual`, `k2_reproduces_documented_residual`, `carnage_sandwich_inflated_k2` | Cap read from the inflated reserve X + (1−b)B: the attacker still never gains. **Exact maximum gain = 0** under k = 54/25 (approached only as B → 0). The documented +0.128/+0.357 SOL (0.107-0.207% of spend) are matched by k = 2 in the additive model (> 0.1277 / > 0.3571 SOL); in the exact lane even k = 2 leaves nothing. |
| 46 | proven (live helpers) | `capN_le`, `carnage_buy_bounds` | One Carnage buy ≤ cap gets ≤ 5/59 ≈ 8.47% of the pool's tokens and raises the price by ≤ (59/54)² − 1 ≈ 19.38%. |
| 54 | proven (live helpers) | `burns_are_depth` | Buy D > 0 then burn: SOL reserve strictly up, price strictly up, k never down. |
| 56 | proven | `drought_exact`, `mean_gap`, `drought_union`, `drought_example` | Mean gap 256/11 ≈ 23.27 epochs; P(drought ≥ k) = (245/256)^k; over N epochs P(some drought ≥ k) ≤ (N−k+1)(245/256)^k; e.g. N = 10⁶, k = 630: < 10⁻⁶. |
| 66 | proven, tight | `grinding_bound`, `grinding_bound_tight` | Any choose-among-3 rule: P(Carnage) ≤ 1 − (245/256)³ = 2071091/16777216 ≈ 12.34%, and best-of-3 attains it. |
| 87 | proven (ℝ model) | `cycleOut_eq`, `band_edge`, `motion_band`, `make_cost_ge`, `redeem_value_le`, `band_frictionless` | The cycle SOL→X→MOTION→Y→SOL is one Möbius map αS/(β+γS); it pays at some size **iff R_Y > C_X**, with canon 36a's C_X = 100p_X/((1−b_X)(1−f)) and R_Y = 100p_Y(1−f)(1−s_Y). At every size making costs ≥ C_X per MOTION and redeeming returns ≤ R_Y (price impact only widens the band). Without friction: iff p_Y > p_X. |
| 88 | proven (ℝ model) | `mobius_profit_le`, `mobius_best`, `mobius_no_profit`, `mobius_profit_iff`, `cycle_best_size`, `dead_band`, `dead_band_live_cheap`, `dead_band_lower_price` | Pays iff (p_Y − p_X)/p_Y > L = 1 − (1−b)(1−s)(1−f)²; cheap route L ≥ 3.940399%, i.e. **≥ 4.102% (3940399/96059601) measured on the lower price**. Best size S* = (√(αβ) − β)/γ, best profit (√α − √β)²/γ, with α = (1−s)(1−b)a²·R_Y·T_X, β = R_X·T_Y, γ = a(1−b)(T_Y + a·T_X). |
| 89 | proven (exact lane, ℝ) | `sell_sandwich_safe`, `user_threshold_live`, `user_buy_safe_live`, `user_sell_safe_live`, `user_threshold_sharp` | A user buy ≤ **7.725% of the pool's SOL reserve** (on the user's SOL spend) or a user sell ≤ **7.648% of the token reserve** cannot be profitably sandwiched through the taxed lanes at any front-run size, any live pair. Sharp: at 1%/11% a 7.7% victim IS profitable (witness). |

## Assumptions (all targets)

- Live LP fee 100 bps (a = 99/100); live rate sets LOW ∈ {1..4}%, HIGH ∈ {11..14}%, one of each
  per token (target 31). Carnage buys pay no tax, only the LP fee (swap_exempt).
- The NS-1 cap, by reading (`carnage_execution.rs:490-506`, constants `CARNAGE_CAP_K_NUM/DEN`
  = 25/54): cap = floor(reserve_sol · f · 25 / (10⁴·54)), f = buy + sell + 200 bps. The Carnage
  batch is translating that file; these theorems take the formula as a hypothesis.
- 42/87/88/89 are over ℝ: no floors, no network/priority fees, one transaction (rates fixed).
  87/88 ignore the vault's sub-100-raw-unit remainder and assume the vault holds the inventory.
- 89 covers a token-holding attacker for user sells and a SOL attacker for user buys, both
  through the taxed lanes only (not the tax-free relay).

## Rounding (argued, not proven)

For 42 and 89, rounding is not in the Lean model. The argument: only the two TAX floors favour the attacker (tax = floor(amount·bps/10⁴)
under-charges by < 1 lamport per taxed leg). Every AMM floor (effective input, output) either
shrinks what the attacker receives or leaves more tokens/less SOL in the pool for the back-run,
which also shrinks it. So the integer P&L is at most the real P&L + 2 lamports, and the real P&L
is ≤ 0. A Lean proof needs monotonicity of the three-swap lane in each floored quantity.

## Flags (where the proofs differ from the documented figures)

1. **H067 component (B) residual (target 42).** `rust/fff_epoch/src/constants.rs` (pinned copy
   of `programs/epoch-program/src/constants.rs`), doc comment on `CARNAGE_CAP_K_NUM`: the
   "accepted residual" table ((B) +0.128 / +0.357 SOL, "0.107-0.207% of Carnage's spend",
   "Component (B) remains DECLINED") is stated for the shipped k = 54/25. Those numbers are
   the k = 2 figures: the internal NS-1 derivation doc derives them
   from D = (f/2)·reserve_sol, when k = 2 was shipped, and
   `k2_reproduces_documented_residual` reproduces them (> 0.1277 at B = 53.02, > 0.3571 at
   B = 73.16, R = 1648.91). Under k = 54/25 the gain is ≤ 0 in the derivation's own additive
   model (`shipped_k_no_residual`) and in the exact lane (`carnage_sandwich_inflated`).
   Further: the NS-1 figures (+0.044 honest, +0.13/+0.36 live read, all k = 2) come from an
   additive model (fee-free pool, friction f·B charged separately). Applying the taxes and the
   LP fee where the live lanes apply them (`lane3`; also cross-checked by a step-by-step
   simulation) gives ≤ 0 even at k = 2 (`carnage_sandwich_inflated_k2`). The protocol docs
   were corrected on 2026-12-15.
2. **Precision (target 88).** "About 3.9%" is the gap measured on the higher price; on the lower
   price the threshold is 4.102%.
3. **Precision (target 89).** "About 7.6%" is the pool-side figure (7.648%, binding for sells);
   for buys measured on the user's SOL spend it is 7.725%.
4. **Precision (target 24).** Worst over-reject is 2 raw units, not 1.
5. **Precision (target 30).** The buy error bound is 1 + r_out/r_in raw token units (one
   lamport's worth of tokens), which is more than "a few raw units" when the token is cheap.
