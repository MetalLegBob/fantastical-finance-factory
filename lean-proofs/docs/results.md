# Results (2026-12-15)

Target numbers and full statements: [`targets.md`](targets.md). What each model trusts beyond the Rust: [`gap-report.md`](gap-report.md) and the batch notes.

Every target on the list (`targets.md`) has been worked. This page reports **87 targets**: 85 proven, 1 refuted
(44) and 1 known issue (98) where Lean shows only the mechanism. The other 13 are only partly
proven so far; they and their theorems are not published here. **666 theorems, only Lean's three standard axioms, no `sorry`**
(`./scripts/verify.sh`). Work was split into
batches (each has notes in `docs/batch-*.md`: amm2, carnage, epoch, epoch2,
maths, tax, vaulthook, vote, layout). Every batch ran mutation tests (deliberate bugs
in the live Rust and in the theorem statements); every one recorded is killed
(`docs/mutations-2026-12-14.md`). A fresh-context reviewer then checked the overnight work:
it found one near-empty theorem (92), one unbound clause (65), and some labels that
claimed too much (50, 72, 95, the vault helper). All are fixed or relabelled below.

**Tally (published): 85 proven · 1 refuted (44, expected: a "prove or refute" target) · 1 known
issue, argued (98).**
Of the 85, six rest on a line-by-line **hand copy** of Rust that Aeneas cannot translate yet
(marked ✍️), and two more (50, 67) are part live code, part hand copy. A hand-copy theorem shows
the copy behaves as stated; that the copy matches the Rust was checked by reading, not by machine.
The rest are on the machine-translated live code or are pure maths.

Legend: ✅ proven · ✍️ proven on a hand copy · ❌ refuted (counterexample proven) · ⚠️ known issue, argued (Lean covers only part)

| # | Status | What is proven (short) |
|---|---|---|
| 1 | ✅ | Staking solvent over any run |
| 3 | ✅ | An epoch never pays out more than the pending it clears |
| 4 | ✅ | Claim pays exactly earned; keeps rent; only claim debits escrow |
| 5 | ✅ | Lifetime credit ≤ pro-rata share, any run |
| 6 | ✅ | Unstake forfeits exactly |
| 7 | ✅ | Vault ≥ total_staked (T22 + EXT). Only this safety half: no theorem says `unstake` succeeds, and cooldowns are not modelled |
| 8 | ✅ | No position can be bricked |
| 9 | ✅ | Accumulator never the failing add |
| 10 | ✅ | Tax split total |
| 11 | ✍️ | Buy lanes conserve: tax + swapped = amount_in |
| 12 | ✍️ | Sell lane conserves; WSOL intermediary ends empty |
| 13 | ✍️ | `swap_spl_sell` never forwards more than its gross |
| 15 | ✅ | Every vault ≥ its stored reserve, any run (TOK, EXT) |
| 16 | ✅ | k never falls |
| 17 | ✅ | Reserves > 0 forever |
| 18 | ✅ | No round-trip profit (with tax) |
| 19 | ✅ | Splitting a swap never pays more (handler level) |
| 20 | ✅ | Vault never loses weighted value |
| 21 | ✅ | 100:1 backing forever (base case from a mainnet read, slot 481568474) |
| 22 | ✅ | `calculate_tax` exact, ≤ amount |
| 23 | ✍️ | At live rates InsufficientInput/Output cannot fire (live helper + hand-copied lanes) |
| 24 | ✅ / ❌ tight | Sell floor is sound; **not tight: it can reject a valid sell by up to 2 raw units** (target text said 1) |
| 25 | ✅ | Split bounds |
| 26 | ✅ | Split sums |
| 27 | ✅ | Rounding over n swaps |
| 28 | ✅ | Every taxed swap's rate is in {100…400, 1100…1400}, live code |
| 29 | ✅ | Paying more never gets less, through all floors |
| 30 | ✅ | Closed-form costs; error < 1 + r_out/r_in raw units (can exceed "a few" on buys) |
| 31 | ✅ | One LOW + one HIGH per token |
| 32 | ✅ | Every reachable EpochState keeps 31; Carnage friction in [1400, 2000] |
| 33 | ✅ | Tax sums by route |
| 34 | ✅ | Exact odds: flip 3/4, step 1/4, Carnage 11/256, sell 5/256, target 1/2, independent |
| 35 | ✅ | Long run 7.5% both ways |
| 36 | ✅ | Straddle: 1000 + 500(−½)^k bps (15%, 7.5%, 11.25%, …) |
| 37 | ✅ | The protocol spec's compounded round-trip figures confirmed exactly |
| 38 | ✅ | Only consume writes the rates |
| 39 | ✅ | Sandwich law D* = R(√(1+f) − 1) |
| 40 | ✅ | The const assert ⇔ cap < break-even; holds for f ≤ 3455 bps |
| 42 | ✅ | Under shipped k = 54/25 the inflated-reserve residual is **0**; the documented 0.107–0.207% is the old k = 2 figure |
| 44 | ❌ | Counter-state: the validator accepts pause_slots 0–49, which leaves the 50-slot lock uncovered. Mainnet is at 75 (covered) |
| 45 | ✅ | Cap formula exact, no overflow; cap < R needs buy + sell < 21400 bps (live max 2800) |
| 46 | ✅ | One Carnage buy ≤ 5/59 ≈ 8.47% of tokens, price move ≤ +19.38% |
| 47 | ✍️ | Spend ≤ cap (holds by construction of the copy); wrap ≤ SOL above rent |
| 49 | ✅ | The 85% floor only ever fires on dust (buys < 10 lamports) |
| 50 | ✅ + ✍️ | Buy reverts exactly when the live AMM checks or the floor fail (`buy_reverts_live`); expiry clears the state |
| 53 | ✅ | Carnage decision bytes |
| 54 | ✅ | Burns ARE depth: buy + burn raises SOL reserve and price, never lowers k |
| 55 | ✍️ | WSOL stranded exactly when sale > cap, by sale − cap |
| 56 | ✅ | Mean gap 256/11; P(drought ≥ k) = (245/256)^k |
| 58 | ✅ | Epoch +1 per trigger, never falls |
| 59 | ✅ | Phases exclude each other |
| 60 | ✅ | Back to idle within start + 1500 slots by permissionless calls (assumptions on the Staking CPI) |
| 62 | ✅ | ≤ 3 requests; each gets its full 300-slot window |
| 63 | ✅ | Retry windows exactly as specified; the public never makes the 3rd request |
| 64 | ✅ | Consume and fallback exclusive; AlreadyUpdated can never block consume (joint Epoch + Staking run) |
| 65 | ✅ | Consume accepts only the bound request (sha256 assumption); seeds never repeat |
| 66 | ✅ | Grinding bound 1 − (245/256)³ ≈ 12.34%, tight |
| 67 | ✅ + ✍️ | Consume never shortens a pause (live); lanes reject exactly when paused (hand copy) |
| 69 | ✅ | ArbConfig always within bounds; no zero roles; roles distinct |
| 70 | ✅ | Authority changes only by accept, never zero; a pending transfer can always be cancelled |
| 71 | ✅ | Tripwire can set the pause, never clear it; wallets can never set it |
| 72 | ✅ | Bounty exactly 1,000,000 lamports, once per epoch; triggers ≥ 150 slots apart (drain bound is a theorem) |
| 73 | ✅ | Fallback keeps the rates; no Carnage |
| 74 | ✅ | Fee rounds for the pool |
| 75 | ✅ | Output monotone |
| 76 | ✅ | Total maths; the handler's own add fails exactly past u64::MAX |
| 77 | ✅ | An add moves the price < 1 raw unit; n adds ≤ n units |
| 78 | ✅ | An add never lowers k; removes proportional to 1 unit; no remove sequence can empty a pool |
| 79 | ✅ | A remove is exact, two-sided, leaves ≥ 1000 |
| 80 | ✅ | `locked` is false at every boundary (fresh init) |
| 84 | ✅ | Round trips exact (MOTION) / lose amount mod 100 (ZIG) |
| 85 | ✅ | Rejected exactly in the listed cases |
| 86 | ✅ | `convert_v2` spends only the signer's own tokens |
| 87 | ✅ | MOTION band: the cycle pays iff R_Y > C_X |
| 88 | ✅ | Dead band 3.940399% (on the higher price) = 4.102% on the lower; best size closed form |
| 89 | ✅ | Unsandwichable below 7.648% of depth (sells) / 7.725% (buys); sharp |
| 90 | ✅ | Hook accepts exactly when the source or destination is whitelisted |
| 91 | ✅ | Only the current authority changes the whitelist; after a burn, never. **The authority is not burned on mainnet** (GDY4Qu3) |
| 92 | ✅ | A non-whitelisted balance changes only against a whitelisted counterparty (HOOKALL, WLSYNC; rebuilt after review) |
| 93 | ✅ | The exact relay sequence (`convert_v2` to any output account). This is the intended free MOTION relay, not a bug |
| 94 | ✅ | Tally = Σ receipts; counters only grow |
| 95 | ✅ | Burn iff burn > LP; ties → LP default; caller-independent |
| 96 | ✅ | Each week is finalised at most once; skipped weeks never; W governs W+1 |
| 97 | ✅ | Genesis = Mon 2024-01-01 00:00 UTC; week arithmetic exact |
| 98 | ⚠️ | Known issue, argued. Lean shows only the per-wallet mechanism: two wallets each reading stake S vote, tally = 2S (the vote program compares nothing across stake accounts). The same tokens counting twice (unstaked, moved, restaked) needs a joint Staking + Vote proof, not done yet |
| 99 | ✅ | Vote moves no tokens or lamports |
| 100 | ✅ | Every layout and constant mirror equal (164 / 273 / 224 bytes; balance at byte 40; fees; split constants) |
