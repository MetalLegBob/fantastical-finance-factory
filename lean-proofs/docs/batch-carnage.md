# Batch: Carnage (targets 44, 45, 47, 49, 50, 55)

2026-12-14 (overnight). Model: `rust/fff_carnage` (namespace `fff_carnage`,
Lean `lean/FffCarnage`), proofs `lean/FffProofs/Carnage*.lean`. Every theorem is audited in
`FffProofs/Axioms.lean` (standard axioms only, no `sorry`; `./scripts/verify.sh` OK).

## What is live code and what is a transcription

| Code | How it is in Lean |
|---|---|
| `carnage_friction_bps`, `carnage_buy_cap_lamports` (carnage_execution.rs:436-506) | **live**, Aeneas |
| `expire_carnage::handler` (expire_carnage.rs:67-128) | **live**, Aeneas |
| `state::arb_config` validators (arb_config.rs:69-110) | **live**, Aeneas |
| AMM `calculate_effective_input` / `calculate_swap_output` / the two non-zero checks | **live**, Aeneas (FffPure, the AMM's math.rs) |
| `execute_carnage_core`, `execute_carnage::handler`, `execute_carnage_atomic::handler` | **transcribed by hand** (Aeneas fails, below) |
| `consume_pause_end_slot` + the lock/deadline lines (consume_randomness.rs:102-105, 319-325) | **transcribed** (file belongs to the Epoch batch) |

Theorems on a transcription are labelled so in their file header; they say nothing about the
Rust beyond what the hand copy says. Matching was done line by line against commit `09fa2c6fc`.

### Aeneas limits hit (not filed; the owner decides on upstream issues)
- `execute_carnage_core`: "Unreachable" at the `execute_buy_swap` call (carnage_execution.rs:770-815 span).
- `execute_carnage::handler` / `execute_carnage_atomic::handler`: "Internal error, please file an
  issue" at the closing brace (execute_carnage.rs:251, execute_carnage_atomic.rs:255).
- CPI helpers `execute_sell_swap`, `execute_buy_swap`, `approve_delegate`, `wrap_sol_to_wsol`:
  "Unreachable"; `execute_swap_exempt_cpi`: "Joining region abstractions containing shared loans
  whose shared value contains borrows". Making the helpers opaque does not rescue the core.
- A minimal shared-reborrow repro translates fine, so the trigger is narrower than that pattern.
- `@[discriminant u8]` names its instance at the root (`instDiscriminantCarnageActionU8`), which
  collides with FffEpoch's identical enum when both models are imported. `scripts/extract.sh`
  drops the attribute on `CarnageAction`; gap C19 declares the same instance (values 0/1/2) inside
  `fff_carnage`.

## Stand-in copy (`rust/stand-ins-carnage`, separate from the shared `rust/stand-ins`)
Additions only: `AccountInfoData.data: DataCell` (+ `borrow`), `TryFrom<&[u8]> for Pubkey`,
`AccountInfoData::to_account_info`, `Program { info }` + `to_account_info`,
`SystemAccount = AccountInfoData`, `system_instruction::transfer(&Pubkey, &Pubkey, u64)`,
`Account::key`, `InterfaceAccount::key`, `InterfaceAccount::reload` (opaque),
`Interface::key`; prelude exports `SystemAccount`, `Rent`, `Sysvar`; an `orao_solana_vrf`
stand-in. The shared stand-ins and the other four models are untouched: `extract.sh` regenerates
FffPure, FffStaking, FffEpoch and FffAmm byte-identically (checked with `git status`).

## Gap fills (`lean/FffCarnage/FunsExternal.lean`, `TypesExternal.lean`)
`def` = trust assumption that it matches the Rust; `opaque` = no assumption.
C0 `MaybeUninit T := T` (type). C1 `u64::try_from(u128)` (Aeneas generic). C2
`RangeInclusive::contains`. C3 `Option::and_then`. C4 `Pubkey ==`. C5 `Pubkey::default` (zeros).
C6 `Clock::get` **opaque** (theorems take the clock as a hypothesis). C7 `AccountInfo::key`.
C8 `lamports`. C9/C10 `AccountMeta::new` / `new_readonly` (writable / read-only). C11
`invoke_signed` **opaque** (every CPI outcome is a hypothesis). C12-C18 `to_account_info`, `key`,
`Deref`/`DerefMut` on `Account` / `InterfaceAccount` / `Interface` (field reads and write-back).
C19 `CarnageAction` discriminant 0/1/2.

## Chain facts (read-only mainnet RPC, 2026-12-14)
- ArbConfig `AMnr7LDNmg3weF29NNS2mXhG82sBuEpbsBVU16sHcgKM` (owner = epoch program
  `4Heqc8QEjJCspHR8y96wgZBnBfbe3Qb8N6JBZMQt9iw2`, 281 bytes, slot 481564633): `pause_slots = 75`,
  `epoch_length_slots = 9000`.
- CRIME `cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc`, FRAUD
  `FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5`, PROFIT
  `pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR` (slot 481567727): owner Token-2022,
  `mintAuthority = null`, `freezeAuthority = null`.

## Code facts (grep at 09fa2c6fc)
- Tax `swap_exempt` passes `minimum_amount_out = 0` to the AMM (swap_exempt.rs:111).

## Results per target (all theorems audited)
| # | Status | Main theorems | On |
|---|---|---|---|
| 44 (R) | **refuted as a guarantee**: counter-state given | `validate_bounds_ok_iff`, `pause_covers_lock_iff`, `lock_uncovered_counter_state`, `validator_accepts_zero`, `mainnet_pause_accepted`, `mainnet_pause_covers` | live validator + transcribed consume lines |
| 45 | **proven** (`cap < R` needs buy + sell < 21400 bps; every live pair is ≤ 2800) | `cap_live`, `cap_ok`, `cap_err`, `capVal_lt`, `capVal_ge`, `capVal_mono_R`, `capVal_mono_f`, `capVal_zero`, `cap_witness`, `cap_err_reachable` | live |
| 47 | **proven on the transcription**; `total_buy_le_cap` holds by construction of the transcription (`min(_, cap)`), `wrap_le_available`/`wrap_keeps_rent` are the non-trivial part | `total_buy_le_cap`, `wrap_le_available`, `wrap_keeps_rent` | transcription |
| 49 (R) | **proven with exact threshold**: floor never fires for buys ≥ 10 lamports at fee ≤ 500; fires on dust | `slippage_floor_implied`, `floor_implied_nat`, `slippage_floor_fires_on_dust` | live AMM maths + transcribed floor |
| 50 (L, R) | **proven**: `buy_reverts_live` ties the revert set to the LIVE `calculate_effective_input` / `calculate_swap_output` / both non-zero checks (the 85% floor term is transcribed); `buy_revert_iff` (≥ 10 lamports: reverts iff output 0) and `one_lamport_reverts` are on the plain-number restatement `BuyReverts`, whose live counterpart is `buy_reverts_live` / `one_lamport_reverts_live`; expiry clears the pending state (live) | `buy_reverts_live`, `one_lamport_reverts_live`, `eff_check_false_iff`, `out_check_false_iff`, `buy_revert_iff`, `one_lamport_reverts`, `expire_ok`, `expire_err`, `expire_clears_pending`, `expire_witness` | live AMM helpers + live expire + transcribed floor |
| 55 | **proven on the transcription** | `wsol_stranded`, `wsol_nets_zero`, `wsol_strands`, `stranded_case_shape`, `wsol_stranded_witness` | transcription |

Mutations: 7/7 live-code mutations killed, 6/6 transcription/statement mutations killed
(docs/mutations-2026-12-14.md, "Carnage batch").

## Observations (Claude's reading, not proven)
- Step 3 of the core overwrites `held_amount` with `tokens_bought`. If a Carnage ever ran with
  action `None` while `held_amount > 0`, the old holding would be forgotten (still in its vault,
  never burned). `consume_randomness` picks `None` only when `held_amount == 0`, and only a
  Carnage changes `held_amount`, so this looks unreachable; not proven here.
