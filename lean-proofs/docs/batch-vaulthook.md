# Batch vaulthook: conversion vault + transfer hook (targets 20, 21, 84, 85, 86, 90, 91, 92, 93)

2026-12-14, overnight run; nothing decided, nothing done on chain beyond
read-only RPC. Source: commit `09fa2c6fc` (`programs/conversion-vault`, `programs/transfer-hook`),
copies pinned in `pins.toml` section `[source_vaulthook]`.

## Models

* `rust/fff_vault` (namespace `fff_vault`, `lean/FffVault`): every live file byte-identical except
  `lib.rs` (hand-written: module list, `ID`, an empty `program` module; the live `#[program]`
  only dispatches). Handlers translated: `convert`, `convert_v2`, `extract_profit`, `initialize`.
* `rust/fff_hook` (namespace `fff_hook`, `lean/FffHook`): every live file byte-identical except
  `lib.rs` and `instructions/mod.rs` (hand-written: omits `initialize_extra_account_meta_list`,
  which writes only the extra-account-meta PDA and is read by hand). Handlers translated:
  `transfer_hook`, `add_whitelist_entry`, `burn_authority`, `initialize_authority`,
  `transfer_authority`.
* Stand-ins (additive, appended at the end of `anchor_lang/src/lib.rs` so earlier models' line
  references do not move; a new `spl_token_2022` stand-in crate): `Pubkey::from_str_const`,
  `AsRef<[u8]> for Pubkey`, `system_program::ID`, `AccountInfoData::{to_account_info,
  data_is_empty}`, `err!`, `UncheckedAccount`. Re-extracting every existing crate after the change
  gives byte-identical FffPure/FffStaking/FffEpoch/FffAmm models.

## Gap fills (trust assumptions)

Vault (`lean/FffVault/FunsExternal.lean`): V1 `Option::ok_or_else`; V2 `Pubkey ==`; V3 `Pubkey::from_str`
(base58, the same decoder as AMM A9, checked against an independent decoder on all three mints);
V4–V12 stand-in accessors (`key`, `to_account_info`, `deref`, `deref_mut`); **V13
`transfer_t22_checked` opaque**. Opaque adds no assumption about what the function returns, BUT
the vault value theorems then assume (via T22V, below) that a successful call means Token-2022
moved exactly the arguments the handler passed. That wiring is NOT proven. Translating the helper
was tried (2026-12-15: `--opaque` on only the `transfer_checked` builder and `invoke_signed`).
Aeneas fails on its two account-copy loops with "Could not match the contexts", the same limit
that keeps the AMM's identical helper opaque (gap A32).

Hook (`lean/FffHook/FunsExternal.lean`): H1 `Option ==`; H2 `Pubkey ==`; H3 `Pubkey::default`;
**H4 `find_program_address` opaque**; H5 `as_ref`; H6 `system_program::ID`; H7 `pubkey!`; **H8
`Clock::get` opaque**; H9–H10, H13–H19 stand-in accessors; **H11 `data_is_empty` opaque**; H12
`owner ==`; H20 Token-2022 id; **H21 `check_is_transferring` opaque**.

## Named assumptions

* **T22V** (`FffProofs.Vault.TransferOk`): a successful Token-2022 `transfer_checked` — same text as
  T22 in TokenVault.lean. **It also assumes the vault's own live helper
  `helpers::hook_helper::transfer_t22_checked` (opaque, gap V13) wires its arguments correctly**:
  it passes from/mint/to/authority/amount/decimals unchanged to
  `spl_token_2022::instruction::transfer_checked`, invokes the given program, and returns Ok only
  if that CPI succeeded. The handler theorems prove which arguments the handler passes; that a
  successful helper call means Token-2022 ran with exactly those arguments is assumed, not proven.
  Reading the source (hook_helper.rs:23-81, byte-identical to 09fa2c6fc) it holds; the helper also
  refuses a non-Token-2022 program id and amount 0, which no theorem relies on. Holds for all three mints: on-chain read 2026-12-14 (slot 481568391–392)
  shows each has only TransferHook, MetadataPointer, TokenMetadata (no TransferFee, no
  PermanentDelegate, no Pausable); mint authority and freeze authority both `null`.
* **Anchor checks** (as every handler theorem): `vault_input`/`vault_output` are owned by the vault
  PDA (`token::authority = vault_config`); the signer is not the vault PDA (a PDA cannot sign a
  transaction, and the vault never CPIs itself); the vault's accounts have no delegate (only the
  PDA could approve one, and the vault never calls `approve`; on chain all three are `null`).
* **S covers the vault** (`Covers`): the finite set S lists every token account the vault PDA
  owns during the run (on chain today: exactly one per mint, plus one unrelated mint).
* **EXT21** (`ExtStep`): any non-conversion step never lowers the vault's balance of a mint and
  never raises that mint's circulating amount. Why: mint authority is `null` on all three (no
  minting); only the vault PDA can debit its accounts; the only vault paths that sign are
  `convert`, `convert_v2` (modelled) and `extract_profit`, whose one-shot sentinel
  `MigrationConfig` PDA `E84LwNrPaa35f82Q6sNm4nx4UHJUC1jBdWP1Bh9UevVQ` already exists on chain
  (read 2026-12-14), so Anchor `init` makes it fail forever; burns and SetAuthority need the owner's
  signature.

Hook-side assumptions:
* **INIT** (Anchor `init`): `initialize_authority` and `add_whitelist_entry` fail if their account
  exists. On chain the WhitelistAuthority `J3cjg1HF…` exists with `initialized = true`.
* **WLSYNC** (target 92, a conjunct of `TStep`): the whitelist PDAs the hook reads reflect the
  run's whitelist (`HW.wl` from target 91). If the hook's source (destination) whitelist account
  checks out, that token account is in the run's whitelist at that step. Why: a whitelist PDA for
  `t` is hook-owned and is non-empty only after `add_whitelist_entry` created it (Anchor `init`
  on `[b"whitelist", t]`; that is the step that inserts `t`). No instruction closes it, and
  entries that already existed must be in the first state's whitelist. `data_is_empty` and
  `find_program_address` are opaque, so the link is stated per step, not derived.
* **HOOKALL** (target 92): every transfer of the three mints is a Token-2022 `transfer_checked`,
  which calls the hook with the transfer's real source/destination (all three mints'
  TransferHook extension points at `CiQPQrmQ…`, read 2026-12-14) and moves the amount (T22).
* **PDA** (spoof resistance, `wl_unique`): two token accounts never derive the same whitelist
  PDA (sha256 collision resistance). Stated as a hypothesis, not an axiom.
* Opaque, no assumption: `check_is_transferring`, `data_is_empty`, `find_program_address`,
  `Clock::get`. Witnesses assume they answer as on chain.

## SECURITY-RELEVANT (target 93) — flagged, NOT acted on

A third-party pool CAN operate without the Tax program, using the vault as a relay. Proven pieces:
`convert_accepts_any_output` (live `convert` pays into ANY account, for ANY signer incl. a CPI'd
PDA), `hook_accepts_from_whitelisted` / `hook_accepts_to_whitelisted` (live hook accepts any leg
out of / into a whitelisted account), chain read (the vault's three accounts are whitelisted,
slot 481577116), witness `relay_not_vacuous`. Exact sequence in `FffProofs/VaultRelay.lean`'s
header: pool PDA `pp` holds MOTION in PM; BUY = P takes SOL, CPIs `vault.convert(user = pp,
input = PM, MOTION → ZIG, output = trader's ZIG account, m)`; SELL = trader calls
`vault.convert(ZIG → MOTION, output = PM, z)`, then P pays SOL (trader loses z mod 100 raw).
Context: the free MOTION relay is intended by the project (2026-10-25); whether a pool built on it
is acceptable is the project's call (DEC-345 / DEC-352).

Also noted (facts, not findings): the whitelist authority is `Some(GDY4Qu3…)` (not
burned), so the whitelist can still grow under Squads; the hook's bypasses are Burn and
SetAuthority(AccountOwner) on non-ImmutableOwner accounts.

## Targets

| # | Status | Theorems |
|---|---|---|
| 20 | proven on the live handlers under T22V + Anchor checks | `convert_never_loses`, `convert_v2_never_loses` (step), `conv_value`, `two_legs`, `transfer_hold`; witness `convert_never_loses_not_vacuous` |
| 21 | proven over any run under T22V + EXT21; base case from chain | `inv21_forever`, `conv_keeps_inv21`, `ext_keeps_inv21`, `convert_is_step`, `convert_v2_is_step`, `base_case_mainnet`; witness `inv21_not_vacuous` |
| 84 | proven (live `compute_output`) | `motion_round_trip`, `zig_round_trip` |
| 85 | proven (live `compute_output`) | `compute_output_rejects_iff`, `compute_output_total`, `compute_output_cases` |
| 86 | proven on live `convert_v2` (exact mode needs T22V) | `convert_v2_spends_own`, `convert_v2_ok_inv`; witness `convert_v2_reachable` |
| 90 | proven (exact iff on the live handler) | `hook_ok_iff`, `hook_ok_iff_wl`, `is_whitelisted_true`, `wl_unique` (PDA); witness `hook_not_vacuous` |
| 91 | proven over any run under INIT | `hook_admin_forever`, `add_ok_inv`, `burn_ok_inv`, `xfer_ok_inv`, `init_ok`, `add_fails_after_burn`, `xfer_fails_after_burn`; witnesses `admin_run_not_vacuous`, `burn_reachable`, `burn_idempotent`, `xfer_reachable`, `add_reachable`, `init_reachable` |
| 92 | proven over any run under HOOKALL + WLSYNC, in the target-91 run world; bypasses named | `run_counterparty`, `tstep_counterparty`, `rstep_adm`, `run_adm`; witness `counterparty_not_vacuous` |
| 93 | R → constructed: untaxed third-party pool IS possible | `convert_accepts_any_output`, `hook_accepts_from_whitelisted`, `hook_accepts_to_whitelisted`; witness `relay_not_vacuous` |

Target 20 note: `extract_profit` (moves 4.5M MOTION out) is excluded as "dead" per canon 04
invariant 12; confirmed on chain: its one-shot `MigrationConfig` PDA exists, so Anchor `init`
makes every further call fail. Its handler is translated but no theorem covers it.

## Source mutations (scripts/mutate.sh; all KILLED)

| # | Bug | Broke |
|---|---|---|
| V-M1 | convert.rs:105 `checked_mul(CONVERSION_RATE + 1)` | VaultConvert.lean:51 (`compute_output_cases`) |
| V-M2 | convert_v2.rs:19 owner `==` → `!=` | VaultHandlers.lean:128–180 (`convert_v2_ok_inv`) |
| H-M3 | transfer_hook.rs:172 `return false` → `return true` | HookTransfer.lean:49 (`is_whitelisted_true`) |
| H-M4 | burn_authority.rs:38 `None` → `Some(signer)` | HookAdmin.lean:91 (`burn_ok_inv`) |
| H-M5 | add_whitelist_entry.rs:18 `==` → `!=` | HookAdmin.lean:42, :52 (`add_ok_inv`) |

Target 92 note (revised 2026-12-15 after independent review). The first version
(`hooked_*_counterparty`) had a near-vacuous conclusion. Its `s`, `d` were free existentials, not
tied to the step's own source and destination, and its `Whitelisted` ranged over every
conceivable PDA instead of the run's whitelist. It is replaced. The run world now pairs the
target-91 admin state with balances, and steps are admin handlers interleaved with hooked
transfers. `run_counterparty` says: if `k` is not whitelisted at the end and its balance changed,
then some hooked transfer in the run changed it, `k` was not whitelisted then (target 91: the
whitelist only grows), and that transfer's OWN other side was in the run's whitelist at that step.
Witness `counterparty_not_vacuous`: `k` = a non-whitelisted destination whose balance goes 0 → 3.

## Statement mutations (each altered statement re-proved with the original proof: all fail)

| # | Change | Result |
|---|---|---|
| SM1 | ZIG → MOTION → ZIG loses nothing (`z = a`) | KILLED |
| SM2 | rejection threshold `a < 99` instead of `< 100` | KILLED |
| SM3 | base case with half the vault's MOTION | KILLED (norm_num: False) |
| SM4 | hook accepts without the `check_is_transferring` conjunct | KILLED |
| SM5 | the whitelist authority never changes over a run | KILLED |
| SM6 | `tstep_counterparty`: when `k` is the destination, claim the destination (not the source) is whitelisted | KILLED |
| SM7 | `tstep_counterparty` without `k ∉ w.adm.wl` | KILLED |

## Chain reads (read-only, public mainnet RPC, 2026-12-14)

One `getMultipleAccounts` at slot 481568474: supplies ZIG 963139457978855, ZAG 963983216616363,
MOTION 19977882651205; vault ZIG `Gh9QHMY3…` 826637336094320, ZAG `DLciB9t3…` 832086889067471,
MOTION `DBMaWgfU…` 3912756752353. (a) 1658724225161791 ≥ 1606512589885200 (margin ≈ 52.2M ZIG+ZAG);
(b) 391275675235300 ≥ 268398449433427 (margin ≈ 122.9M). The vault PDA also owns
`EWs8iZDz…` holding 800000000000000 of mint `GkyqPbSw…` (not ZIG/ZAG/MOTION; noted, not examined).
Whitelist authority `J3cjg1HF…` (slot 481568475): `Some(GDY4Qu3…)` — the Squads vault, NOT burned.
