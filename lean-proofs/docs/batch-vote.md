# Batch VOTE: the Vote program in Lean (targets 94-99)

2026-12-14.

## What was translated

`programs/vote-program/src/` at `09fa2c6fc` (the sourceCommit of all 7 live programs in
`deployments/mainnet.json`): 8 files copied byte for byte into `rust/fff_vote/src/` and pinned in
`pins.toml` (constants, errors, events, state, instructions/{mod, initialize, cast_vote,
finalize_week}). `lib.rs` is new wiring only (module list + `ID`); the live `lib.rs` is the
`#[program]` dispatch plus security.txt, nothing a proof uses.

Extracted with Charon/Aeneas (pinned toolchain) into `lean/FffVote` (namespace `fff_vote`),
starting from the three handlers and `current_week`. Mainnet build: `WEEK_SECONDS = 604_800`
(the `devnet` feature arm uses 3 600 s and is not covered). `deployments/mainnet.json` records
`voteSeconds: 604800`, which matches.

Stand-in change (additive): the `anchor_lang` stand-in gets a feature `vote` that adds
`AccountInfoData.data : Vec<u8>` (the account bytes; cast_vote reads the staking program's
`UserStake` bytes and finalize hands the tally bytes to the deserialiser). All other crates were
re-extracted: only the `Source: ... lines N` comments in FffStaking/FffAmm `Types.lean` and
`FunsExternal_Template.lean` moved (the struct grew by 3 lines); no definition changed, and the
full build + audit passes.

## Gaps (FffVote/FunsExternal.lean)

| Gap | What | Fill |
|---|---|---|
| V1 | `<[u8] as PartialEq<[u8; N]>>::eq` | length check then element-wise (`listEqM`); proven `= decide (s.val = a.val)` (`slice_eq_array_u8`) |
| V2 | `AccountInfo::try_borrow_data` (stand-in) | the account's `data` |
| V3-V8, V10, V11 | to_bytes, `pubkey!`, Clock, Signer key, owner ==, data-borrow `?`, Account deref/deref_mut | as AMM A8, A9, A12, A13, A17, A18, A25, A26 |
| V5 | `Clock::get()` | **opaque** (case-split; every handler theorem holds for any clock) |
| V9 | `Tally::try_deserialize` in finalize_week | **opaque**; linked to the stored tally only by assumption DESER |

`VOTE_ID` is the program id decoded by the V4 fill: `vote_id_eq : ID = ok VOTE_ID` (kernel `rfl`).

## Assumptions (Anchor constraints run before the handler and are not modelled)

* **SEEDS**: the tally a cast/finalize touches is the PDA of its week argument; the receipt is the
  PDA of (voter, week).
* **FRESH**: `init_if_needed` hands a first caster an all-zero Tally (`zeroTally`).
* **ONCE**: a receipt PDA can be created once (`init` fails on an existing account). Modelled as the
  cast step's `¬ HasReceipt` premise.
* **DESER**: if a week's tally exists, finalize's tally account is vote-owned and deserialises to
  it; if not, it is not vote-owned (`TallyLink`).
* **SINGLE**: one HaulPolicy, created once by `initialize`.
* The staking-side guards on `user_stake` (owner = staking program, seeds) are Anchor
  constraints; the proofs take the bytes as given and prove what the handler itself checks
  (`StakeRead`: ≥ 48 bytes, UserStake discriminator, voter key at 8..40, weight = LE u64 at 40..48).
* Events (`emit!`) are not in the model (no state effect).

## The clock

`Clock::get()` is one opaque constant in Lean. Two hypotheses `Clock.get = ok c₁`,
`Clock.get = ok c₂` force c₁ = c₂, so chaining live-handler hypotheses would make "vote in W,
then finalise W" impossible and the run theorems vacuous. `VoteTrace.lean` therefore defines each
step by the handler's effect at that step's own clock (`CastEff`, `FinEff`), and
`cast_live_eff` / `fin_live_eff` prove every successful live handler call, at any clock, has that
effect. The witnesses (`cast_ok_of`, `fin_ok_of`, `fin_ok_absent`) show the live handlers do
succeed, each under its own clock hypothesis.

## Results

| # | Status | Theorems | Plain words |
|---|---|---|---|
| 94 | proven (any run, under SEEDS/FRESH/ONCE) | `tally_eq_sum_receipts`, `counters_grow`, `counters_grow_run`, `receipts_kept`, `vinv_forever` | In every reachable state each week's burn/LP counters equal the sums of that week's receipts per side; no step lowers a counter; receipts are only ever prepended, never changed or removed. |
| 95 | proven (handler level + end to end under DESER) | `burn_iff`, `tie_is_lp_default`, `lp_win_no_default`, `fin_caller_independent`, `fin_live_caller_independent`, `finalize_policy_from_receipts` | Burn iff `weight_burn > weight_lp`; every tie incl. zero turnout (absent tally) is LP-add with `default_applied`; LP win clears the flag; two finalizes of the same week on the same state by any crankers write the same HaulPolicy (on the live handler: any caller, the one opaque clock, `fin_live_caller_independent`; at two different clocks only over the effect model `FinEff`, `fin_caller_independent`); end to end, Burn iff Σ burn receipts > Σ LP receipts. |
| 96 | proven (any run) | `finalized_at_most_once`, `last_finalized_rises`, `last_finalized_monotone`, `skipped_never_finalized`, `week_governs_next` | No week is finalised twice; `last_finalized_week` never falls and rises strictly after the first finalize; a week below the high-water mark that was skipped is never finalised later; finalising W sets effective week W + 1. |
| 97 | proven | `genesis_is_monday_midnight`, `calendar_checks`, `every_week_starts_monday`, `exactly_one_week`, `before_genesis_err`, `current_week_bracket`, `vote_in_current_week`, `finalize_after_week_end` | The live constant is 2024-01-01 00:00 UTC (H. Hinnant's days_from_civil, checked against 1970-01-01 Thu, 2000-03-01, 2024-12-25 Wed), a Monday; every week start is a Monday 00:00; each timestamp ≥ genesis is in exactly one week and `current_week` returns it; votes land in the week containing the cast's clock; a week is finalisable only after it ends. |
| 98 | **known issue, argued** (Lean: vote-side mechanism only) | `two_wallets_double_weight` | Two wallets whose stake accounts each read S = 1e9 raw units vote Burn in the same week through the live handler; reachable; the week's burn counter is 2S. On its own that is ordinary behaviour (two holders, two stakes). What it shows is the mechanism: the vote program compares nothing across stake accounts. The double count itself (the same S unstaked, moved and restaked) needs the staking side too; that joint Staking + Vote run is not proven, only argued. Known/accepted: documented, no action. |
| 99 | proven (handler level) | `init_moves_nothing`, `cast_moves_nothing`, `fin_moves_nothing` | Every account info (lamports included) the handlers see is unchanged; they write only record data. The model has no CPI: the only external calls are V1-V11, none moves value. Rent for `init`/`init_if_needed` is paid by Anchor's system-program CPI before the handler (not modelled). |

Handler inversions: `init_spec`, `cast_ok_inv`, `finalize_ok_inv`. Non-vacuity: `cast_reachable`,
`fin_ok_of`, `fin_ok_absent`, `weeks_exist`, `vote_run_not_vacuous` (initialize → two votes →
finalize W; Burn governs W + 1).

## Note (stale source comment)

The live `lib.rs` comment says the canonical arm is "the public pending mainnet ID reserved for
Phase 180: Vote has never been live on mainnet", while `deployments/mainnet.json` lists
`voteProgram` at that id. The comment likely predates the deploy; it does not affect any proof.

## Mutations

Rust 8/8 killed; statement mutations 11/12 killed. The survivor (T1) shows the ONCE premise
(one receipt per voter per week) is not needed by 94/96. Details are in
`docs/mutations-2026-12-14.md` (Vote section). `scripts/mutate-vote.sh` is the vote-only runner.
