# Gap report: what the Lean model trusts beyond the Rust source

Extraction run: Charon 0.1.341 + Aeneas `nightly-2026.12.14-b89ab1e`, on byte-identical copies of the
live helpers (`pins.toml`). Aeneas emitted the axioms in `lean/FffPure/FunsExternal_Template.lean`.
None is used: each is replaced by a definition in `lean/FffPure/FunsExternal.lean`, and
`scripts/check-gaps.sh` fails if a new one appears without a fill.

| # | Rust item | Why it is a gap | How it is closed | Trust |
|---|---|---|---|---|
| 1 | `<u64 as TryFrom<u128>>::try_from` | Aeneas models `try_from` only for some integer pairs | Defined as Aeneas's own generic model `core.num.tryFromUScalar .U64` (Ok iff the value ≤ u64::MAX) | Upstream model; matches `core` (library/core/src/convert/num.rs) |
| 2 | `<Option<T> as Try>::branch` (`?`, first half) | Not yet modelled: AeneasVerif/aeneas#1629 (open 2026-12-08) | `Some v → Continue v`, `None → Break None` | Hand-written, 3 lines; matches library/core/src/option.rs |
| 3 | `<Option<T> as FromResidual<Option<!>>>::from_residual` (`?`, second half) | Same issue | Always `None` | Hand-written, 1 line; the residual type `Option<!>` has only `None` |
| 4 | `Result::ok` | Not modelled | `Ok x → Some x`, `Err _ → None` | Hand-written, 3 lines; matches library/core/src/result.rs |

The Rust copies are never edited (`scripts/check-source.sh`). When aeneas#1629 is fixed upstream,
gaps 2 and 3 can be dropped in favour of the upstream models.

## Staking model (`lean/FffStaking`, DEC-554 stand-in crate)
Thirteen live files are copied byte-identically (`helpers/{math,transfer,mod}.rs`, `constants.rs`,
`errors.rs`, `state/{mod,stake_pool,user_stake}.rs`, `events.rs`,
`instructions/{update_cumulative,claim,stake,unstake}.rs`; hashes in `pins.toml`, checked by
`scripts/check-source.sh`, which reads the list from `pins.toml`). Only `lib.rs`,
`instructions/mod.rs` (module wiring) and the `anchor_lang`, `anchor_attr` and `anchor_spl`
stand-ins are hand-written. Translation starts at `crate::helpers::math` and the four handlers;
`helpers::transfer::transfer_checked_with_hook` is marked opaque (S22).

| # | Item | Stand-in / fill | Why it is safe for these proofs |
|---|---|---|---|
| S0a | `#[account]` | no-op attribute | real one adds (de)serialisation, owner check, discriminator; the maths never uses them |
| S0b | `#[error_code]` | strips `#[msg]`, derives Clone/Copy/Debug, adds `From<Enum> for Error` | proofs only distinguish Ok from Err, never which error |
| S0c | `Pubkey`, `pubkey!` | 32-byte struct; macro calls an opaque fn | only used by constants the maths never reaches |
| S0d | `anchor_lang::error::Error`, `Result<T>`, `error!` | unit error type; `error!(e)` = `Error::from(e)` | as S0b |
| S1 | `<u64 as TryFrom<u128>>::try_from` | same fill as gap 1 | as gap 1 |
| S2 | `Clock::get()` | Lean `opaque` (no axiom) | theorems hold for ANY clock value; where a theorem needs the call to return, that is an explicit hypothesis |
| S3 | `<Account<T> as Deref>::deref` | `def`: returns the account's data | Anchor's `Account` derefs to its deserialised data; same as the stand-in's Rust body |
| S4 | `<Account<T> as DerefMut>::deref_mut` | `def`: returns the data and a write-back into the account | as S3; Anchor serialises the data back at the end of a successful instruction |
| S5 | `#[derive(Accounts)]` | generates only the `<Name>Bumps` struct (one `u8` per account) and its `Bumps` impl | account constraints (Epoch-PDA signer, pool seeds, `initialized`) run before the handler and are **not modelled**; handler theorems are about the body only |
| S6 | `require!` / `emit!` / `msg!` | `require!` as Anchor (return `Err` if false); `emit!`/`msg!` discard their input | logging has no state effect; event contents are not proven |
| S7 | `Context`, `Signer`, `Account`, `InterfaceAccount`, `Interface`, `AccountInfo` | plain structs; all fields `pub`; `Signer<'info>` and `AccountInfo<'info>` are type aliases | see "Handler extraction" below for why |
| S8 | `Pubkey == Pubkey` | `def`: byte-wise equality (`decide (a = b)`) | the derived `PartialEq` on `[u8; 32]` |
| S9 | `Signer::key` | `def`: the signer's key | as the stand-in's Rust body |
| S10, S12 | `lamports()` on a signer / `AccountInfo` | `def`: the stored balance | as the stand-in's Rust body |
| S11, S13, S13b, S14 | `try_borrow_mut_lamports()?` and `**lamports -= x` | `def`: hand out the balance and write it back; the borrow never fails | the real `RefCell` borrow fails only if already borrowed, which these handlers never do; if it did fail the instruction returns `Err` and nothing changes |
| S15 | `Rent::minimum_balance` | Lean `opaque` | theorems hold for ANY rent-exempt minimum; where needed it is a named hypothesis `m` |
| S16 | `Rent::get()` | Lean `opaque` | as S2 |
| S17 | `Pubkey::default()` | `def`: the all-zero key | the derived `Default` |
| S18 | `Signer::to_account_info` | `def`: the signer's `AccountInfo` | as the stand-in's Rust body |
| S19-S21 | `to_account_info` on `Account`, `InterfaceAccount`, `Interface` | hand-written def: returns the `info` the stand-in account holds (as the real wrappers, which hold `&'info AccountInfo` and clone it) | the stand-in structs carry an `info: AccountInfoData` field (stand-in only; the live files are unchanged and `Funs.lean` re-extracted identically). This pins the CPI's accounts by key. Was `opaque` until 2026-12-14 |
| S22 | `helpers::transfer::transfer_checked_with_hook` (live file, pinned) | Lean `opaque` (Charon `--opaque`) | **This is the one real modelling gap.** The helper builds a Token-2022 `transfer_checked` instruction and calls `invoke_signed`; Aeneas cannot translate `invoke_signed` meaningfully. The stake/unstake theorems prove the handler called it with exactly the right amount and that it returned `Ok`; on their own they say nothing about token balances. `TokenVault.lean` adds a token ledger and a hand-written Token-2022 spec (assumption T22) for that call. See "Target 7" below. |

**Finding (2026-12-14):** `helpers::math::add_to_cumulative` is not called by any live
instruction. The live epoch step is inline in `instructions/update_cumulative.rs:85-104`, which
uses the same formula but clears `pending_rewards` even when `total_staked == 0` (the helper
keeps it pending). No target is proven from `add_to_cumulative`. Targets that need the per-epoch
increment take it as the formula `rpt p T = p × 10^18 / T`, matched to `update_cumulative.rs:85-90`
by reading; `finalise_never_overpays` (target 3) now proves that match on the live handler.

## Epoch model (`lean/FffEpoch`)
Four live files copied byte-identically (`helpers/tax_derivation.rs`, `helpers/carnage.rs`,
`constants.rs`, `state/enums.rs`); `lib.rs` wiring exposes only `state::enums` (the live
`state/mod.rs` also re-exports three account structs the helpers never use). Uses the same
`anchor_lang` stand-in, where `pubkey!` decodes base58 at compile time like the real macro, plus a
one-line `orao_solana_vrf` stand-in (`ID_CONST` = ORAO's public program ID) so the constants'
compile-time key checks still run. **Aeneas emitted no gaps for this model.**

## Handler extraction (DEC-555, DEC-556)
`update_cumulative::handler` is translated from the live file, byte-identical, with no source
transform. The earlier "Unexpected error" was not the reborrow itself: Aeneas translates a struct
from another crate that has a private field as an **opaque type**, and then cannot access even its
public fields. The stand-in's `Context`/`Account`/`Signer` had a private `_p: PhantomData` marker.
Making those marker fields `pub` in the stand-in fixed it (the live file is untouched). The
one-line transform approved in DEC-556 was therefore not needed. Reported upstream with a generic
repro as AeneasVerif/aeneas#1647.

## Aeneas limitations met while translating the stake/unstake/claim handlers
All were worked around in the stand-in only; no live file was changed.

| Limitation | Symptom | Work-around in the stand-in | Reported upstream? |
|---|---|---|---|
| Foreign struct with a private field becomes opaque | "Unexpected error" | all fields `pub` | yes, AeneasVerif/aeneas#1647 (DEC-556) |
| A nested borrow returned from a call (`&mut &mut u64`) | "Unimplemented" (SymbolicToPureExpressions.ml:1094) | `try_borrow_mut_lamports` returns a single-level `&mut Lamports` that derefs to `u64` | yes, AeneasVerif/aeneas#1649 (DEC-560); minimal repro is the identity fn on `&'b mut &'a mut u64`; probably the same root cause as #790 |
| `?` on `Result<&mut T>` emits a `branch` with a write-back the library lacks | Lean type error | a custom `Try` type `LamportsBorrow` (nightly `try_trait_v2`) | no (DEC-560: only the two blocking ones were filed) |
| A slice whose element type carries a region (`&'c [AccountInfo<'info>]`), joined at an `if` | "Could not match the contexts" (InterpJoin.ml:1571) | `AccountInfo<'info>` and `Signer<'info>` are aliases of region-free structs | yes, AeneasVerif/aeneas#1648 (DEC-560); minimal repro `fn f(b: bool, rem: &[&u8])` with one `if` |
| A struct whose only use of `T` is `PhantomData<T>` loses `T` when rebuilt | Lean cannot infer `T` | `Interface { pub program: T, .. }` | no (DEC-560: only the two blocking ones were filed) |
| Matching through a shared borrow on an enum whose variant holds a reference (`fn f(o: &Option<&u8>) -> u8 { match *o { Some(s) => *s, None => 0 } }`) | "Unreachable" (InterpBorrowsCore.ml:644) | **none possible**: the live Tax `split.rs:46` matches `accts.source_signer_seeds` (an `Option<&[&[u8]]>` field behind `&`). So the Tax side of the deposit step (`execute_split_distribution`) cannot be translated yet | not filed: looks like the open AeneasVerif/aeneas#1570 (same error, `&Enum` whose variant holds a `&'static` field). Our repro needs no `'static`, so a comment there may help (owner decision) |
| `u64::saturating_mul` not modelled | build fails | mutation tests use `+` instead | no |
| (AMM) The same region join on `Interface`/`InterfaceAccount`/`remaining_accounts`, and on `&Pubkey` returned by `key()` / `owner` | "Could not match the contexts" (InterpJoin.ml) | region-free wrappers under `--features amm` (`accounts_regionfree`), `KeyRef`, `OwnerRef`, `DataBorrow`; staking wrappers kept by `not_amm!` | covered by AeneasVerif/aeneas#1648 (same root cause, not filed again) |

## Target 7 (principal is backed): what is and is not proven
**Books (handler level).** Proven on the live handlers. `stake` raises `total_staked` and the
position's balance by exactly `amount`, and calls the token CPI with exactly `amount` (the user
signs as authority). `unstake` lowers both by exactly the paid-out `amount1`, and calls the CPI
with exactly `amount1` (the pool PDA signs). `claim` and `update_cumulative` touch neither. So
`total_staked = D + Σ balances` is preserved by each handler, for the position it touches.

**Tokens (added 2026-12-14, DEC-560 item 1).** `lean/FffProofs/TokenVault.lean` adds a token
ledger next to the model, plus a hand-written spec of Token-2022 `transfer_checked`
(**assumption T22**, `TransferOk`), applied to the exact call each handler is proven to make.
`vault_covers_total_staked` shows that over any sequence of stake / unstake / claim /
update_cumulative / outside steps, the vault stays owned by the pool PDA with no delegate and
holds ≥ `total_staked`. It starts from any state where that holds (true after
`initialize_stake_pool`: 1 MOTION dead stake on both sides).

What T22 rests on (all checked 2026-12-14):
- Token-2022 `Processor::process_transfer` (solana-program/token-2022 `program/src/processor.rs`):
  src must hold the mint and ≥ amount, and the authority must be its owner or delegate (or the
  permanent delegate). A self-transfer moves nothing. Otherwise src −amount, dst +(amount − fee).
- The live PROFIT/MOTION mint `pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR` (read-only, mainnet)
  has only TransferHook + MetadataPointer + TokenMetadata. There is no transfer fee (so fee = 0),
  no permanent delegate, no pausable extension, and no mint or freeze authority.
- The live stake vault `9knYFeYSupqdhQv6yyMv6q1FGpD5L3q3yaym7N5Lwafo` is owned by the stake pool
  PDA `5BdRPPwEDpHEtRgdp4MfywbwmZnrf6u23bXMnG1w8ViN`, with no delegate and no close authority,
  and has no account extensions.
- The hook runs after the balances move, with source, mint, destination and authority passed
  read-only and not signing (`pinocchio-transfer-hook-interface` 0.1.0 `Execute::invoke`;
  `InstructionAccount::readonly` = not writable, not signer). So it can only reject. The
  Execute CPI's own signer seeds are empty.

Other assumptions: **EXT**, that steps outside the staking program cannot lower the vault or
change its owner or delegate, since only the staking program can sign for its PDA and it does so
with the pool seeds only in `unstake`. Anchor's account checks (the vault is the
`[STAKE_VAULT_SEED]` PDA). And in `stake`, that the signing user is not the pool PDA. Without
that last one, a "stake" whose source is the vault would be a self-transfer that raises
`total_staked` with no tokens moved. That is why it is a hypothesis.
In the token model, `deposit_rewards` (it moves only SOL and `pending_rewards`) is an `other`
step and `initialize_stake_pool` is the base case. Both handlers are machine-translated; their
theorems are in `Trace.lean` (`deposit_live_preserves`, `init_live_sinv`).

Mutation-checked: see `docs/mutations-2026-12-14.md` (T1–T3, N1, N3, N4).

## Target 1 (solvency): modelling choices
`lean/FffProofs/Solvency.lean` adds a world model on top of the handler theorems: every position
(an indexed family over a finite type, including never-used positions, which Anchor creates
zeroed), the pool and the escrow balance. What is owed is computed exactly in ℚ, which
over-counts what the floored on-chain maths will ever pay, so the invariant is conservative.
`deposit_rewards` is machine-translated (`InitDeposit.lean`): it adds exactly `amount` to
pending and moves no lamports. The Tax side, that `split.rs` sends exactly the staking share to
escrow (System transfer) right before calling `deposit_rewards` with that same share, is still
checked by reading (`split.rs:54-96`). The crate `rust/fff_tax` (byte-identical copies, pinned)
is ready, but Aeneas cannot translate `split.rs` yet (see the limitations table: the
`Option<&…>` match). Anchor account constraints and "only the staking program can debit the
escrow PDA" are assumed.

## Targets 5 and 8 over any run: modelling choices
- **Ghost counters (target 5, `Lifetime.lean`).** The program keeps no per-position lifetime
  totals, so the proof adds two ghost counters per position: `credited` (everything
  `update_rewards` ever credited: claimed + forfeited + still held) and `share` (Σ balance ×
  pending / total_staked over every successful `update_cumulative`, exact in ℚ). A ghost step
  (`GStep`) is a real step (`SStep`) whose label is tied to it by hypotheses: a "cumul" label
  needs a successful `update_cumulative` (`Finalised`, which no other step can satisfy, because
  it moves `last_update_epoch` forward and clears pending); a "user" label needs the step's own
  `update_rewards` result and a checkpoint moved to the accumulator. `sstep_lifts` proves every
  real step has such a label, so every real run is covered. Statement mutations L1–L3
  (`docs/mutations-2026-12-14.md`) check that the counters cannot be loosened.
- **Escrow fits in a u64 (target 8, `NoBrick.lean`).** The world stores the escrow balance as a
  natural number, so "lamports ≤ u64::MAX" is a premise of `update_rewards_never_bricks`. It
  holds for every Solana account.

## Target 4: "only claim debits escrow"
Only the account's owner can debit lamports on Solana. The escrow is created by Anchor `init`
with no `owner`, so the staking program owns it (mainnet read-only check 2026-12-14: owner =
the staking program). `Escrow.lean` covers the six live instructions. The seventh,
`test_deposit_and_distribute`, is compiled only with the `test` feature, and the live build is
assumed not to have it (as before). **Comment-only finding:** the doc comment on `escrow_vault`
in `initialize_stake_pool.rs:50` says "PDA owned by system program". That is stale: the code (and
mainnet) make it program-owned, which is what lets `claim` debit it directly. No code is wrong.

## AMM model (`lean/FffAmm`, `amm` feature of the stand-in crates)
Fifteen live files of `programs/amm` are copied byte-identically (`pins.toml`, `check-source.sh`):
`constants.rs`, `errors.rs`, `events.rs`, `helpers/{mod,math,mint_policy,transfers}.rs`,
`state/{mod,pool,admin,arb_config_reader}.rs` and `instructions/{initialize_pool,swap_sol_pool,
add_liquidity_double_sided,remove_liquidity_double_sided}.rs`. `helpers/math.rs` has the same hash as
the `fff_pure` copy, and the two Lean translations are equal by `rfl`
(`swap_output_same`, `effective_input_same`, `verify_k_same`), so the earlier helper theorems
(16, 17 helper, 18, 19, 74-76) apply unchanged to the handlers.

Charon runs with four `--start-from` handlers and three `--opaque` items:
`helpers::mint_policy::validate_amount_preserving_mint`, `helpers::transfers::transfer_t22_checked`
and `helpers::transfers::transfer_spl`. These are live code whose bodies are not translated: every
theorem holds for any result they return, and the handler theorems pin the arguments passed to them.

| # | Rust item | How it is filled | Trust |
|---|---|---|---|
| A1-A5 | `try_from` u128→u64, `RangeInclusive::contains`, `Option` `?` (branch, from_residual), `Result::ok` | as `FffPure` gaps 1-4; `contains` = `start ≤ x ≤ end` | hand-written, matches `core` |
| A6 | `Pubkey == Pubkey` | byte-wise equality | derived `PartialEq` on `[u8; 32]` |
| A7 | `Pubkey < Pubkey` (init's canonical mint order) | **opaque** `partial_cmp`; theorems take its result as a hypothesis | none needed: no theorem depends on the order itself |
| A8 | `Pubkey::to_bytes` | the 32 bytes | stand-in body |
| A9-A11 | `pubkey!` literals; SPL Token and Token-2022 ids | base58 decoder in Lean | decoder checked against independently decoded bytes (`epoch_id_eq`, `crime_mint_eq`, `fraud_mint_eq`, `t22_id_eq`, `spl_id_eq` close by `rfl` against hand-written byte arrays) |
| A12 | `Clock::get()` | **opaque** | as staking S2; no AMM theorem reads the clock value |
| A13-A15, A20-A21, A23-A30 | `key()` / `to_account_info()` on Signer, AccountInfo, Account, Interface, InterfaceAccount | field reads | stand-in bodies (accounts are copies, see Known model limits) |
| A16 | `AccountInfo::try_borrow_data` (ArbConfig read in add/remove) | **opaque**: any data or an error | sound over-approximation |
| A17 | `*info.owner == id` | byte-wise equality through stand-in `OwnerRef` | stand-in work-around, see the limitations table below |
| A18 | `?` on `try_borrow_data` | stand-in `DataBorrow` with its own `Try` | as `LamportsBorrow` in staking |
| A19 | `ArbConfig::try_deserialize` | **opaque**: any record or an error | sound over-approximation; the theorems quantify over the record read |
| A22 | `Account::exit` (add_liquidity serialises the pool while `locked`) | **opaque**: may fail, changes nothing in the model | the on-chain effect (writing the bytes) is not modelled; theorems state the in-memory record |
| A25-A26 | `Account` deref / deref_mut | data and write-back | as S3/S4 |
| A31 | `validate_amount_preserving_mint` | **opaque** (live, untranslated) | theorems record that it returned Ok on the exact mint and amount |
| A32-A33 | `transfer_t22_checked`, `transfer_spl` | **opaque** (live, untranslated) | handler theorems pin every argument; what the token programs do is out of scope |

`scripts/check-gaps.sh` covers `FffAmm/FunsExternal_Template.lean` the same way as the other models.

**Stand-in changes for the AMM (`--features amm`).** The live AMM uses `Interface`, `InterfaceAccount`
and `remaining_accounts` with region-carrying types, which meet AeneasVerif/aeneas#1648
("Could not match the contexts") at the `if is_t22` joins. Under the `amm` feature the stand-in
switches to region-free wrappers (`mod accounts_regionfree`), and the staking wrappers are wrapped
in a `not_amm!` macro so that, without the feature, every staking item keeps its path and its
translation is unchanged (`check-gaps.sh` and the staking proofs still pass). Two extra stand-in
types work around the same issue: `OwnerRef` (for `*info.owner == id`) and `KeyRef` (for `key()`
returning a reference). No live file is changed.

**Model caveat (Interface key).** In the region-free stand-in `InterfaceData` holds `key` as a field
next to `info`, a copy of `info.key`. `infer_pool_type` reads the field; the CPIs and the stored
`token_program_a/b` use `info.key`. On-chain these are one value. The theorems are stated over
`info.key` (the one the CPI uses), and witnesses set both equal; a context where they differ cannot
occur on-chain, so no theorem is wrong, but a bug that confused them would not be caught.

**Anchor constraints not modelled.** As S5: `#[account(...)]` constraints (seeds, `has_one`,
`token::mint`, `init` space and payer, the Interface program check) run before the handler and are
not in the model. The theorems hold for any accounts that reach the handler. In particular
"only these four handlers write `PoolState`" is checked by reading (the admin instructions never
take a `PoolState`), not proven.

**Writers of `PoolState`.** `initialize_pool`, `swap_sol_pool`, `add_liquidity`,
`remove_liquidity` (all four translated). `initialize_admin`, `transfer_admin` and `burn_admin`
touch only `AdminConfig`. Target 17's "any run" theorem relies on this list.

## Known model limits found in review (2026-12-14)
- **Account infos are copies.** In the stand-in, `to_account_info()` returns a copy of the
  `info` the account holds (S19–S21), and changes made through it are not written back. On-chain, `AccountInfo` clones share one
  balance. The live handlers never write lamports through a converted account (checked by
  reading), so no theorem is wrong today. But a bug that did would not be caught: "unstake moves
  no lamports" (target 6) partly holds by this construction.
- **One clock.** `Clock::get()` is a single opaque constant, so every theorem holds for any clock
  value. But a theorem spanning several instructions would see the same clock in each, which
  makes cooldown statements across instructions impossible to state faithfully. The any-run
  theorems (`Trace.lean`, `NoBrick.lean`, `Lifetime.lean`) are unaffected: every step theorem
  they use holds for every clock value, and nothing they state reads the clock. Cooldowns
  across instructions are still out of scope.
- **Lifetime counters can overflow.** `update_cumulative` does a checked u64 add to
  `total_distributed`, and `claim` does one to `total_claimed`. Past u64::MAX lamports
  (≈18.4 bn SOL over the pool's lifetime, forfeits counted again each time they are re-shared),
  those instructions fail with Overflow from then on. The proofs take "no overflow" as a
  hypothesis there; they do not rule it out. Target 8 (`update_rewards_never_bricks`) shows
  this never locks a position: `update_rewards` still succeeds in every reachable state.

## Trusted base: the hand-written Rust
Aeneas translates the live files together with hand-written Rust that is not live source. The
proofs trust it, so it is pinned in `pins.toml` (`[trusted_base]`, 76 files), and
`scripts/check-source.sh` fails if any of it changes or if a file under `rust/` is pinned in
neither list.
- **Stand-ins (31 files, `rust/stand-ins*/` and `rust/fff_tax/src/helpers/split_standin.rs`).**
  Minimal versions of `anchor_lang`, `anchor_spl`, `spl_token_2022`, `orao_solana_vrf`,
  `solana_sha256_hasher`, the AMM crate (for Tax) and Tax's `split.rs`. They fix what `require!`,
  `Account`, `Clock::get()`, the CPI helpers and the rest mean in the model. Where a stand-in body
  matters it is listed as a gap, in this report (S and A rows) or in a batch note (for example X1
  in `batch-tax.md`); a mistake in one would be a mistake in the model.
- **Wiring (15 files).** Each crate's `lib.rs` and `mod.rs`: they declare which live files are
  modules and nothing else.
- **Build files (30 files).** Each crate's `Cargo.toml` (no feature is enabled, which selects the
  mainnet branch of `cfg`-gated code in the live files, for example `COOLDOWN_SECONDS` = 43 200), `Cargo.lock` and `rust-toolchain.toml`.

## Token issuers (outside the model)
The token assumptions (T22 here, TOK in `batch-amm2.md`, TS-TOK in `batch-tax.md`, and EXT) say
the token program moves exactly what it is asked to and nothing else moves the programs' tokens.
Issuer powers can break that, and the live code does not exclude them all:
- `validate_amount_preserving_mint` (`programs/amm/src/helpers/mint_policy.rs`; opaque in the
  Lean model) accepts every classic SPL Token mint without further checks. For a Token-2022 mint
  it rejects only a non-zero transfer fee (current or scheduled). Every other extension passes,
  including a permanent delegate, the pausable extension and a transfer hook, and so does a
  freeze authority.
- An issuer holding such a power can move, freeze or block tokens held by a pool vault or a user.
  No theorem here covers that; results such as target 15 hold while issuers do not use them.
- For the PROFIT/MOTION mint the gap is closed by a chain read (see "Target 7" above: no
  permanent delegate, no pausable extension, no mint or freeze authority). The other mints have
  not been read for this report.

## Other assumptions every proof here rests on
- **Aeneas's translation is faithful** for the constructs used (casts, `checked_*`, `if`, `match`).
- **Lean's kernel** and its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
  Each theorem's axioms are printed by `lean/FffProofs/Axioms.lean`.
- **Source = deployed bytes** is NOT proven here. It rests on the verified build of `09fa2c6fc`
  (OtterSec 7/7) and on rustc + the SBPF toolchain compiling these functions as Rust says.
- Except for `update_cumulative`, `claim`, `stake`, `unstake`, `deposit_rewards`,
  `initialize_stake_pool` and the AMM's `initialize_pool`, `swap_sol_pool`, `add_liquidity` and
  `remove_liquidity`, the proofs cover the **helper functions**, not the instruction handlers that
  call them; how a handler uses the result is stated in each theorem's docstring and checked by reading.
- Handler theorems assume nothing about Anchor's account checks (S5). Returning `Err` reverts
  every write on Solana, so only `Ok` outcomes are treated as state changes.
