# Batch: byte layouts and constant mirrors (target 100)

2026-12-15 (overnight). Proofs:
`lean/FffProofs/LayoutBytes.lean` (the Borsh byte model), `LayoutMirrors.lean` (EpochState,
ArbConfig), `LayoutPool.lean` (Tax's raw PoolState readers), `LayoutVote.lean` (Vote's raw
UserStake read), `LayoutConsts.lean` (mirrored constants). 63 theorems, all in
`FffProofs/Axioms.lean` (standard axioms only, no `sorry`).

**Result: every mirror checked is EQUAL. No mismatch was found.**

## New models (no new live files copied)

`scripts/extract-layout.sh` makes two extra Aeneas models from crates that are already pinned
(`pins.toml`, 09fa2c6fc), so the main models stay untouched:

| Model | From | Contents |
|---|---|---|
| `lean/FffLayoutTax` (`fff_layout_tax`) | `rust/fff_tax` | `read_faction_pool`, `read_pool_reserves`, `read_pool_mint_a`, Tax's `ArbConfig` reader struct, `STAKING_BPS`, `CARNAGE_BPS`, `TREASURY_BPS`, `BPS_DENOMINATOR`, `MICRO_TAX_THRESHOLD`, `POOL_ACCOUNT_LEN` |
| `lean/FffLayoutAmm` (`fff_layout_amm`) | `rust/fff_amm` | `SOL_POOL_FEE_BPS`, `MAX_LP_FEE_BPS` (no gaps) |

One post-processing step (in the script, checked): the `@[discriminant isize]` attribute on
`TaxError` is dropped from `FffLayoutTax/Types.lean`. It generates an anonymous instance whose
auto-name (`instDiscriminantTaxErrorIsize`) ignores the namespace and collides with the same
instance in `lean/FffTax` when both are imported. Nothing in the layout model uses it.

`--start-from` cannot name inherent-impl constants (`EpochState::DATA_LEN`), so the Tax mirrors'
`DATA_LEN` constants are not translated; the sizes are proven on the encodings and match the Rust
`const _: () = assert!(DATA_LEN == …)` lines (and the translated `ArbConfig::DATA_LEN` of the
owner, `arb_data_len_const`).

## Gap fills (lean/FffLayoutTax/FunsExternal.lean)

| Gap | Item | Fill |
|---|---|---|
| L1 | `<amm::PoolState as Discriminator>::DISCRIMINATOR` | `opaque` (the stand-in says `[0; 8]`, the real value is sha256); theorems take `DISCRIMINATOR = ok disc` and "the first 8 bytes are `disc`" as hypotheses |
| L2 | `Pubkey == Pubkey` | byte equality |
| L3 | `Pubkey::new_from_array(a)` | `a` |
| L4 | `Pubkey::from_str(s)` | `Ok(__pubkey_from_str(s))`, as the stand-in |
| L5 | `__pubkey_from_str` (base58) | `opaque`; the AMM id and CRIME / FRAUD / native mints enter theorems as hypotheses `… = ok x` |
| L6 | `*account.owner` | the owner key |
| L7 | `Pubkey::try_from(&[u8])` | `Ok` iff 32 bytes (as `<[u8; 32]>::try_from`) |
| L8 | `account.data.borrow()` | the account bytes |

## The byte model and the one named assumption

An Anchor `#[account]` (all structs here are Borsh, none zero-copy; `#[repr(C)]` does not change
Borsh) is the 8-byte discriminator then the fields in declaration order: integers little-endian,
`bool` one byte, `Pubkey` / `[u8; N]` raw, a fieldless enum its one-byte variant index. Integer
encoders use Aeneas' own `to_le_bytes`, and `u64_le_roundtrip` etc. prove the readers'
`from_le_bytes` inverts them.

**BORSH (assumption, not proven):** Anchor's serialisation is exactly this encoding, and Borsh
deserialisation of the encoding of `m` gives `m`. It is used only to read the mirror theorems as
"the reader decodes the owner's value"; the theorems themselves are about the encodings. This
discharges the Tax batch's **T-LAYOUT** assumption up to BORSH.

Each encoder is generated from its own translated struct (its fields in its declaration order,
each by its translated type). `toX` maps owner fields to mirror fields BY NAME. Agreement =
`encMirror (toX s) = encOwner s` for every `s`; injectivity of `encMirror` then gives "the only
mirror value with the owner's bytes is `toX s`".

## Each mirror

| Mirror | Owner | Result | Theorems |
|---|---|---|---|
| Tax `epoch_state_reader::EpochState` (32 fields) | Epoch `EpochState` | **equal**, 164 bytes | `epoch_owner_len`, `epoch_tax_len`, `epoch_tax_agrees`, `epoch_tax_inj`, `epoch_tax_decodes` |
| Carnage-model `EpochState` | same pinned file as the owner | equal (sanity) | `epoch_carnage_agrees` |
| AMM `arb_config_reader::ArbConfig` | Epoch `ArbConfig` | **equal**, 273 bytes | `arb_owner_len`, `arb_data_len_const`, `arb_amm_agrees`, `arb_amm_inj`, `arb_amm_decodes` |
| Tax `arb_config_reader::ArbConfig` | Epoch `ArbConfig` | **equal**, 273 bytes | `arb_tax_agrees`, `arb_tax_inj`, `arb_tax_decodes` |
| Carnage-model `ArbConfig` | same pinned file | equal (sanity) | `arb_carnage_agrees` |
| Tax raw `PoolState` reads (224 bytes; mint_a 9..41, mint_b 41..73, reserves 137..145 / 145..153, initialized at 155) | AMM `PoolState` (216 + 8) | **equal** | `pool_len`, `pool_account_len_matches`, `off_*`, `read_pool_mint_a_ok`, `read_pool_reserves_ok`, `read_faction_pool_ok`, `read_faction_pool_uninit` |
| Vote raw `UserStake` read (disc 0..8, voter 8..40, balance 40..48) | Staking `UserStake` (97 + 8 = 105) | **equal** | `user_stake_len`, `staked_balance_offset`, `stake_read_owner`, `stake_read_of_owner`, `cast_weight_is_staked_balance` (handler level, via `cast_ok_inv`) |
| Epoch `AMM_FEE_BPS` | AMM `SOL_POOL_FEE_BPS` | **equal**, 100 | `amm_fee_mirror`, `amm_fee_is_100`, `sol_pool_fee_within_cap` |
| Tax `STAKING_BPS` / `CARNAGE_BPS` / `BPS_DENOMINATOR` | inline consts in `split_distribution` | **equal** (7100 / 2400 / 10000) | `staking_bps_mirror`, `carnage_bps_mirror`, `bps_denominator_mirror` |
| Tax `TREASURY_BPS` (unused) | the split's remainder | **equal**, 500 = 10000 − 7100 − 2400 | `treasury_bps_is_remainder`, `split_shares_sum` |
| Tax `MICRO_TAX_THRESHOLD` (unused) | inline `if total_tax < 4` | **equal**: below it the live split sends all to staking | `micro_threshold_mirror`, `micro_threshold_value` |

The reader theorems are on the machine-translated live functions: for an AMM-owned account whose
data is the discriminator then the bytes of ANY `PoolState` `s`, `read_pool_mint_a` returns
`s.mint_a`; `read_pool_reserves` returns `s`'s reserves SOL-side first; `read_faction_pool`
returns `s`'s reserves oriented faction-first with the other mint as quote (given its own
`classify_faction_pool` verdict), and refuses an uninitialised pool. `cast_weight_is_staked_balance`:
a successful live `cast_vote` on a user-stake account holding a Staking `UserStake` `s` records
the voter as `s.owner` and adds exactly `s.staked_balance` to the tally and the receipt.

## Chain facts (read-only, mainnet, 2026-12-15 00:24 UTC; not theorems)

`getProgramAccounts` on the AMM (`5JsSAL3kJDUWD4ZveYXYZmgm1eVqueesTZVdAvtZg8cR`), `dataSize` 224:
**24 accounts, every one with `lp_fee_bps` = 100 (bytes 153..155), `initialized` = 1, `locked`
= 0**, discriminator `f7ede3f5d7c3de46`. Discriminators computed locally as
`sha256("account:<Name>")[..8]`: PoolState `f7ede3f5d7c3de46` (= the chain bytes), UserStake
`6635a36b098a5799` (= Vote's `USER_STAKE_DISCRIMINATOR`), ArbConfig `8751126483396bdb`
(= the frozen `[135,81,18,100,131,57,107,219]`), EpochState `bf3f8bed900cdfd2`. Mirrors use the
same struct names as their owners, so Anchor gives them the same discriminators.

## Not covered, and why

- **Discriminator values in Lean.** They are SHA-256 outputs; the model takes them as opaque
  (L1) or as the translated constant (Vote). Covered by the Rust unit tests and the local check
  above, not by a theorem. Parked: a kernel-checked SHA-256 would be needed.
- **BORSH** itself (above): Anchor / borsh-rs are not modelled.
- **Opaque constants** (L5: AMM id, CRIME / FRAUD / native mint) enter the reader theorems as
  hypotheses, so the theorems hold whatever their decoded values are; a non-vacuity witness for
  the reader theorems cannot be built in-model for the same reason (as `Clock::get` elsewhere).
  The mirror-decoding theorems have a witness (`mirrors_decode_nonvacuous`); `stake_read_of_owner`
  is the witness for `stake_read_owner`.
- **The pools' 100 bps** is a chain fact (above): the AMM never reads `SOL_POOL_FEE_BPS`; a
  pool's fee is an `initialize_pool` argument capped at 500.

## Mutation tests

See `docs/mutations-2026-12-14.md`, section "Layout batch".
