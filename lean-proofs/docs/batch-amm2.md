# AMM batch 2 (2026-12-14, overnight): targets 15, 19 (handler), 77-80

New Lean files only: `lean/FffProofs/Amm2Basic.lean`, `Amm2Price.lean`,
`Amm2Vault.lean`, `Amm2Witness.lean`, `Amm2VaultWitness.lean`, `Amm2LockCex.lean`. No Rust copy,
stand-in crate or generated model was changed, so `extract.sh` did not need re-running. Every
theorem is in `Axioms.lean` and `./scripts/verify.sh` prints OK.

Target text: `docs/targets.md`.

## Status per target

| # | Status | Theorems | Plain statement | Assumptions |
|---|---|---|---|---|
| 15 | proven, any run | `Amm.Vault.vaults_cover_reserves`, `pool_always_backed`; steps `init_vaults`, `swap_atob_keeps_vaults`, `swap_btoa_keeps_vaults`, `add_keeps_vaults`, `remove_keeps_vaults`, `ext_keeps_vaults` | From creation, after any sequence of successful swaps (both ways), adds, removes and outside steps, each vault holds at least its pool's stored reserve | TOK, EXT, INIT-VAULT, Anchor checks (below) |
| 19 | proven at handler level | `Amm.split_swap_handler_atob`, `split_swap_handler_btoa` | Two successful swaps a then b (same direction, second on the first's result) leave at least as much of the output side in the pool as one successful swap of a + b from the same start: splitting never pays more | none beyond the live handlers |
| 77 | proven (one add, and any run of adds) | `Amm.add_price_step`, `add_chain_price`; helpers `compute_quote_ok`, `add_step_orient`, `add_orient_fixed` | An add charges quote = floor(faction_amount × price), short by less than one raw unit of quote. The price (quote per faction raw unit) never rises, and rq·rf' < (rq' + 1)·rf: the new quote reserve is within one raw unit of what the old price gives for the new faction reserve. Over n adds the price falls by at most n / (starting faction reserve) and never rises | none beyond the live handlers |
| 78 | proven | `Amm.add_never_lowers_k`, `remove_proportional`, `removes_never_empty` | An add never lowers either reserve or k. A remove takes each side's exact share rounded down, and x·rb < (y + 1)·ra, y·ra < (x + 1)·rb (proportional to within one raw unit). After any non-empty run of removes both sides are ≥ 1000 (with other instructions mixed in, target 17 gives > 0) | none |
| 79 | proven | `Amm.remove_exact` (+ `remove_ok_inv` for the CPI legs) | A remove moves exactly floor(reserve × share / 10000) per side, both > 0, share in 1..9999, and leaves ≥ 1000 each side | none |
| 80 | proven under INIT-ZERO; counterexample without it | `Amm.locked_false_forever`, `astep_same_keys`, `init_keeps_lock`; counterexample `Witness2.init_keeps_stale_lock` | After a fresh init, every pool state reached by successful swaps/adds/removes has `locked = false`. Each of the three writes `locked = false` on success whatever it started from; a failed instruction reverts | INIT-ZERO |

## Named assumptions

- **TOK** (token programs, `Amm2Vault.lean` header). A successful `transfer_checked` (SPL Token or
  Token-2022) moves exactly `amount` from src to dst (nothing if src = dst), needs src's owner or
  delegate to sign and src to hold the amount, and changes no mint or owner. Same spec as
  `TokenVault.lean`'s T22. It needs a mint with no transfer fee; every value-moving AMM handler
  calls the live `validate_amount_preserving_mint` first (opaque, gap A31).
- **EXT** (`ExtStep`). Any step outside this pool's swap/add/remove keeps both vaults' mint,
  owner and delegate and never lowers their balance. Basis: the vaults are owned by the pool PDA
  with no delegate, and the AMM signs for that PDA only in this pool's swap output legs and
  removes. **Excludes issuer actions** (permanent delegate, freeze, pause: DEC-240), which are not modelled.
- **INIT-VAULT.** Anchor's `init` creates both vaults empty, on mint a / mint b, owned by the pool
  PDA, no delegate (`token::mint`, `token::authority = pool`).
- **INIT-ZERO.** Anchor's `init` gives `initialize_pool` a zero-filled pool account, so `locked`
  starts false. `init_keeps_stale_lock` shows the live handler does not clear `locked` itself.
- **Anchor checks** (as S5): the vault accounts passed are the pool's stored vaults; the swap
  user / add wallet / init admin is not the pool PDA (a PDA cannot sign a transaction).

## Model notes

- Target 15's swap step does not need "the pool account is the PDA P": the output leg only needs
  vault B (a different mint from vault A) to pay; the PDA fact enters only through EXT.
- A self-transfer (src = dst) is allowed by TOK and moves nothing. For a payout from a vault to
  itself the vault keeps the tokens while the reserve drops, which only helps coverage. For a
  deposit, src = vault is ruled out because the signer is not the pool PDA and the vault has no
  delegate (`leg_into`); dropping that assumption breaks `init_vaults` (statement mutation S7).
- The ledger witnesses use their own contexts (`initCtxV`, `swapCtxV`) with two distinct vault
  keys; the earlier AMM witnesses use one key for both vaults, which is fine there (no ledger)
  but would make `VMeta` impossible.

## Mutations

Source: B1-B5 all killed; statement: S1-S4, S6, S7 all killed (tables in
`docs/mutations-2026-12-14.md`, section "AMM batch 2"). Finding: `scripts/mutate.sh` does not
count proof failures in files with a digit in their name (regex `[A-Za-z]+`); left unchanged
(shared script), suggested fix `[A-Za-z0-9]+`.
