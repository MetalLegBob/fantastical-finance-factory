# Lean proofs about the live programs

Machine-checked Lean 4 proofs about the seven live Fantastical Finance Factory programs.

**What is machine-checked, and what is not.** The proofs are about unchanged copies of live
program files (`rust/fff_*/`; the same files are in `programs/` of this repository, and
`scripts/check-source.sh` checks each copy's SHA-256 against `pins.toml`). Most of that Rust is
translated to Lean by [Aeneas](https://github.com/AeneasVerif/aeneas) and
[Charon](https://github.com/AeneasVerif/charon), and those theorems are proven against the
translation. The translation also reads hand-written stand-ins for `anchor_lang` and the other
framework crates (`rust/stand-ins*/`); they are part of what the proofs trust
(`docs/gap-report.md`). A few files Aeneas cannot translate yet: the five taxed swap lanes, the
tax split (`execute_split_distribution`) and the Carnage core (`execute_carnage_core` and the two
`execute_carnage` handlers). For those, the theorems are about a line-by-line Lean **hand copy**,
marked ✍️ (targets 11, 12, 13, 23, 47 and 55, and parts of 50 and 67). A hand-copy theorem shows
the copy behaves as stated; that the copy matches the Rust was checked by reading, not by machine.

- **Results:** [`docs/results.md`](docs/results.md): 87 targets: 85 proven, 1 refuted (44,
  expected) and 1 known issue (98) where Lean shows only the per-wallet mechanism. 666 theorems,
  only Lean's three standard axioms. The remaining 13 targets of the list are only partly proven
  and are not published.
- **Theorem names:** each batch's `docs/batch-*.md`, and [`docs/theorem-index.md`](docs/theorem-index.md)
  for the targets proven first. `lean/FffProofs/Axioms.lean` lists all 666.
- **What was set out to prove:** [`docs/targets.md`](docs/targets.md).
- **What the proofs trust beyond the Rust:** [`docs/gap-report.md`](docs/gap-report.md) and each
  batch's `docs/batch-*.md` (named assumptions such as "Token-2022 `transfer_checked` moves exactly
  the amount asked" are stated there and in the theorems).

**Read the scope before quoting a result.** A Lean proof covers the model, for every input and
every sequence of instructions it describes. It does not cover Anchor's account constraints (not
modelled), the deployed bytes (that is the verified build, see the top-level README), what the
upgrade or admin authorities may do, or the off-chain keeper. Nor does it cover liveness: a
theorem about what holds after an instruction succeeds does not say the instruction will succeed.
For example, target 7 proves the stake vault always holds at least `total_staked`, not that every
`unstake` goes through (the model has one clock, so cooldowns are out of scope).

**Token issuers are outside the model.** The token results assume the token program behaves as
specified and that nothing outside the programs moves their tokens (assumptions such as TOK, T22
and EXT, stated in `docs/gap-report.md` and the batch notes). The live mint check,
`validate_amount_preserving_mint` (`programs/amm/src/helpers/mint_policy.rs`), accepts any classic
SPL Token mint, and any Token-2022 mint except one with a non-zero transfer fee. So a mint with a
freeze authority, a permanent delegate, a pause authority or its own transfer hook passes that
check, and its issuer can freeze or move tokens in ways no theorem here rules out. Results such as
target 15 (every pool vault covers its stored reserve) hold only while issuers do not use such
powers.

**Internal references.** `DEC-###` and `canon` references point at the project's internal
decision log and specification, which are not public. `pins.toml` names commit `09fa2c6fc` of the
private working repository; every pinned file is byte-identical to `programs/` at commit
`43a1fa37` of this repository, the commit the on-chain builds were verified against.

## Layout
| Path | What |
|---|---|
| `pins.toml` | the live source commit, the SHA-256 of every copied file and of every hand-written file under `rust/` (the trusted base), and every tool version |
| `rust/fff_*/` | byte-identical copies of the live program files (never edited), plus each crate's hand-written `lib.rs` / `mod.rs` wiring and build files, one crate per model: `fff_pure` (AMM + tax helpers), `fff_staking`, `fff_amm`, `fff_epoch` (tax derivation + Carnage decision), `fff_epoch_sm` (the epoch state machine), `fff_carnage`, `fff_tax`, `fff_vault`, `fff_hook`, `fff_vote` |
| `rust/stand-ins*/` | hand-written minimal stand-ins for `anchor_lang` and friends, so Aeneas can translate the live files unchanged (trusted base, pinned) |
| `lean/Fff<Model>/` | the Aeneas-generated Lean model of each crate (`Types`, `Funs`) + the hand-written fills for what Aeneas leaves opaque (`FunsExternal`); `FffLayoutTax` / `FffLayoutAmm` check byte layouts |
| `lean/FffProofs/` | theorems and proofs (81 files) |
| `docs/` | `results.md`, `targets.md`, `gap-report.md`, `theorem-index.md`, per-batch notes, mutation-test log |
| `scripts/` | `setup-toolchain.sh`, `ci.sh`, `check-source.sh`, `check-copies.sh`, `extract.sh`, `check-gaps.sh`, `verify.sh`, `mutate*.sh` |

## Rebuild from scratch
**Linux (x86_64 or aarch64).** `./scripts/ci.sh` installs the pinned elan and Aeneas release
(both SHA-256 checked against `pins.toml`); elan then installs the Lean release named in
`lean/lean-toolchain`, and lake the Mathlib revision pinned in `lean/lake-manifest.json` with its
prebuilt cache. Then it runs `./scripts/verify.sh`. The CI job runs exactly this on every change
to `lean-proofs/` or `programs/`, and also
`./scripts/check-copies.sh ..`, which checks that every copy under `rust/` is byte-identical to
the file it was copied from in this repository's `programs/`.

**macOS arm64.**
```sh
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"; source "$HOME/.cargo/env"
brew install elan-init
./scripts/setup-toolchain.sh     # Aeneas + Charon release, SHA-256 checked; pinned Rust nightly (FFF_SKIP_RUST=1 to skip: only extract.sh needs it)
./scripts/extract.sh             # Rust -> Lean; regenerates lean/FffPure/{Types,Funs}.lean
./scripts/check-gaps.sh          # every Aeneas axiom has a fill
(cd lean && lake exe cache get)  # prebuilt Mathlib (~7 GB in lean/.lake)
./scripts/verify.sh              # source + trusted-base hashes, gaps, build, axiom audit; prints OK or FAIL
```

## Mutation testing
`./scripts/mutate.sh <file> '<sed>'` breaks a throwaway copy of the Rust, re-extracts, and reports
which proofs fail (KILLED), or SURVIVED / INCONCLUSIVE. Killed so far: staking 71→77%, AMM
denominator without `+ effective_input`, tax divisor 10000→1000, fee added instead of subtracted,
output rounded up instead of down, staking checkpoint not moved (double pay), PRECISION 10^18→10^17, CRIME-cheap branch with FRAUD rates swapped, Carnage sell threshold 5→6, and on the live `update_cumulative` handler: double-update guard `>`→`>=`, pending not cleared, PRECISION+1, divide by total/2, accumulator add→sub, total_distributed +1, epoch recorded as epoch−1; on the live `claim` handler: no rent reserve, pay double, earned not
cleared, rent check off by one, escrow not debited, `update_rewards` removed, owner check made
vacuous (7/7); on the live `unstake` and `stake` handlers: see `docs/mutations-2026-12-14.md`; on the live AMM
handlers: dust floor removed, zero seed allowed, swap drains reserve_out, reserve_in grows by the fee
only, add subtracts instead of adds (5/5).
