/- Target 7, token half: the stake vault always holds at least `total_staked` PROFIT (MOTION).

   The live handlers are machine-translated, but the token CPI helper they call is opaque (gap
   S22): the Lean model has no token balances. This file adds them as a separate **ledger**, and
   states what Token-2022 does to it as a hand-written spec, `TransferOk` (DEC-560 item 1).

   ## Assumption T22 (the Token-2022 spec)
   When the CPI helper's `transfer_checked(src, mint, dst, authority, amount)` succeeds, the
   ledger after the instruction is related to the ledger before by `TransferOk`:
   * src and dst hold `mint`; src holds at least `amount`;
   * the authority is src's owner or src's delegate;
   * if src = dst nothing moves; otherwise src loses exactly `amount`, dst gains exactly
     `amount`, and no other balance changes;
   * no account's mint or owner changes; only src's delegate can change, and only to none.
   Checked against Token-2022 `Processor::process_transfer` (solana-program/token-2022,
   program/src/processor.rs, read 2026-12-14). It holds for this mint because the PROFIT mint
   `pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR` has no TransferFeeConfig, PermanentDelegate or
   Pausable extension (read on-chain 2026-12-14: only TransferHook, MetadataPointer,
   TokenMetadata). The transfer hook is called after the balances move, with source, mint,
   destination and authority read-only and not signing (pinocchio-transfer-hook-interface 0.1.0,
   `Execute::invoke`), so the hook can only reject the transfer. A rejection makes the whole
   instruction fail, which the handler theorems already cover: they assume the handler returned Ok.

   ## Assumption EXT (everything else)
   Any other transaction that does not run the staking program cannot sign for the stake pool
   PDA. A PDA can only be signed for by the program it belongs to, and this program signs with
   the pool seeds only in `unstake`. So any other transaction leaves the vault's owner and
   delegate as they are, and never lowers its balance (`ExtStep`). Anyone may still send tokens
   to the vault. `deposit_rewards` and `initialize_stake_pool` are not in the model yet.
   `deposit_rewards` moves only SOL and `pending_rewards`, so it falls under `OtherStep`.
   `initialize_stake_pool` is the base case (vault = 1 MOTION dead stake = total_staked).

   ## Anchor account checks (assumed, as in every handler theorem)
   In stake/unstake, `stake_vault` is the PDA `[STAKE_VAULT_SEED]` (its key is `V`). In stake,
   the signing `user` is not the pool PDA, since a PDA cannot sign a transaction. -/
import FffProofs.Witness
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking.Token

abbrev Pubkey := anchor_lang.Pubkey

/-- One token account, as far as the proof needs it. -/
structure TokAcct where
  mint : Pubkey
  owner : Pubkey
  delegate : Option Pubkey
  amount : Nat

/-- Every token account, by address. -/
abbrev Ledger := Pubkey → TokAcct

/-- Assumption T22: a successful Token-2022 `transfer_checked` of `amt` from `src` to `dst`
    (see the file header). -/
def TransferOk (L L' : Ledger) (src mint dst auth : Pubkey) (amt : Nat) : Prop :=
  (L src).mint = mint ∧ (L dst).mint = mint ∧ amt ≤ (L src).amount ∧
  (auth = (L src).owner ∨ (L src).delegate = some auth) ∧
  (∀ k, (L' k).mint = (L k).mint ∧ (L' k).owner = (L k).owner) ∧
  (∀ k, (L' k).delegate = (L k).delegate ∨ (k = src ∧ (L' k).delegate = none)) ∧
  (∀ k, (L' k).amount =
    if src = dst then (L k).amount
    else if k = src then (L k).amount - amt
    else if k = dst then (L k).amount + amt
    else (L k).amount)

/-- The invariant: the vault `V` is owned by the pool PDA `P`, has no delegate, and holds at
    least `total_staked`. -/
def VaultOk (L : Ledger) (V P : Pubkey) (pool : state.stake_pool.StakePool) : Prop :=
  (L V).owner = P ∧ (L V).delegate = none ∧ pool.total_staked.val ≤ (L V).amount

/-- Assumption EXT: a step outside the staking program (see the file header). -/
def ExtStep (L L' : Ledger) (V : Pubkey) : Prop :=
  (L' V).owner = (L V).owner ∧ (L' V).delegate = (L V).delegate ∧ (L V).amount ≤ (L' V).amount

/-- The vault's owner and delegate survive a transfer, given its delegate was none. -/
private theorem vault_meta (L L' : Ledger) (src mint dst auth V : Pubkey) (amt : Nat)
    (hT : TransferOk L L' src mint dst auth amt) (hd : (L V).delegate = none) :
    (L' V).owner = (L V).owner ∧ (L' V).delegate = none := by
  obtain ⟨-, -, -, -, hmo, hdel, -⟩ := hT
  refine ⟨(hmo V).2, ?_⟩
  rcases hdel V with h | ⟨-, h⟩
  · rw [h, hd]
  · exact h

/-- Target 7 (token half) on the live `stake`: the handler's one CPI is a transfer of exactly
    `amount` from the user's token account to the vault, signed by the user, and for any ledger
    move that Token-2022 allows for that call (T22), the vault still covers `total_staked`. -/
theorem stake_keeps_vault (ctx ctx' : StakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx'))
    (V P : Pubkey) (L L' : Ledger)
    (hV : ctx.accounts.stake_vault.info.key = V)
    (hP : ctx.accounts.user.info.key ≠ P)
    (hI : VaultOk L V P ctx.accounts.stake_pool.data) :
    helpers.transfer.transfer_checked_with_hook ctx.accounts.token_program.info
      ctx.accounts.user_token_account.info ctx.accounts.profit_mint.info
      ctx.accounts.stake_vault.info ctx.accounts.user.info ctx.remaining_accounts amount
      constants.PROFIT_DECIMALS (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ()) ∧
    (TransferOk L L' ctx.accounts.user_token_account.info.key ctx.accounts.profit_mint.info.key
        ctx.accounts.stake_vault.info.key ctx.accounts.user.info.key amount.val →
      VaultOk L' V P ctx'.accounts.stake_pool.data) := by
  obtain ⟨c, v, u, aid, aid1, aid2, aid3, b, t, -, -, -, -, hcpi, rfl, rfl, rfl, rfl, hpool, ht,
    -, -, -, -, -⟩ := stake_ok_inv ctx ctx' amount rc hclk h
  refine ⟨hcpi, fun hT => ?_⟩
  rw [hV] at hT
  obtain ⟨ho, hd, hle⟩ := hI
  obtain ⟨ho', hd'⟩ := vault_meta L L' _ _ _ _ V _ hT hd
  refine ⟨ho'.trans ho, hd', ?_⟩
  obtain ⟨-, -, -, hauth, -, -, hamt⟩ := hT
  -- the source cannot be the vault: the user would have to be its owner (the pool PDA) or
  -- its delegate (there is none)
  have hsrc : ctx.accounts.user_token_account.info.key ≠ V := by
    intro hs
    rw [hs, ho, hd] at hauth
    rcases hauth with h1 | h1
    · exact hP h1
    · cases h1
  rw [hamt V, if_neg hsrc, if_neg (Ne.symm hsrc), if_pos rfl, hpool]
  simp only
  omega

/-- Target 7 (token half) on the live `unstake`: the handler's one CPI is a transfer of the
    same `a1` that leaves `total_staked`, from the vault to the user's token account, signed by
    the pool PDA, and for any ledger move that Token-2022 allows for that call (T22), the vault
    still covers `total_staked`. -/
theorem unstake_keeps_vault (ctx ctx' : UnstakeCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx'))
    (V P : Pubkey) (L L' : Ledger)
    (hV : ctx.accounts.stake_vault.info.key = V)
    (hI : VaultOk L V P ctx.accounts.stake_pool.data) :
    ∃ a1 : U64, ∃ seeds,
      helpers.transfer.transfer_checked_with_hook ctx.accounts.token_program.info
        ctx.accounts.stake_vault.info ctx.accounts.profit_mint.info
        ctx.accounts.user_token_account.info ctx.accounts.stake_pool.info ctx.remaining_accounts
        a1 constants.PROFIT_DECIMALS seeds = ok (.Ok ()) ∧
      ctx'.accounts.stake_pool.data.total_staked.val + a1.val
        = ctx.accounts.stake_pool.data.total_staked.val ∧
      (TransferOk L L' ctx.accounts.stake_vault.info.key ctx.accounts.profit_mint.info.key ctx.accounts.user_token_account.info.key
          ctx.accounts.stake_pool.info.key a1.val →
        VaultOk L' V P ctx'.accounts.stake_pool.data) := by
  obtain ⟨c, u, a1, aid, aid1, aid2, aid3, aid4, seeds, -, -, -, -, -, -, -, hcpi, rfl, rfl, rfl,
    rfl, rfl, -, -, hts, -, -, -, -, -, -, -⟩ := unstake_ok_inv ctx ctx' amount rc hclk h
  refine ⟨a1, seeds, hcpi, hts, fun hT => ?_⟩
  rw [hV] at hT
  obtain ⟨ho, hd, hle⟩ := hI
  obtain ⟨ho', hd'⟩ := vault_meta L L' _ _ _ _ V _ hT hd
  refine ⟨ho'.trans ho, hd', ?_⟩
  obtain ⟨-, -, -, -, -, -, hamt⟩ := hT
  rw [hamt V]
  by_cases hs : V = ctx.accounts.user_token_account.info.key
  · rw [if_pos hs]; omega
  · rw [if_neg hs, if_pos rfl]; omega

/-- Steps that change neither the vault nor `total_staked`: `claim` (moves SOL only; total_staked
    unchanged by `claim_ok_inv`), `update_cumulative` (`handler_ok_inv`: total_staked unchanged),
    and any step outside the staking program (EXT). -/
theorem ext_keeps_vault (L L' : Ledger) (V P : Pubkey) (pool pool' : state.stake_pool.StakePool)
    (hE : ExtStep L L' V) (hp : pool'.total_staked = pool.total_staked)
    (hI : VaultOk L V P pool) : VaultOk L' V P pool' := by
  obtain ⟨ho, hd, hle⟩ := hI
  obtain ⟨eo, ed, ea⟩ := hE
  exact ⟨eo.trans ho, ed.trans hd, by rw [hp]; omega⟩

theorem claim_keeps_total_staked (ctx ctx' : ClaimCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (m : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok m)
    (h : instructions.claim.handler ctx = ok (.Ok (), ctx')) :
    ctx'.accounts.stake_pool.data.total_staked = ctx.accounts.stake_pool.data.total_staked := by
  obtain ⟨c, u, tc, ptc, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ :=
    claim_ok_inv ctx ctx' rc hclk rent hrent m hmin h
  rw [hp]

/-! ## Any sequence of instructions -/

/-- One step of the world, as seen by the vault: the ledger and the pool. -/
structure World where
  L : Ledger
  pool : state.stake_pool.StakePool

/-- The steps the proof covers. Each staking step is a successful live handler run on the
    current pool, with the ledger moved as T22 allows for the call that handler made. -/
inductive Step (V P : Pubkey) : World → World → Prop
  | stake (ctx ctx' : StakeCtx) (amount : U64) (rc) (L' : Ledger) (w : World)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx'))
      (hV : ctx.accounts.stake_vault.info.key = V)
      (hP : ctx.accounts.user.info.key ≠ P)
      (hT : TransferOk w.L L' ctx.accounts.user_token_account.info.key
        ctx.accounts.profit_mint.info.key ctx.accounts.stake_vault.info.key
        ctx.accounts.user.info.key amount.val) :
      Step V P w ⟨L', ctx'.accounts.stake_pool.data⟩
  | unstake (ctx ctx' : UnstakeCtx) (amount : U64) (rc) (L' : Ledger) (w : World)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx'))
      (hV : ctx.accounts.stake_vault.info.key = V)
      -- T22 for the call the handler made. Its amount is not the instruction argument (the
      -- dust rule can raise it), so the hypothesis covers each call that returned Ok and whose
      -- amount matches what left `total_staked`. `unstake_keeps_vault` proves the handler made
      -- such a call, and the books pin its amount, so exactly one amount qualifies.
      (hT : ∀ (a1 : U64) seeds,
        helpers.transfer.transfer_checked_with_hook ctx.accounts.token_program.info
          ctx.accounts.stake_vault.info ctx.accounts.profit_mint.info
          ctx.accounts.user_token_account.info ctx.accounts.stake_pool.info ctx.remaining_accounts
          a1 constants.PROFIT_DECIMALS seeds = ok (.Ok ()) →
        ctx'.accounts.stake_pool.data.total_staked.val + a1.val
          = ctx.accounts.stake_pool.data.total_staked.val →
        TransferOk w.L L' ctx.accounts.stake_vault.info.key ctx.accounts.profit_mint.info.key
          ctx.accounts.user_token_account.info.key ctx.accounts.stake_pool.info.key a1.val) :
      Step V P w ⟨L', ctx'.accounts.stake_pool.data⟩
  | claim (ctx ctx' : ClaimCtx) (rc) (rent) (m : U64) (L' : Ledger) (w : World)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
        = ok (.Ok rent))
      (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok m)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : instructions.claim.handler ctx = ok (.Ok (), ctx'))
      (hE : ExtStep w.L L' V) :
      Step V P w ⟨L', ctx'.accounts.stake_pool.data⟩
  | updateCumulative (ctx ctx' : Ctx) (epoch : U32) (r) (L' : Ledger) (w : World)
      (hclk : anchor_lang.Clock.get = ok r)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx'))
      (hE : ExtStep w.L L' V) :
      Step V P w ⟨L', ctx'.accounts.stake_pool.data⟩
  | other (L' : Ledger) (pool' : state.stake_pool.StakePool) (w : World)
      (hE : ExtStep w.L L' V) (hp : pool'.total_staked = w.pool.total_staked) :
      Step V P w ⟨L', pool'⟩

/-- Target 7, token half: after ANY sequence of covered steps starting from a state where the
    vault covers `total_staked` (true right after `initialize_stake_pool`), the vault still
    covers `total_staked`. -/
theorem vault_covers_total_staked (V P : Pubkey) (w w' : World)
    (hrun : Relation.ReflTransGen (Step V P) w w') (h0 : VaultOk w.L V P w.pool) :
    VaultOk w'.L V P w'.pool := by
  induction hrun with
  | refl => exact h0
  | tail _ hs ih =>
    cases hs with
    | stake ctx ctx' amount rc L' w hclk hpool h hV hP hT =>
      rw [← hpool] at ih
      exact (stake_keeps_vault ctx ctx' amount rc hclk h V P _ L' hV hP ih).2 hT
    | unstake ctx ctx' amount rc L' w hclk hpool h hV hT =>
      rw [← hpool] at ih
      obtain ⟨a1, seeds, hcall, hbooks, himp⟩ :=
        unstake_keeps_vault ctx ctx' amount rc hclk h V P _ L' hV ih
      exact himp (hT a1 seeds hcall hbooks)
    | claim ctx ctx' rc rent m L' w hclk hrent hmin hpool h hE =>
      exact ext_keeps_vault _ _ V P _ _ hE
        (by rw [claim_keeps_total_staked ctx ctx' rc hclk rent hrent m hmin h, hpool]) ih
    | updateCumulative ctx ctx' epoch r L' w hclk hpool h hE =>
      exact ext_keeps_vault _ _ V P _ _ hE
        (by rw [(handler_ok_inv ctx ctx' epoch r hclk h).2.2.2.1, hpool]) ih
    | other L' pool' w hE hp =>
      exact ext_keeps_vault _ _ V P _ _ hE hp ih

/-! ## Non-vacuity: concrete worlds on which every hypothesis above holds at once -/

section Witnesses
open FffProofs.Staking.Witness

private theorem hKV : K ≠ KV := by decide
private theorem hVK : KV ≠ K := by decide
private theorem hKP : K ≠ KP := by decide

/-- Before the stake: vault 1 MOTION (dead stake) owned by the pool PDA; user holds 100 units. -/
def L0 : Ledger := fun k => if k = KV then ⟨K, KP, none, 1000000⟩ else ⟨K, K, none, 100⟩
/-- After staking 5. -/
def L1 : Ledger := fun k =>
  if k = KV then ⟨K, KP, none, 1000005⟩ else if k = K then ⟨K, K, none, 95⟩ else ⟨K, K, none, 100⟩

theorem stake_step_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.stake.handler stakeCtx 5#u64 = ok (.Ok (), ctx') ∧
      stakeCtx.accounts.stake_vault.info.key = KV ∧ stakeCtx.accounts.user.info.key ≠ KP ∧
      VaultOk L0 KV KP stakeCtx.accounts.stake_pool.data ∧
      TransferOk L0 L1 stakeCtx.accounts.user_token_account.info.key
        stakeCtx.accounts.profit_mint.info.key stakeCtx.accounts.stake_vault.info.key
        stakeCtx.accounts.user.info.key (5#u64).val ∧
      Step KV KP ⟨L0, pool0⟩ ⟨L1, ctx'.accounts.stake_pool.data⟩ := by
  obtain ⟨ctx', h⟩ := stake_reachable c hclk hcpi
  have hT : TransferOk L0 L1 K K KV K 5 := by
    refine ⟨by simp [L0, hKV], by simp [L0], by simp [L0, hKV], by simp [L0, hKV], ?_, ?_, ?_⟩
    all_goals
      intro k
      by_cases h1 : k = KV
      · subst h1; simp [L0, L1, hVK]; try decide
      · by_cases h2 : k = K
        · subst h2; simp [L0, L1, hKV]; try decide
        · simp [L0, L1, h1, h2, hKV]
  have hI : VaultOk L0 KV KP pool0 := by simp [VaultOk, L0, pool0]
  refine ⟨ctx', h, rfl, by simp [stakeCtx, signer0, hKP], hI, hT, ?_⟩
  exact Step.stake stakeCtx ctx' 5#u64 _ L1 ⟨L0, pool0⟩ hclk rfl h rfl
    (by simp [stakeCtx, signer0, hKP]) hT

/-- Before the unstake: vault holds total_staked (1 MOTION + 2); the user's account is empty. -/
def L2 : Ledger := fun k => if k = KV then ⟨K, KP, none, 1000002⟩ else ⟨K, K, none, 0⟩
/-- After unstaking 2. -/
def L3 : Ledger := fun k =>
  if k = KV then ⟨K, KP, none, 1000000⟩ else if k = K then ⟨K, K, none, 2⟩ else ⟨K, K, none, 0⟩

theorem unstake_step_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.unstake.handler unstakeCtx 2#u64 = ok (.Ok (), ctx') ∧
      VaultOk L2 KV KP unstakeCtx.accounts.stake_pool.data ∧
      Step KV KP ⟨L2, pool2⟩ ⟨L3, ctx'.accounts.stake_pool.data⟩ := by
  obtain ⟨ctx', h⟩ := unstake_reachable c hclk hcpi
  have hT : TransferOk L2 L3 KV K K KP 2 := by
    refine ⟨by simp [L2], by simp [L2, hKV], by simp [L2], by simp [L2], ?_, ?_, ?_⟩
    all_goals
      intro k
      by_cases h1 : k = KV
      · subst h1; simp [L2, L3, hVK]; try decide
      · by_cases h2 : k = K
        · subst h2; simp [L2, L3, hKV]; try decide
        · simp [L2, L3, h1, h2, hVK, hKV]
  -- the handler's books: a1 is 2 whichever branch of the dust rule ran
  obtain ⟨-, -, a1', -, -, -, -, -, -, -, -, -, -, -, -, ha1', -, -, -, -, -, -, -, -, hts', -⟩ :=
    unstake_ok_inv unstakeCtx ctx' 2#u64 _ hclk h
  have ha1v : a1'.val = 2 := by
    rcases ha1' with rfl | ⟨rfl, -⟩ <;> simp [unstakeCtx, user2, user0]
  refine ⟨ctx', h, by simp [VaultOk, L2, pool2, pool0, unstakeCtx], ?_⟩
  refine Step.unstake unstakeCtx ctx' 2#u64 _ L3 ⟨L2, pool2⟩ hclk rfl h rfl ?_
  intro a1 seeds _ hb
  have : a1.val = 2 := by simp [unstakeCtx, pool2, pool0] at hts' hb; omega
  simpa [this, unstakeCtx, infoV, infoP, info0, tok0] using hT

end Witnesses

end FffProofs.Staking.Token
