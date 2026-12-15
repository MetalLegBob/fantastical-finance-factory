/- The last two staking instructions, on LIVE code: `deposit_rewards` (the Tax program's CPI
   target) and `initialize_stake_pool` (the base case of every staking invariant).

   With these, all six live staking handlers are machine-translated and every step of the
   target 1 (solvency) and target 7 (vault) invariants is a theorem about live code, except
   for the Tax program's own transfer into escrow before it calls `deposit_rewards`, which is
   stated as a hypothesis here (see `TaxDeposit.lean` for the Tax side).
   Anchor's account checks run before each handler and are assumed (the escrow is the
   `[ESCROW_VAULT_SEED]` PDA, the caller signs as the Tax program's `[TAX_AUTHORITY_SEED]` PDA,
   the pool is created fresh). -/
import FffProofs.TokenVault
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

abbrev DepositCtx := anchor_lang.Context instructions.deposit_rewards.DepositRewards
  instructions.deposit_rewards.DepositRewardsBumps
abbrev InitCtx := anchor_lang.Context instructions.initialize_stake_pool.InitializeStakePool
  instructions.initialize_stake_pool.InitializeStakePoolBumps

set_option linter.unusedTactic false in
/-- Inversion: every way the live `deposit_rewards` handler can return `Ok`. It adds exactly
    `amount` (> 0) to `pending_rewards`, changes nothing else in the pool, moves no lamports,
    and only succeeds if the escrow already holds at least the new `pending_rewards`. -/
theorem deposit_ok_inv (ctx ctx' : DepositCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.deposit_rewards.handler ctx amount = ok (.Ok (), ctx')) :
    ∃ p : U64,
      0 < amount.val ∧
      p.val = ctx.accounts.stake_pool.data.pending_rewards.val + amount.val ∧
      p.val ≤ ctx.accounts.escrow_vault.lamports.val ∧
      ctx'.accounts.stake_pool.data = { ctx.accounts.stake_pool.data with pending_rewards := p } ∧
      ctx'.accounts.escrow_vault = ctx.accounts.escrow_vault ∧
      ctx'.accounts.tax_authority = ctx.accounts.tax_authority := by
  unfold instructions.deposit_rewards.handler at h
  by_cases h0 : amount > 0#u64
  swap; · simp [h0, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
  rw [if_pos h0] at h
  cases rc with
  | Err e => simp [hclk, from_residual_same] at h
  | Ok c =>
    simp only [hclk, lift] at h
    simp only [anchor_lang.Account.Insts.CoreOpsDerefDeref.deref,
      anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok] at h
    rcases hp : U64.checked_add ctx.accounts.stake_pool.data.pending_rewards amount with _ | p
      <;> simp [hp, from_residual_staking] at h
    have hpv := U64.checked_add_some _ _ _ hp
    simp only [anchor_lang.AccountInfoData.impl.lamports] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    simp only [ok.injEq] at hi
    subst hi
    by_cases hge : p.val ≤ ctx.accounts.escrow_vault.lamports.val
    · rw [if_pos hge] at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨p, by simpa using h0, hpv, hge, rfl, rfl, rfl⟩
    · rw [if_neg hge] at h
      simp [anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h

set_option linter.unusedTactic false in
/-- Inversion: every way the live `initialize_stake_pool` handler can return `Ok`. The pool is
    set to exactly: total_staked = MINIMUM_STAKE (1 MOTION dead stake), accumulator 0,
    pending 0, epoch 0, both lifetime counters 0, initialized, the canonical bump. The one CPI
    sends exactly MINIMUM_STAKE from the authority's token account to the stake vault, signed by
    the authority (no PDA seeds). -/
theorem init_ok_inv (ctx ctx' : InitCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.initialize_stake_pool.handler ctx = ok (.Ok (), ctx')) :
    helpers.transfer.transfer_checked_with_hook ctx.accounts.token_program.info
      ctx.accounts.authority_token_account.info ctx.accounts.profit_mint.info
      ctx.accounts.stake_vault.info ctx.accounts.authority.info ctx.remaining_accounts
      constants.MINIMUM_STAKE constants.PROFIT_DECIMALS
      (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ()) ∧
    ctx'.accounts.stake_pool.data =
      { total_staked := constants.MINIMUM_STAKE, rewards_per_token_stored := 0#u128,
        pending_rewards := 0#u64, last_update_epoch := 0#u32, total_distributed := 0#u64,
        total_claimed := 0#u64, initialized := true, bump := ctx.bumps.stake_pool } ∧
    ctx'.accounts.escrow_vault = ctx.accounts.escrow_vault ∧
    ctx'.accounts.stake_vault.info = ctx.accounts.stake_vault.info := by
  unfold instructions.initialize_stake_pool.handler at h
  cases rc with
  | Err e => simp [hclk, from_residual_same] at h
  | Ok c =>
    simp [hclk, lift, anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
      anchor_lang.Interface.to_account_info, anchor_lang.InterfaceAccount.to_account_info,
      anchor_lang.SignerData.to_account_info] at h
    obtain ⟨x, hr, h⟩ := (bind_eq_ok_iff _ _ _).1 h
    cases x with
    | Err e => simp [from_residual_same] at h
    | Ok u =>
      cases u
      simp at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hr, rfl, rfl, rfl⟩

/-! ## The live handlers as steps of the target 1 and target 7 invariants -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Target 1 base case on the live `initialize_stake_pool`: right after it, the solvency
    invariant holds with dead stake D = 1 MOTION, for any set of positions that are all zero
    (Anchor creates position accounts zeroed), provided the escrow holds at least the rent-exempt
    minimum `m` (Anchor's `init` funds it rent-exempt). -/
theorem init_live_solvent (ctx ctx' : InitCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.initialize_stake_pool.handler ctx = ok (.Ok (), ctx'))
    (users : ι → UserStake) (m e : Nat)
    (hu : ∀ i, (users i).rewards_earned.val = 0 ∧ (users i).staked_balance.val = 0 ∧
      (users i).rewards_per_token_paid.val = 0)
    (he : m ≤ e) :
    Ckpt ctx'.accounts.stake_pool.data users ∧
    Books constants.MINIMUM_STAKE.val ctx'.accounts.stake_pool.data users ∧
    Solvent m e ctx'.accounts.stake_pool.data users := by
  obtain ⟨-, hp, -, -⟩ := init_ok_inv ctx ctx' rc hclk h
  exact init_solvent _ users _ m e (by rw [hp]; rfl) (by rw [hp]) hu he

/-- Target 7 base case on the live `initialize_stake_pool`: with the CPI moving the ledger as
    Token-2022 specifies (T22), and the vault freshly created by Anchor's `init` (owned by the
    pool PDA, no delegate), the vault covers total_staked = 1 MOTION afterwards. -/
theorem init_live_vault (ctx ctx' : InitCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.initialize_stake_pool.handler ctx = ok (.Ok (), ctx'))
    (V P : Token.Pubkey) (L L' : Token.Ledger)
    (hV : ctx.accounts.stake_vault.info.key = V)
    (hP : ctx.accounts.authority.info.key ≠ P)
    (hfresh : (L V).owner = P ∧ (L V).delegate = none)
    (hT : Token.TransferOk L L' ctx.accounts.authority_token_account.info.key
      ctx.accounts.profit_mint.info.key ctx.accounts.stake_vault.info.key
      ctx.accounts.authority.info.key constants.MINIMUM_STAKE.val) :
    Token.VaultOk L' V P ctx'.accounts.stake_pool.data := by
  obtain ⟨-, hp, -, -⟩ := init_ok_inv ctx ctx' rc hclk h
  rw [hV] at hT
  obtain ⟨ho, hd⟩ := hfresh
  obtain ⟨-, -, -, hauth, hmo, hdel, hamt⟩ := hT
  have hsrc : ctx.accounts.authority_token_account.info.key ≠ V := by
    intro hs
    rw [hs, ho, hd] at hauth
    rcases hauth with h1 | h1
    · exact hP h1
    · cases h1
  refine ⟨(hmo V).2.trans ho, ?_, ?_⟩
  · rcases hdel V with h1 | ⟨-, h1⟩
    · rw [h1, hd]
    · exact h1
  · rw [hamt V, if_neg hsrc, if_neg (Ne.symm hsrc), if_pos rfl, hp]
    simp only
    omega

/-- Target 1 deposit step on the live `deposit_rewards`. The Tax program transfers `amount`
    lamports into escrow and then calls this handler with the same `amount` (the Tax side:
    `TaxDeposit.lean`). If the invariant held with escrow `e` before the transfer, it holds with
    escrow `e + amount` after both. -/
theorem deposit_live_preserves (ctx ctx' : DepositCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.deposit_rewards.handler ctx amount = ok (.Ok (), ctx'))
    (users : ι → UserStake) (D m e : Nat)
    (hC : Ckpt ctx.accounts.stake_pool.data users) (hB : Books D ctx.accounts.stake_pool.data users)
    (hS : Solvent m e ctx.accounts.stake_pool.data users) :
    Ckpt ctx'.accounts.stake_pool.data users ∧ Books D ctx'.accounts.stake_pool.data users ∧
    Solvent m (e + amount.val) ctx'.accounts.stake_pool.data users := by
  obtain ⟨p, -, hpv, -, hp, -, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h
  exact deposit_preserves _ _ users D m e amount.val (by rw [hp]; exact hpv) (by rw [hp])
    (by rw [hp]) hC hB hS

/-- `deposit_rewards` leaves total_staked unchanged (so it is an `other` step for target 7). -/
theorem deposit_keeps_total_staked (ctx ctx' : DepositCtx) (amount : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.deposit_rewards.handler ctx amount = ok (.Ok (), ctx')) :
    ctx'.accounts.stake_pool.data.total_staked = ctx.accounts.stake_pool.data.total_staked := by
  obtain ⟨p, -, -, -, hp, -, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h
  rw [hp]

/-! ## Non-vacuity: both handlers can succeed, with every hypothesis above holding at once -/

section Witnesses
open FffProofs.Staking.Witness FffProofs.Staking.Token

def initCtx : InitCtx :=
  { accounts := { authority := signer0, stake_pool := ⟨pool0, infoP, ()⟩, escrow_vault := info0,
                  stake_vault := ⟨tok0, infoV, ()⟩, authority_token_account := ⟨tok0, info0, ()⟩,
                  profit_mint := ⟨⟨6#u8⟩, info0, ()⟩, token_program := ⟨(), info0, ()⟩,
                  program := ⟨()⟩, program_data := ⟨⟨none⟩, info0, ()⟩, system_program := ⟨()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

theorem init_reachable (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.initialize_stake_pool.handler initCtx = ok (.Ok (), ctx') := by
  unfold instructions.initialize_stake_pool.handler
  simp [initCtx, hclk, hcpi, lift, anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
    anchor_lang.Interface.to_account_info, anchor_lang.InterfaceAccount.to_account_info,
    anchor_lang.SignerData.to_account_info]

private theorem hKV' : K ≠ KV := by decide
private theorem hVK' : KV ≠ K := by decide
private theorem hKP' : K ≠ KP := by decide

/-- Fresh vault (owned by the pool PDA, empty); the authority holds 5 MOTION. -/
def Li : Ledger := fun k => if k = KV then ⟨K, KP, none, 0⟩ else ⟨K, K, none, 5000000⟩
def Li' : Ledger := fun k =>
  if k = KV then ⟨K, KP, none, 1000000⟩ else if k = K then ⟨K, K, none, 4000000⟩
  else ⟨K, K, none, 5000000⟩

theorem init_live_vault_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.initialize_stake_pool.handler initCtx = ok (.Ok (), ctx') ∧
      initCtx.accounts.stake_vault.info.key = KV ∧ initCtx.accounts.authority.info.key ≠ KP ∧
      ((Li KV).owner = KP ∧ (Li KV).delegate = none) ∧
      TransferOk Li Li' initCtx.accounts.authority_token_account.info.key
        initCtx.accounts.profit_mint.info.key initCtx.accounts.stake_vault.info.key
        initCtx.accounts.authority.info.key constants.MINIMUM_STAKE.val := by
  obtain ⟨ctx', h⟩ := init_reachable c hclk hcpi
  refine ⟨ctx', h, rfl, by simp [initCtx, signer0, hKP'], by simp [Li], ?_⟩
  have e1 : initCtx.accounts.authority_token_account.info.key = K := rfl
  have e2 : initCtx.accounts.profit_mint.info.key = K := rfl
  have e3 : initCtx.accounts.stake_vault.info.key = KV := rfl
  have e4 : initCtx.accounts.authority.info.key = K := rfl
  have e5 : constants.MINIMUM_STAKE.val = 1000000 := by simp [constants.MINIMUM_STAKE]
  rw [e1, e2, e3, e4, e5]
  refine ⟨by simp [Li, hKV'], by simp [Li], by simp [Li, hKV'], by simp [Li, hKV'], ?_, ?_, ?_⟩
  all_goals
    intro k
    by_cases h1 : k = KV
    · subst h1; simp [Li, Li', hVK']; try decide
    · by_cases h2 : k = K
      · subst h2; simp [Li, Li', hKV']; try decide
      · simp [Li, Li', h1, h2, hKV']

def depositCtx : DepositCtx :=
  { accounts := { tax_authority := signer0, stake_pool := ⟨pool0, infoP, ()⟩,
                  escrow_vault := ⟨K, 100#u64, false, true⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8⟩, remaining_accounts := Slice.new _, _p := () }

theorem deposit_reachable (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.deposit_rewards.handler depositCtx 5#u64 = ok (.Ok (), ctx') := by
  obtain ⟨p, hp, hpv⟩ := U64.checked_add_of_le 0#u64 5#u64 (by simp [U64.max_eq])
  unfold instructions.deposit_rewards.handler
  simp [depositCtx, hclk, lift, pool0, hp, anchor_lang.Account.Insts.CoreOpsDerefDeref.deref,
    anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
    anchor_lang.AccountInfoData.impl.lamports]
  have hp5 : p.val ≤ 100 := by simp at hpv; omega
  rw [if_pos hp5]
  exact ⟨_, rfl⟩

/-- The escrow held 95 before the Tax transfer and 100 after; the deposit of 5 succeeds, and the
    invariant's hypotheses hold before it. -/
theorem deposit_live_preserves_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.deposit_rewards.handler depositCtx 5#u64 = ok (.Ok (), ctx') ∧
      Ckpt pool0 (fun _ : Unit => user0) ∧ Books 1000000 pool0 (fun _ : Unit => user0) ∧
      Solvent 0 95 pool0 (fun _ : Unit => user0) := by
  obtain ⟨ctx', h⟩ := deposit_reachable c hclk
  refine ⟨ctx', h, fun _ => by simp [user0], by simp [Books, pool0, user0], ?_⟩
  unfold Solvent Owed owedQ; simp [pool0, user0]

end Witnesses

end FffProofs.Staking
