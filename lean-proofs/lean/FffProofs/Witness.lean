/- Non-vacuity witnesses. Every handler theorem assumes "the handler returned Ok"; if that could
   never happen the theorems would be empty. These build concrete accounts (one position, small
   numbers) on which the live `stake`, `claim` and `unstake` handlers DO return Ok, and show that
   every hypothesis of the target 1 step theorems holds at the same time.

   Environment assumptions (the same calls the handler theorems are conditional on): the clock and
   rent reads succeed and the token CPI returns Ok. These are `opaque` in the model: Lean cannot
   unfold them, so every theorem here and in the handler files holds for ANY value they might
   have. (The account-info conversions are plain definitions since the stand-in accounts carry
   their `AccountInfo`.) (`update_cumulative` has its own witnesses:
   `handler_skip`, `handler_distribute`.) -/
import FffProofs.Solvency
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking.Witness

def K : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 1#u8)
def pool0 : state.stake_pool.StakePool :=
  { total_staked := 1000000#u64, rewards_per_token_stored := 0#u128, pending_rewards := 0#u64,
    last_update_epoch := 0#u32, total_distributed := 0#u64, total_claimed := 0#u64,
    initialized := true, bump := 0#u8 }
def user0 : state.user_stake.UserStake :=
  { owner := K, staked_balance := 0#u64, rewards_per_token_paid := 0#u128, rewards_earned := 0#u64,
    total_claimed := 0#u64, first_stake_slot := 0#u64, last_update_slot := 0#u64,
    last_claim_ts := 0#i64, bump := 0#u8 }
def signer0 : anchor_lang.SignerData := ⟨⟨K, 0#u64, true, true⟩⟩
def tok0 : anchor_spl.token_interface.TokenAccount := ⟨K, K, 0#u64⟩
def info0 : anchor_lang.AccountInfoData := ⟨K, 0#u64, false, true⟩
/-- The vault and the pool PDA get their own keys (used by the token-ledger witnesses). -/
def KV : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 2#u8)
def KP : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 3#u8)
def infoV : anchor_lang.AccountInfoData := ⟨KV, 0#u64, false, true⟩
def infoP : anchor_lang.AccountInfoData := ⟨KP, 0#u64, false, true⟩

def stakeCtx : StakeCtx :=
  { accounts := { user := signer0, stake_pool := ⟨pool0, infoP, ()⟩, user_stake := ⟨user0, info0, ()⟩,
                  user_token_account := ⟨tok0, info0, ()⟩, stake_vault := ⟨tok0, infoV, ()⟩,
                  profit_mint := ⟨⟨6#u8⟩, info0, ()⟩, token_program := ⟨(), info0, ()⟩,
                  system_program := ⟨()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

theorem stake_reachable (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.stake.handler stakeCtx 5#u64 = ok (.Ok (), ctx') := by
  obtain ⟨e, he, -⟩ := update_rewards_spec pool0 user0 c hclk (by decide) (by simp [user0]) (by simp [user0])
  obtain ⟨b, hb, -⟩ := U64.checked_add_of_le 0#u64 5#u64 (by simp [U64.max_eq])
  obtain ⟨t, ht, -⟩ := U64.checked_add_of_le 1000000#u64 5#u64 (by simp [U64.max_eq])
  have hne : (K = Array.make 32#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) = False := by
    simp only [eq_iff_iff, iff_false]; decide
  unfold instructions.stake.handler
  have hown : user0.owner = K := rfl
  simp only [pool0, user0] at he
  simp only [stakeCtx, hclk, hcpi, lift, anchor_lang.SignerData.key, he, 
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.SignerData.to_account_info,
    anchor_lang.Pubkey.Insts.CoreDefaultDefault.default, hown, deref_eq, deref_mut_eq,
    anchor_lang.Interface.to_account_info, anchor_lang.InterfaceAccount.to_account_info]
  simp [hne, he, user0, pool0, hb, ht]

def pool1 : state.stake_pool.StakePool :=
  { pool0 with total_staked := 1000001#u64, rewards_per_token_stored := 1000000000000000000#u128 }
def user1 : state.user_stake.UserStake := { user0 with staked_balance := 1#u64 }

def claimCtx (E : U64) : ClaimCtx :=
  { accounts := { user := signer0, stake_pool := ⟨pool1, info0, ()⟩, user_stake := ⟨user1, info0, ()⟩,
                  escrow_vault := ⟨K, E, false, true⟩, system_program := ⟨()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩, remaining_accounts := Slice.new _, _p := () }

theorem claim_reachable (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (mu : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok mu)
    (hmu : mu.val ≤ 1000000000) :
    ∃ E : U64, E.val = mu.val + 1 ∧
      ∃ ctx', instructions.claim.handler (claimCtx E) = ok (.Ok (), ctx') := by
  obtain ⟨E, hE, hEv⟩ := U64.checked_add_of_le mu 1#u64 (by simp [U64.max_eq]; omega)
  refine ⟨E, by simpa using hEv, ?_⟩
  obtain ⟨e, he, hev⟩ := update_rewards_spec pool1 user1 c hclk (by simp [pool1, user1, user0, pool0])
    (by simp [pool1, user1, user0, pool0, U128.max_eq]) (by simp [pool1, user1, user0, pool0, U64.max_eq])
  simp only [pool1, pool0, user1, user0] at he hev
  have hev' : e.val = 1 := by simpa using hev
  obtain ⟨d, hd, hdv⟩ := U64.checked_sub_of_le E mu (by simp at hEv; omega)
  obtain ⟨tc, htc, -⟩ := U64.checked_add_of_le 0#u64 e (by simp [U64.max_eq, hev'])
  obtain ⟨ev, hev2, -⟩ := U64.checked_sub_of_le E e (by simp at hEv; omega)
  obtain ⟨uv, huv, -⟩ := U64.checked_add_of_le 0#u64 e (by simp [U64.max_eq, hev'])
  have hk : signer0.info.key = K := rfl
  unfold instructions.claim.handler
  simp only [claimCtx, hclk, lift, anchor_lang.SignerData.key, he, hrent, hmin,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.AccountInfoData.impl.lamports,
    anchor_lang.SignerData.lamports, anchor_lang.AccountInfoData.try_borrow_mut_lamports,
    anchor_lang.SignerData.try_borrow_mut_lamports, anchor_lang.LamportsBorrow.Insts.CoreOpsTry_traitTry.branch,
    anchor_lang.Lamports.Insts.CoreOpsDerefDerefMutU64.deref_mut, deref_eq, deref_mut_eq]
  simp [he, pool1, pool0, user1, user0, hk, hev', hd, hdv, htc, hev2, huv, signer0, hmin]
  simp at hEv; simp [hd, hdv, hEv]

def pool2 : state.stake_pool.StakePool := { pool0 with total_staked := 1000002#u64 }
def user2 : state.user_stake.UserStake := { user0 with staked_balance := 2#u64 }

def unstakeCtx : UnstakeCtx :=
  { accounts := { user := signer0, stake_pool := ⟨pool2, infoP, ()⟩, user_stake := ⟨user2, info0, ()⟩,
                  user_token_account := ⟨tok0, info0, ()⟩, stake_vault := ⟨tok0, infoV, ()⟩,
                  profit_mint := ⟨⟨6#u8⟩, info0, ()⟩, token_program := ⟨(), info0, ()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

theorem unstake_reachable (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.unstake.handler unstakeCtx 2#u64 = ok (.Ok (), ctx') := by
  obtain ⟨e, he, hev⟩ := update_rewards_spec pool2 user2 c hclk (by simp [pool2, user2, user0, pool0])
    (by simp [pool2, user2, user0, pool0, U128.max_eq]) (by simp [pool2, user2, user0, pool0, U64.max_eq])
  simp only [pool2, pool0, user2, user0] at he hev
  have hev' : e.val = 0 := by simpa using hev
  have he0 : e = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hev'
  subst he0
  obtain ⟨v2, hv2, hv2v⟩ := U64.checked_sub_of_le 2#u64 2#u64 (by simp)
  obtain ⟨v3, hv3, -⟩ := U64.checked_sub_of_le 1000002#u64 2#u64 (by simp)
  have hz : v2 = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using hv2v
  subst hz
  unfold instructions.unstake.handler
  simp only [unstakeCtx, hclk, lift, anchor_lang.SignerData.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    deref_eq, deref_mut_eq, anchor_lang.Interface.to_account_info,
    anchor_lang.InterfaceAccount.to_account_info, anchor_lang.Account.to_account_info]
  simp [he, pool2, pool0, user2, user0, hv2, hv3, hcpi, signer0]

/-! Joint satisfiability: on the worlds above (one position), every hypothesis of the solvency
    step theorems holds at once, including "the handler returned Ok". -/

theorem claim_preserves_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (mu : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok mu)
    (hmu : mu.val ≤ 1000000000) :
    ∃ E ctx', instructions.claim.handler (claimCtx E) = ok (.Ok (), ctx') ∧
      Ckpt pool1 (fun _ : Unit => user1) ∧ Books 1000000 pool1 (fun _ : Unit => user1) ∧
      Solvent mu.val E.val pool1 (fun _ : Unit => user1) := by
  obtain ⟨E, hE, ctx', h⟩ := claim_reachable c hclk rent hrent mu hmin hmu
  refine ⟨E, ctx', h, fun _ => by simp [pool1, user1, user0, pool0], by simp [Books, pool1, pool0, user1, user0], ?_⟩
  unfold Solvent Owed owedQ
  simp [pool1, pool0, user1, user0, hE]

theorem stake_preserves_not_vacuous (c : anchor_lang.Clock) (m : Nat)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.stake.handler stakeCtx 5#u64 = ok (.Ok (), ctx') ∧
      Ckpt pool0 (fun _ : Unit => user0) ∧ Books 1000000 pool0 (fun _ : Unit => user0) ∧
      Solvent m m pool0 (fun _ : Unit => user0) := by
  obtain ⟨ctx', h⟩ := stake_reachable c hclk hcpi
  refine ⟨ctx', h, fun _ => by simp [user0], by simp [Books, pool0, user0], ?_⟩
  unfold Solvent Owed owedQ; simp [pool0, user0]

theorem unstake_preserves_not_vacuous (c : anchor_lang.Clock) (m : Nat)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctx', instructions.unstake.handler unstakeCtx 2#u64 = ok (.Ok (), ctx') ∧
      Ckpt pool2 (fun _ : Unit => user2) ∧ Books 1000000 pool2 (fun _ : Unit => user2) ∧
      Solvent m m pool2 (fun _ : Unit => user2) := by
  obtain ⟨ctx', h⟩ := unstake_reachable c hclk hcpi
  refine ⟨ctx', h, fun _ => by simp [user2, user0, pool2, pool0], by simp [Books, pool2, pool0, user2, user0], ?_⟩
  unfold Solvent Owed owedQ; simp [pool2, pool0, user2, user0]

end FffProofs.Staking.Witness

